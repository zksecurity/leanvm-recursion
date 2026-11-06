/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeArithmeticRefinement

/-! Canonical input checks, lane permutation and ordered output stores for native Keccak dispatch. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- Interpreted extension-word arrays have the same default-zero indexed reads. -/
theorem extension_get!_map (words : Array WordExt3) (i : Nat) :
    (words.map WordExt3.toField)[i]! = words[i]!.toField := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases words[i]? <;> rfl

/-- The native high-limb check is precisely canonical 128-bit input admission. -/
theorem canonical_word (value : WordExt3) :
    decide (IsCanonical128 value.toField) = (value.c2.val == 0) := by
  have coordinate : E.limb value.toField 2 = value.c2.toField := rfl
  simp only [IsCanonical128, coordinate, word_zero_iff]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]

/-- Canonical input admission agrees for an entire ordered word buffer. -/
theorem canonical_words (words : Array WordExt3) :
    (words.map WordExt3.toField).all (fun value => decide (IsCanonical128 value)) =
      words.all (fun value => value.c2.val == 0) := by
  simp only [Array.all_map, Function.comp_def, canonical_word]

/-- Scalar permutation of packed cells has the exact semantic twenty-five output lanes. -/
theorem permutation_cells (odd : Bool) (words : Array WordExt3) :
    (fun i : Fin 25 => (CompStark.Keccak.f1600 (cellsToWordState odd words))[i.val]!) =
      keccakState (cellsToState odd (fun c => words[c.val]!.toField)) := by
  rw [cellsToWordState_eq]
  exact Fast.keccak_eq _

/-- Packed output cells agree with the semantic permutation and both rate alignments. -/
theorem output_cell (oddIn oddOut : Bool) (words : Array WordExt3) (c : Fin 13) :
    (wordStateToCell oddOut (CompStark.Keccak.f1600 (cellsToWordState oddIn words)) c.val).toField =
      stateToCells oddOut (keccakState (cellsToState oddIn (fun i => words[i.val]!.toField))) c := by
  rw [wordStateToCell_eq, permutation_cells]

/-- Sequential Keccak output stores preserve all aliases, deferred edges and the first failure. -/
theorem output_stores (memoryLog : Nat) (memory : WordMemory n) (outputs : Array Nat)
    (oddIn oddOut : Bool) (words : Array WordExt3) (cells : List (Fin 13)) :
    (forIn cells memory fun (c : Fin 13) (memory : WordMemory n) => do
      let next ← memory.write outputs[c.val]!
        (wordStateToCell oddOut (CompStark.Keccak.f1600 (cellsToWordState oddIn words)) c.val)
      pure (ForInStep.yield next)).map (memoryView memoryLog) =
    (forIn cells (memoryView memoryLog memory) fun (c : Fin 13) (memory : Memory) => do
      let next ← memory.write outputs[c.val]!
        (stateToCells oddOut (keccakState (cellsToState oddIn (fun i => words[i.val]!.toField))) c)
      pure (ForInStep.yield next)) := by
  induction cells generalizing memory with
  | nil => rfl
  | cons c cells ih =>
    simp only [List.forIn_cons]
    have hs := write_memoryView memoryLog memory outputs[c.val]!
      (wordStateToCell oddOut (CompStark.Keccak.f1600 (cellsToWordState oddIn words)) c.val)
    rw [output_cell] at hs
    cases he : memory.write outputs[c.val]!
      (wordStateToCell oddOut (CompStark.Keccak.f1600 (cellsToWordState oddIn words)) c.val) with
    | error error =>
      simp only [he, Except.map] at hs
      rw [← hs]
      rfl
    | ok next =>
      simp only [he, Except.map] at hs
      rw [← hs]
      exact ih next

/-- Native Keccak input-address packing uses exactly the semantic thirteen memory addresses. -/
theorem input_addresses (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val)
    (fp : Word) (om : Vector Word 4) (tail b8 cap : Word) :
    (Array.ofFn (fun c : Fin 13 =>
      if h : c.val < 4 then addressProduct fp om[c.val]
      else if c.val < 8 then Word.mulMasked (Word.mulMasked (book.power (c.val - 4)) fp) tail
      else if c.val = 8 then addressProduct fp b8
      else Word.mulMasked (Word.mulMasked (book.power (c.val - 9)) fp) cap)).map Word.toField =
    Array.ofFn (fun c : Fin 13 =>
      if h : c.val < 4 then fp.toField * (om[c.val]).toField
      else if c.val < 8 then gpow (c.val - 4) * fp.toField * tail.toField
      else if c.val = 8 then fp.toField * b8.toField
      else gpow (c.val - 9) * fp.toField * cap.toField) := by
  rw [Array.map_ofFn]
  congr 1
  funext c
  dsimp only [Function.comp_def]
  split_ifs <;>
    simp only [addressProduct_eq, Word.toField_mulMasked, WordBook.power_eq book correct]

/-- Native Keccak output-address packing uses exactly the semantic thirteen output cells. -/
theorem output_addresses (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val)
    (fp out : Word) :
    (Array.ofFn (fun c : Fin 13 => Word.mulMasked (Word.mulMasked (book.power c.val) fp) out)).map Word.toField =
      Array.ofFn (fun c : Fin 13 => gpow c.val * fp.toField * out.toField) := by
  rw [Array.map_ofFn]
  congr 1
  funext c
  simp only [Function.comp_def, Word.toField_mulMasked, WordBook.power_eq book correct]

/-- Keccak dispatch agrees with the specification, including canonical checks and ordered output stores. -/
theorem perform_keccak_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (registers : Registers) (cached : Option (Array Nat))
    (om : Vector Word 4) (tail b8 cap out : Word) (oddIn oddOut : Bool) :
    (perform book memory registers cached (.keccak om tail b8 cap out oddIn oddOut)).map (resultView memoryLog) =
      Prover.perform (memoryView memoryLog memory) registers.view
        (WordInstr.view (.keccak om tail b8 cap out oddIn oddOut)) := by
  have correct := WordBook.build_correct _ hf book built
  simp only [perform, Prover.perform, WordInstr.view, Registers.view_fp]
  rw [← input_addresses book correct, ← resolveAll_memoryView memoryLog hf bound book built memory]
  simp only [map_bind, ← readAll_memoryView, bind_map]
  apply congrArg (fun f => resolveAll book _ >>= f)
  funext inputs
  apply congrArg (fun f => readAll memory inputs >>= f)
  funext words
  simp only [canonical_words]
  split
  · rfl
  · simp only [extension_get!_map]
    rw [← output_addresses book correct, ← resolveAll_memoryView memoryLog hf bound book built memory]
    simp only [map_bind]
    apply congrArg (fun f => resolveAll book _ >>= f)
    funext outputs
    simp only [← output_stores, bind_map]
    apply congrArg (fun f => _ >>= f)
    funext next
    simp only [pure, Except.pure, map_ok, resultView, Registers.view_next]

/-- Every uncached native instruction preserves the complete reference result and rejection reason. -/
theorem perform_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (registers : Registers) (instruction : WordInstr) :
    (perform book memory registers none instruction).map (resultView memoryLog) =
      Prover.perform (memoryView memoryLog memory) registers.view instruction.view := by
  cases instruction with
  | xor a b c => exact perform_xor_eq memoryLog hf bound book built memory registers a b c
  | mulNative a b c => exact perform_mul_eq memoryLog hf bound book built memory registers a b c
  | setConstant offset value => exact perform_setConstant_eq memoryLog hf bound book built memory registers offset value
  | deref a b c mode => exact perform_deref_eq memoryLog hf bound book built memory registers a b c mode
  | jump a b c => exact perform_jump_eq memoryLog hf bound book built memory registers a b c
  | keccak om tail b8 cap out oddIn oddOut =>
    exact perform_keccak_eq memoryLog hf bound book built memory registers none om tail b8 cap out oddIn oddOut

end LeanVmSecurity.Prover.Fast.Native
