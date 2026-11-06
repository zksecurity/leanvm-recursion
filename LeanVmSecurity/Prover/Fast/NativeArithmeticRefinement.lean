/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeWriteRefinement

/-! Refinement of native multiplication dispatch and unique-unknown back-solving. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- The packed all-zero extension word denotes field zero. -/
theorem extension_zero : (base ⟨0⟩).toField = (0 : E) := by
  apply E.ext
  intro i
  fin_cases i <;> rfl

/-- The packed and semantic extension-zero checks admit exactly the same operand. -/
theorem extension_zero_iff (value : WordExt3) : value.toField = 0 ↔ value = base ⟨0⟩ := by
  rw [← extension_zero, WordExt3.toField_injective.eq_iff]

/-- Successful optional-word inspection always denotes an allocated cell. -/
theorem peek_bound (memory : WordMemory n) (i : Nat) (value : WordExt3)
    (known : memory.peek i = some value) : i < n := by
  by_contra outside
  simp only [WordMemory.peek, outside, ↓reduceDIte] at known
  cases known

/-- A known packed operand is read unchanged by the canonical reference interpretation. -/
theorem read_known_memoryView (memoryLog : Nat) (memory : WordMemory n) (i : Nat) (value : WordExt3)
    (known : memory.peek i = some value) : (memoryView memoryLog memory).read i = .ok value.toField := by
  rw [← read_memoryView, read_of_peek memory i (peek_bound memory i value known), known]
  rfl

/-- Reference optional-cell inspection preserves the native unique-unknown admission rule. -/
theorem cell_value_memoryView (memoryLog : Nat) (memory : WordMemory n) (i : Nat) :
    ((memoryView memoryLog memory).cells[i]!).value = (memory.peek i).map WordExt3.toField := by
  simp only [memoryView, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  exact (WordMemory.peek_eq memory i).symm

/-- A back-solve initializes the missing operand and preserves its initialized partner. -/
theorem backsolve_reads (memoryLog : Nat) (memory result : WordMemory n)
    (knownIndex missingIndex : Nat) (known missing : WordExt3)
    (initialized : memory.peek knownIndex = some known)
    (written : memory.write missingIndex missing = .ok result) :
    (memoryView memoryLog result).read knownIndex = .ok known.toField ∧
      (memoryView memoryLog result).read missingIndex = .ok missing.toField :=
  ⟨read_known_memoryView memoryLog result knownIndex known
      (write_preserves_peek memory result missingIndex missing written knownIndex known initialized),
    read_known_memoryView memoryLog result missingIndex missing
      (write_peek_self memory result missingIndex missing written)⟩

/-- An allocated unwritten packed operand has the reference initialization error. -/
theorem read_absent_memoryView (memoryLog : Nat) (memory : WordMemory n) (i : Nat)
    (hi : i < n) (absent : memory.peek i = none) :
    (memoryView memoryLog memory).read i = .error .uninitialized := by
  rw [← read_memoryView, read_of_peek memory i hi, absent]
  rfl

/-- The two source operands are the exact prefix of a resolved arithmetic triple. -/
@[simp] theorem extract_three (a b c : Nat) : (#[a, b, c] : Array Nat).extract 0 2 = #[a, b] := rfl

/-- A successful monadic input supplies its value directly to the continuation. -/
@[simp] theorem ok_bind {α β : Type} (value : α) (next : α → Except Error β) :
    (Except.ok value >>= next) = next value := rfl

/-- MUL dispatch agrees with reference multiplication, including unique-unknown back-solving. -/
theorem perform_mul_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (registers : Registers) (a b c : Word) :
    (perform book memory registers none (.mulNative a b c)).map (resultView memoryLog) =
      Prover.perform (memoryView memoryLog memory) registers.view (WordInstr.view (.mulNative a b c)) := by
  simp only [perform, Prover.perform, WordInstr.view]
  unfold performArithmetic Prover.performArithmetic
  dsimp only
  rw [resolve_three]
  simp only [Registers.view_fp, ← addressProduct_eq,
    ← resolve_memoryView memoryLog hf bound book built, map_bind, bind_assoc, pure_bind]
  apply bind_congr_ok
  intro ia foundA
  apply bind_congr_ok
  intro ib foundB
  apply bind_congr_ok
  intro ic foundC
  have ha := resolve_bound book _ ia foundA
  have hb := resolve_bound book _ ib foundB
  have hc := resolve_bound book _ ic foundC
  simp only [List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ,
    Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, cell_value_memoryView, extract_three, read_two, bind_assoc, pure_bind]
  cases va : memory.peek ia with
  | none =>
    cases vb : memory.peek ib with
    | none =>
      simp only [Option.map_none, read_absent_memoryView memoryLog memory ia ha va,
        bind, Except.bind, throw_eq_error, Except.map]
    | some known =>
      cases vc : memory.peek ic with
      | none =>
        simp only [Option.map_none, Option.map_some,
          read_absent_memoryView memoryLog memory ia ha va, read_of_peek memory ic hc, vc,
          bind, Except.bind, Except.map]
      | some result =>
        simp only [Option.map_none, Option.map_some,
          read_of_peek memory ic hc, vc, ok_bind, extension_zero_iff]
        by_cases zero : known = base ⟨0⟩
        · simp only [zero, ite_true, throw_eq_error, bind, Except.bind, Except.map]
        · simp only [zero, ite_false, ← inverse_eq, ← product_eq,
            ← write_memoryView, bind_map, map_bind]
          apply bind_congr_ok
          intro next written
          obtain ⟨knownRead, missingRead⟩ := backsolve_reads memoryLog memory next ib ia known
            (product result (inverse known)) vb written
          simp only [knownRead, missingRead, ok_bind,
            ← product_eq, ← write_memoryView, bind_map]
          apply congrArg (fun f => _ >>= f)
          funext final
          simp only [pure, Except.pure, map_ok, resultView, Registers.view_next]
  | some known =>
    cases vb : memory.peek ib with
    | some other =>
      simp only [Option.map_some, read_known_memoryView memoryLog memory ia known va,
        read_known_memoryView memoryLog memory ib other vb, ok_bind,
        ← product_eq, ← write_memoryView, bind_map, map_bind]
      apply congrArg (fun f => _ >>= f)
      funext final
      simp only [pure, Except.pure, map_ok, resultView, Registers.view_next]
    | none =>
      cases vc : memory.peek ic with
      | none =>
        simp only [Option.map_none, Option.map_some,
          read_known_memoryView memoryLog memory ia known va,
          read_absent_memoryView memoryLog memory ib hb vb, read_of_peek memory ic hc, vc,
          bind, Except.bind, Except.map]
      | some result =>
        simp only [Option.map_none, Option.map_some,
          read_of_peek memory ic hc, vc, ok_bind, extension_zero_iff]
        by_cases zero : known = base ⟨0⟩
        · simp only [zero, ite_true, throw_eq_error, bind, Except.bind, Except.map]
        · simp only [zero, ite_false, ← inverse_eq, ← product_eq,
            ← write_memoryView, bind_map, map_bind]
          apply bind_congr_ok
          intro next written
          obtain ⟨knownRead, missingRead⟩ := backsolve_reads memoryLog memory next ia ib known
            (product result (inverse known)) va written
          simp only [knownRead, missingRead, ok_bind,
            ← product_eq, ← write_memoryView, bind_map]
          apply congrArg (fun f => _ >>= f)
          funext final
          simp only [pure, Except.pure, map_ok, resultView, Registers.view_next]

end LeanVmSecurity.Prover.Fast.Native
