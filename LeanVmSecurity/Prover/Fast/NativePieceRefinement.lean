/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeLayoutRefinement
public import LeanVmSecurity.Prover.Fast.NativeColumnRefinement

/-! Exact memory, finalization and padding words of native physical pieces. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- The reference memory table is the complete array of packed cells, with unwritten cells zero-filled. -/
theorem memRows_view (prog : Program) (machine : Machine n) (memoryLog : Nat) :
    memRows ((machine.view memoryLog).witness prog).data =
      Array.ofFn (fun i : Fin n => Prover.limbs ((machine.memory.cell i).value.getD 0)) := by
  simp only [Prover.Machine.witness, Machine.view, Prover.Memory.data, memRows, eq_self,
    and_self, ↓reduceDIte, Prover.Memory.words, WordMemory.view, Array.map_ofFn, Function.comp_def]

/-- Every physical memory limb agrees with the native builder's packed/default-zero load. -/
theorem memory_piece_word (prog : Program) (machine : Machine n) (memoryLog : Nat)
    (limb : Fin 3) (i : Fin n) :
    (pieceWords ((machine.view memoryLog).witness prog) (.memory limb))[i.val]?.getD 0 =
      (if machine.memory.initialized[i.val]! = 0 then (⟨0⟩ : Word)
       else Packed.read machine.memory.values ⟨3 * i.val + limb.val, by omega⟩).toField := by
  simp only [pieceWords, memRows_view, Array.map_ofFn, Array.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some, WordMemory.cell, Function.comp_def]
  by_cases initialized : machine.memory.initialized[i.val]! = 0
  · simp only [initialized, ↓reduceIte, Option.getD_none, Prover.limbs]
    fin_cases limb <;> simp only [circuit_norm] <;> rfl
  · simp only [initialized, ↓reduceIte, Option.getD_some, Prover.limbs]
    fin_cases limb <;> simp only [circuit_norm, WordMemory.word, readWord_eq, Nat.add_zero] <;> rfl

/-- The memory-finalization piece contains the exact word power of every native natural count. -/
theorem memoryFinalize_piece_word (prog : Program) (machine : Machine (2 ^ memoryLog))
    (hf : 24 * 2 ^ memoryLog < USize.size)
    (cap : memoryLog ≤ maxLogMem) (built : WordBook.build (2 ^ memoryLog) hf = .ok machine.book)
    (i : Fin (2 ^ memoryLog)) :
    (pieceWords ((machine.view memoryLog).witness prog) .memoryFinalize)[i.val]?.getD 0 =
      (machine.book.power machine.memory.counts[i.val]).toField := by
  rw [WordBook.power_build _ hf machine.book built]
  have inside : i.val < 2 ^ (imageOf ((machine.view memoryLog).witness prog).data).1 := by
    rw [imageOf_view_log machine cap]
    exact i.isLt
  change i.val < 2 ^ (imageOf (memoryView memoryLog machine.memory).data).1 at inside
  simp only [pieceWords, Prover.Machine.witness, Machine.view, WordMemory.view, Array.getElem?_ofFn,
    WordMemory.cell]
  simp only [memoryView, WordMemory.view] at inside
  simp only [inside, i.isLt, ↓reduceDIte, Option.getD_some]

/-- The bytecode-finalization piece contains the exact word power of each retained instruction count. -/
theorem bytecodeFinalize_piece_word (prog : Program) (machine : Machine n) (memoryLog : Nat)
    (hf : 24 * n < USize.size) (built : WordBook.build n hf = .ok machine.book)
    (i : Fin (2 ^ prog.logSize)) :
    (pieceWords ((machine.view memoryLog).witness prog) .bytecodeFinalize)[i.val]?.getD 0 =
      (machine.book.power (machine.bytecodeCounts[i.val]?.getD 0)).toField := by
  rw [WordBook.power_build _ hf machine.book built]
  simp only [pieceWords, Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some,
    Prover.Machine.witness, Machine.view]

/-- The constant zero state has the same array shape in both Keccak kernels. -/
theorem zero_state_array : Array.ofFn (fun _ : Fin 25 => (0 : UInt64)) = Array.replicate 25 0 := by
  decide

/-- Every native zero-input middle-state word is exactly the specification padding word. -/
theorem middle_padding_word (i : Fin 25) :
    (Word.mk (middleState (Array.replicate 25 0))[i.val]!).toField =
      wordLane (keccakMiddle (fun _ => 0) i) := by
  have equal := middleState_words (fun _ => 0)
  rw [zero_state_array] at equal
  have atIndex := congrArg (fun a : Array K => a[i.val]?) equal
  simp only [Array.getElem?_map, Array.getElem?_ofFn, i.isLt, ↓reduceDIte] at atIndex
  have size : (middleState (Array.replicate 25 0)).size = 25 := by
    rw [← zero_state_array]
    exact middleState_size (fun _ => 0)
  rw [Array.getElem?_eq_getElem (by rw [size]; exact i.isLt)] at atIndex
  simp only [Option.map_some, Option.some.injEq] at atIndex
  rw [getElem!_pos _ _ (by rw [size]; exact i.isLt)]
  exact atIndex

/-- Every non-Keccak padding coordinate is zero, including coordinates outside the table width. -/
theorem ordinary_padding_word (op : Opcode) (notKeccak : op ≠ .keccak) (column : Nat) :
    (paddingRow op)[column]?.getD 0 = 0 := by
  simp only [paddingRow, notKeccak, ↓reduceIte, Array.getElem?_replicate]
  split <;> rfl

/-- The physical Keccak prefix has zero metadata, counts and input lanes, followed by its middle state. -/
theorem keccak_padding_word (column : Nat) (physical : column < 90) :
    (paddingRow .keccak)[column]?.getD 0 =
      if 65 ≤ column then (Word.mk (middleState (Array.replicate 25 0))[column - 65]!).toField else 0 := by
  simp only [paddingRow, ↓reduceIte]
  rw [Array.getElem?_append_left (by simp only [Array.size_append, Array.size_replicate, Array.size_ofFn]; omega)]
  by_cases middle : 65 ≤ column
  · rw [ite_eq_left middle, Array.getElem?_append_right (by simpa only [Array.size_replicate] using middle)]
    have inside : column - 65 < 25 := by omega
    simp only [Array.size_replicate, Array.getElem?_ofFn, inside, ↓reduceDIte, Option.getD_some]
    exact (middle_padding_word ⟨column - 65, inside⟩).symm
  · rw [ite_eq_right middle, Array.getElem?_append_left (by simp only [Array.size_replicate]; omega)]
    simp only [Array.getElem?_replicate, show column < 65 by omega, ↓reduceIte, Option.getD_some]

/-- The sixty-four packed slots have precisely the padding written by the direct native builder. -/
theorem keccak_slot_padding (slot : Nat) (inside : slot < 64) :
    (paddingRow .keccak)[if slot < 50 then slot + 40 else slot - 50]?.getD 0 =
      (if 25 ≤ slot ∧ slot < 50 then (Word.mk (middleState (Array.replicate 25 0))[slot - 25]!)
       else ⟨0⟩).toField := by
  by_cases first : slot < 50
  · rw [ite_eq_left first, keccak_padding_word _ (by omega)]
    by_cases middle : 25 ≤ slot
    · rw [ite_eq_left (by omega), ite_eq_left ⟨middle, first⟩, show slot + 40 - 65 = slot - 25 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
  · rw [ite_eq_right first, keccak_padding_word _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

/-- Independently committed Keccak count columns have all-zero padding. -/
theorem keccak_count_padding (column : Fin 26) :
    (paddingRow .keccak)[column.val + 14]?.getD 0 = 0 := by
  rw [keccak_padding_word _ (by have := column.isLt; omega), ite_eq_right (by have := column.isLt; omega)]

end LeanVmSecurity.Prover.Fast.Native
