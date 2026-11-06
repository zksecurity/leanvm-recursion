/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeInstructionRefinement

/-! Preservation of initialized operands through successful packed deferred writes. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field BF64

/-- A packed cell replacement changes exactly the selected optional word. -/
theorem peek_setWord (memory : WordMemory n) (i : Fin n) (value : WordExt3) (j : Nat) :
    (memory.setWord i value).peek j = if i.val = j then some value else memory.peek j := by
  by_cases hj : j < n
  · simp only [WordMemory.peek, hj, ↓reduceDIte, WordMemory.word_setWord]
    by_cases equal : i.val = j
    · subst j
      simp (disch := (rw [memory.initialized_size]; exact i.isLt)) only
        [WordMemory.setWord, ByteArray.getElem!_set!_self,
          show (1 : UInt8) ≠ 0 by decide, ite_false, ite_true]
    · have different : i ≠ (⟨j, hj⟩ : Fin n) := fun h => equal (congrArg Fin.val h)
      simp only [WordMemory.setWord, ByteArray.getElem!_set!_ne _ _ _ _ equal,
        equal, different, ite_false]
  · have different : i.val ≠ j := by have := i.isLt; omega
    simp only [WordMemory.peek, hj, ↓reduceDIte, different, ite_false]

/-- Passing the packed conflict check makes a cell absent or equal to the written word. -/
theorem peek_compatible (memory : WordMemory n) (i : Fin n) (value : WordExt3)
    (compatible : ¬ (memory.initialized[i.val]! ≠ 0 ∧ memory.word i ≠ value)) :
    memory.peek i.val = none ∨ memory.peek i.val = some value := by
  simp only [WordMemory.peek, i.isLt, ↓reduceDIte]
  by_cases empty : memory.initialized[i.val]! = 0
  · simp only [empty, ite_true, true_or]
  · simp only [empty, ite_false, Option.some_ne_none, false_or, Option.some.injEq]
    by_contra unequal
    exact compatible ⟨empty, unequal⟩

/-- A compatible cell replacement preserves every initialized operand. -/
theorem peek_setWord_preserves (memory : WordMemory n) (i : Fin n) (value : WordExt3)
    (compatible : memory.peek i.val = none ∨ memory.peek i.val = some value)
    (j : Nat) (previous : WordExt3) (known : memory.peek j = some previous) :
    (memory.setWord i value).peek j = some previous := by
  rw [peek_setWord]
  split
  · next equal =>
    rw [equal, known] at compatible
    rcases compatible with absent | equal
    · cases absent
    · exact equal.symm
  · exact known

/-- Successful deferred propagation preserves every initialized operand, including aliases. -/
theorem spread_preserves_peek (fuel : Nat) (todo : List Nat) (value : WordExt3)
    (memory result : WordMemory n) (success : memory.spread fuel todo value = .ok result)
    (j : Nat) (previous : WordExt3) (known : memory.peek j = some previous) :
    result.peek j = some previous := by
  induction fuel generalizing todo memory with
  | zero =>
    cases todo with
    | nil => cases success; exact known
    | cons => cases success
  | succ fuel ih =>
    cases todo with
    | nil => cases success; exact known
    | cons i todo =>
      rw [WordMemory.spread] at success
      split at success
      · next hi =>
        split at success
        · cases success
        · next compatible =>
          apply ih _ _ success
          exact peek_setWord_preserves memory ⟨i, hi⟩ value
            (peek_compatible memory ⟨i, hi⟩ value compatible) j previous known
      · cases success

/-- Successful packed writes preserve every already-initialized operand. -/
theorem write_preserves_peek (memory result : WordMemory n) (i : Nat) (value : WordExt3)
    (success : memory.write i value = .ok result) (j : Nat) (previous : WordExt3)
    (known : memory.peek j = some previous) : result.peek j = some previous := by
  rw [WordMemory.write_spread_eq] at success
  exact spread_preserves_peek _ _ _ _ _ success j previous known

/-- Every successful packed write initializes its selected operand with the written word. -/
theorem write_peek_self (memory result : WordMemory n) (i : Nat) (value : WordExt3)
    (success : memory.write i value = .ok result) : result.peek i = some value := by
  rw [WordMemory.write_spread_eq, WordMemory.spread] at success
  split at success
  · next hi =>
    split at success
    · cases success
    · apply spread_preserves_peek _ _ _ _ _ success i value
      simp only [peek_setWord, ite_true]
  · cases success

end LeanVmSecurity.Prover.Fast.Native
