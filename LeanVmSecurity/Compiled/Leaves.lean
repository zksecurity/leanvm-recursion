/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Whir

/-! Restoring omitted initial zero words agrees with the reversed interleaved oracle image. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field

/-- A Boolean row's numeric index lies inside its full leaf. -/
theorem cubeIndex_lt {n : ℕ} (row : Whir.Cube n) : cubeIndex row < 2 ^ n := by
  induction n with
  | zero => simp only [cubeIndex, Fin.sum_univ_zero, pow_zero]; omega
  | succ n ih =>
      have tail := ih (fun i => row i.succ)
      have split : cubeIndex row = (if row 0 then 1 else 0) +
          2 * cubeIndex (fun i : Fin n => row i.succ) := by
        simp only [cubeIndex, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ,
          Finset.mul_sum, pow_succ]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        split <;> simp only [mul_zero, Nat.mul_comm]
      rw [split, pow_succ]
      split <;> omega

/-- A restored reversed row is exactly the full initial leaf image. -/
theorem restoreLeaf_reverse (width : ℕ) (live : List K) :
    Commit.restoreLeaf width live.reverse = Commit.initialLeaf width live := by
  simp only [Commit.restoreLeaf, Commit.initialLeaf, List.length_reverse]

/-- Reverse indexing a full initial image recovers the live row and its implicit zero tail. -/
theorem initialLeaf_getD (width : ℕ) (live : List K) (fits : live.length ≤ width)
    (index : Fin width) :
    (Commit.initialLeaf width live).getD (width - 1 - index.val) 0 = live.getD index.val 0 := by
  unfold Commit.initialLeaf
  simp only [List.getD_eq_getElem?_getD]
  by_cases active : index.val < live.length
  · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
      List.getElem?_reverse' (l := live) (j := index.val) (by omega)]
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; omega),
      List.getElem?_replicate_of_lt (by omega),
      List.getElem?_eq_none (by omega)]
    rfl

/-- The initial layout decodes restored production rows as forward live values followed by zeros. -/
theorem baseLayout_decode_restored {n : ℕ} (schedule : Whir.Schedule K n) (liveRows : ℕ)
    (live : ℕ → List K) (length : ∀ column, (live column).length = liveRows)
    (fits : liveRows ≤ 2 ^ schedule.lanes) (column : Fin schedule.columns) :
    (baseLayout schedule liveRows).decode
      (fun c => some (Commit.restoreLeaf (2 ^ schedule.lanes) (live c).reverse)) column =
      some (fun row => (live column.val).getD (cubeIndex row) 0) := by
  apply congrArg some
  funext row
  change (Commit.restoreLeaf _ _).getD _ 0 = _
  rw [restoreLeaf_reverse]
  exact initialLeaf_getD _ _ ((length column.val) ▸ fits) ⟨cubeIndex row, cubeIndex_lt row⟩

end LeanVmSecurity.Compiled
