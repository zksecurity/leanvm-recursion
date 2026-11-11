/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Schedule
public import LeanVmSecurity.Instance.LevelBounds

/-! The production Johnson multiplicities. Each production level's integer `m` maximizes the
column-query level subject to every algebraic error at that level being at most `2^-132`; levels
off the production ladder use `m = 3`. -/

@[expose] public section

namespace LeanVmSecurity.Instance

/-- Multiplicities by inverse-rate exponent from `1`: the first tabulated encoded dimension and the
multiplicities of consecutive dimensions from there. -/
def multiplicityTable : List (ℕ × List ℕ) :=
  [(9, [900, 784, 682, 594, 517, 450, 392, 341, 297, 258, 224, 195, 170, 148]),
   (9, [636, 554, 482, 420, 365, 318, 277, 241, 209, 182, 158, 138, 120, 104]),
   (9, [450, 391, 341, 297, 258, 224, 195, 170, 148, 129, 112, 97, 84, 73]),
   (5, [62, 126, 254, 365, 318, 277, 241, 209, 182, 158, 138, 120, 104, 91, 79, 68, 59, 52]),
   (5, [62, 126, 254, 258, 224, 195, 170, 148, 129, 112, 97, 84, 73, 64]),
   (5, [62, 126, 209, 182, 158, 138, 120, 104, 91, 79, 68, 59, 52, 45]),
   (2, [6, 14, 30, 62, 126, 147, 128, 112, 97, 84, 73, 64, 55, 48, 42, 36, 31]),
   (2, [6, 14, 30, 62, 119, 104, 90, 79, 68, 59, 52, 45, 39]),
   (2, [6, 14, 30, 62, 84, 73, 64, 55, 48, 42, 36, 31, 27]),
   (2, [6, 14, 30, 62, 59, 51, 45, 39, 34, 29, 25, 22, 19]),
   (2, [6, 14, 30, 48, 42, 36, 31, 27, 24]),
   (2, [6, 14, 30, 33, 29, 25, 22, 19, 16]),
   (2, [6, 14, 27, 23, 20, 18, 15, 13, 11]),
   (2, [6, 14, 19, 16, 14]),
   (2, [6, 14, 13, 11, 10]),
   (2, [6, 10, 9, 8, 7]),
   (2, [6]),
   (2, [5]),
   (2, [3])]

/-- The production multiplicity at an encoded dimension and inverse-rate exponent. -/
def productionMultiplicity (vars rate : ℕ) : ℕ :=
  match multiplicityTable[rate - 1]? with
  | some (first, ms) => if first ≤ vars then ms.getD (vars - first) 3 else 3
  | none => 3

/-- Natural-number form of the admissibility of a multiplicity at least three. -/
def Admissible (vars rate m : ℕ) : Prop :=
  3 ≤ m ∧ m ≤ 2 ^ (vars + rate) ∧ m ^ 2 * 2 ^ vars < (m + 1) ^ 2 * (2 ^ vars - 1) ∧
    (m + 1) ^ 2 * (2 ^ vars - 1) < m ^ 2 * 2 ^ (vars + rate)

/-- Admissibility is decided by natural-number comparisons. -/
instance (vars rate m : ℕ) : Decidable (Admissible vars rate m) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Three is admissible at every positive-rate level with at least two variables. -/
theorem admissible_three (vars rate : ℕ) (hv : 2 ≤ vars) (hr : 0 < rate) : Admissible vars rate 3 := by
  have hpow : 4 ≤ 2 ^ vars := by
    simpa only [show (2 ^ 2 : ℕ) = 4 by decide] using Nat.pow_le_pow_right (n := 2) (by decide) hv
  have hrate : 2 * 2 ^ vars ≤ 2 ^ (vars + rate) := by
    rw [Nat.pow_add]
    have : 2 ≤ 2 ^ rate := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hr
    nlinarith
  refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> omega

set_option maxRecDepth 8192 in
/-- Every tabulated multiplicity is admissible at its own level. -/
theorem multiplicityTable_admissible :
    ∀ i (hi : i < multiplicityTable.length) j (hj : j < (multiplicityTable[i]).2.length),
      Admissible ((multiplicityTable[i]).1 + j) (i + 1) (multiplicityTable[i]).2[j] := by
  decide +kernel

/-- Every production multiplicity is admissible. -/
theorem productionMultiplicity_admissible (vars rate : ℕ) (hv : 2 ≤ vars) (hr : 0 < rate) :
    Admissible vars rate (productionMultiplicity vars rate) := by
  unfold productionMultiplicity
  cases entry : multiplicityTable[rate - 1]? with
  | none => exact admissible_three vars rate hv hr
  | some row =>
    obtain ⟨first, ms⟩ := row
    obtain ⟨hi, hrow⟩ := List.getElem?_eq_some_iff.mp entry
    dsimp only
    split
    · rename_i hfirst
      by_cases hj : vars - first < ms.length
      · rw [List.getD_eq_getElem _ _ hj]
        have := multiplicityTable_admissible (rate - 1) hi (vars - first) (by rw [hrow]; exact hj)
        simp only [hrow] at this
        rwa [Nat.add_sub_cancel' hfirst, Nat.sub_add_cancel hr] at this
      · rw [List.getD_eq_default _ _ (by omega)]
        exact admissible_three vars rate hv hr
    · exact admissible_three vars rate hv hr

/-- The production Johnson choices: the tabulated multiplicity at every level. -/
def productionChoices : JohnsonChoices := fun vars rate hv hr =>
  let admissible := productionMultiplicity_admissible vars rate hv hr
  { m := productionMultiplicity vars rate
    positive_m := by have := admissible.1; omega
    bounded_m := admissible.2.1
    positive := johnsonSlack_pos _ rate (by have := admissible.1; omega) admissible.2.2.1
    gap := johnsonSlack_lt _ rate (by have := admissible.1; omega) admissible.2.2.2 }

end LeanVmSecurity.Instance
