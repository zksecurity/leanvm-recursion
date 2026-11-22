/-
  Recursion.Aggregation

  The batching and membership errors, evaluated.
-/

module

public import RecursionStatement.Aggregation
public import Recursion.Tree
public import LeanVM.Protocol.EndToEnd.Sound.Theorem
public import LeanVM.Guest.Batch.Rom
public import LeanVM.Cost.Bounds.Step
public import LeanDa.Security
public import RecursionStatement.Cost
public import LeanVM.Cost.EvaluationsExtractor

/-!
# The errors, evaluated

* `batchingError_eq`: the batching error is `17·2^-191` (leanVM's `batchε_eq_pow`).
* `membershipError_le`: the membership error is at most `(2^14 - 1)·2^-192` (leanDA's
  `card_acceptSet_le`, `card_E`).
* `batching_add_membership_le`: the batching and membership errors' bounds sum to at most
  `2^-177`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## The constants -/

/-- **The batching error is `17·2^-191`.** -/
theorem batchingError_eq : batchingError = 17 * 2⁻¹ ^ 191 := by
  rw [batchingError, Guest.Batch.batchε_eq_pow]
  norm_num

/-- **The membership error is at most `(2^14 - 1)·2^-192`.** -/
theorem membershipError_le : membershipError ≤ (2 ^ 14 - 1) * 2⁻¹ ^ 192 := by
  refine iSup₂_le fun w hw ↦ ?_
  dsimp only
  -- `LeanDa.card_E` counts `E` with leanDA's `Fintype K`, the error with leanVM's; both are
  -- `Nat.card E`.
  have hE : Fintype.card E = 2 ^ 192 := by
    rw [Fintype.card_eq_nat_card, ← LeanDa.card_E, Fintype.card_eq_nat_card]
  rw [hE, ENNReal.div_eq_inv_mul, mul_comm]
  have hc : ((LeanDa.acceptSet w).card : ℝ≥0∞) ≤ 2 ^ 14 - 1 := by
    have := LeanDa.card_acceptSet_le hw
    exact_mod_cast this
  calc ((LeanDa.acceptSet w).card : ℝ≥0∞) * ((2 ^ 192 : ℕ) : ℝ≥0∞)⁻¹
      ≤ (2 ^ 14 - 1) * ((2 ^ 192 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
    _ = (2 ^ 14 - 1) * 2⁻¹ ^ 192 := by rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-- `2^-n` is `2^k` times `2^-(n + k)`. -/
theorem two_inv_pow_eq_mul (n k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ n = 2 ^ k * 2⁻¹ ^ (n + k) := by
  rw [pow_add, ← mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ k), mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]

/-- **The bounds of the batching and membership errors sum to at most `2^-177`**:
`17·2^-191 + (2^14 - 1)·2^-192 = 16417·2^-192 ≤ 2^15·2^-192`. -/
theorem batching_add_membership_le :
    17 * 2⁻¹ ^ 191 + (2 ^ 14 - 1) * 2⁻¹ ^ 192 ≤ (2⁻¹ ^ 177 : ℝ≥0∞) := by
  have h14 : (2 ^ 14 - 1 : ℝ≥0∞) = 16383 :=
    ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)
  rw [two_inv_pow_eq_mul 191 1, two_inv_pow_eq_mul 177 15, h14]
  calc 17 * (2 ^ 1 * 2⁻¹ ^ (191 + 1)) + 16383 * (2 : ℝ≥0∞)⁻¹ ^ 192
      = 16417 * 2⁻¹ ^ 192 := by ring
    _ ≤ 2 ^ 15 * 2⁻¹ ^ (177 + 15) := by gcongr; norm_num

end
end Recursion
