/-
  Recursion.Salted.Ideal.Bounds

  The bounds of the salted games against an ideal permutation, and their comparison with the
  bounds of the hypothesis of salted aggregation's soundness.
-/

module

public import RecursionStatement.Salted.Ideal
public import LeanVM.Protocol.Errors

/-!
# The bounds

* `idealCollisionBound_eq`: a two-oracle birthday bound `N · N/2^256` and the transfer's term
  `rpmError N` make `idealCollisionBound N`;
* `idealZeroTestBound_eq`: a two-oracle bound `N · (δ + c N/2^256)` with `c ≤ 7` and the
  transfer's term are at most `idealZeroTestBound δ N`;
* **`idealBoundsWithinHypothesis`**: each ideal bound is at most the hypothesis's bound at the same
  `e` and every `S` (`IdealBoundsWithinHypothesis`). The collision bound's `e²·2^-508` is below the
  advice term's `16 e²·2^-512` for the seed link, whose bound has no term in `2^-508`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Protocol
open scoped ENNReal

@[expose] public section

theorem natCast_mul_div (N : ℕ) (k : ℕ) :
    (N : ℝ≥0∞) * ((N : ℝ≥0∞) / 2 ^ k) = (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ k := by
  rw [mul_div_assoc', ← sq, div_eq_mul_inv, ENNReal.inv_pow]

theorem rpmError_eq (N : ℕ) : rpmError N = (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 508 := by
  rw [rpmError, div_eq_mul_inv, ENNReal.inv_pow]

/-- **The collision bound**: the birthday bound and the transfer's term. -/
theorem idealCollisionBound_eq (N : ℕ) :
    (N : ℝ≥0∞) * ((N : ℝ≥0∞) / 2 ^ 256) + rpmError N = idealCollisionBound N := by
  rw [natCast_mul_div, rpmError_eq, idealCollisionBound]

/-- **The zero-testing bound**: a two-oracle bound `N · (δ + c N/2^256)` with `c ≤ 7` and the
transfer's term. -/
theorem idealZeroTestBound_le (δ : ℝ≥0∞) {c : ℕ} (hc : c ≤ 7) (N : ℕ) :
    (N : ℝ≥0∞) * (δ + ((c * N : ℕ) : ℝ≥0∞) / 2 ^ 256) + rpmError N ≤
      idealZeroTestBound δ N := by
  rw [mul_add, rpmError_eq, idealZeroTestBound]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  rw [Nat.cast_mul, mul_div_assoc, ← mul_assoc, mul_comm (N : ℝ≥0∞) (c : ℝ≥0∞), mul_assoc,
    natCast_mul_div, ← mul_assoc]
  gcongr
  exact_mod_cast hc

/-- `16 · 2^-512 = 2^-508`. -/
theorem sixteen_mul_inv_pow : (16 : ℝ≥0∞) * 2⁻¹ ^ 512 = 2⁻¹ ^ 508 := by
  rw [show (512 : ℕ) = 4 + 508 by rfl, pow_add, ← mul_assoc, ← ENNReal.inv_pow,
    show (2 : ℝ≥0∞) ^ 4 = 16 by norm_num, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul]

/-- **The ideal bounds are within the hypothesis's.** -/
theorem idealBoundsWithinHypothesis : IdealBoundsWithinHypothesis := by
  intro S e δ
  refine ⟨?_, ?_, ?_⟩
  · unfold idealCollisionBound collisionBound
    refine le_add_right (add_le_add ?_ ?_) <;>
    · rw [mul_assoc]
      exact le_mul_of_one_le_left' (by norm_num)
  · unfold idealCollisionBound seedLinkBound adviceBound
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      exact le_mul_of_one_le_left' ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans le_add_self)
    · refine le_add_left ?_
      calc e ^ 2 * 2⁻¹ ^ 508 = 16 * e ^ 2 * 2⁻¹ ^ 512 := by
            rw [mul_comm 16, mul_assoc, sixteen_mul_inv_pow]
        _ ≤ (24 * (S + 512) + 16) * e ^ 2 * 2⁻¹ ^ 512 := by gcongr; exact le_add_self
  · unfold idealZeroTestBound zeroTestBound
    refine le_add_right (add_le_add (add_le_add ?_ ?_) ?_)
    · calc e * δ ≤ 2 * (e * δ) := le_mul_of_one_le_left' (by norm_num)
        _ = 2 * e * δ := (mul_assoc _ _ _).symm
    · gcongr
      norm_num
    · rw [mul_assoc]
      exact le_mul_of_one_le_left' (by norm_num)

end
end Recursion.Salted
