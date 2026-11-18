/-
  Recursion.Rom.Numbers

  The ideal-model bounds at leanVM's deployed parameters, in the form of `statement.tex`.
-/

module

public import Recursion.Rom.Core
public import Recursion.Rom.Collision
public import Recursion.Rom.Batching
public import Recursion.Rom.Membership

/-!
# The numbers

With `Q` the total number of queries (the adversary's and the experiment's):

* awareness and escape (`coreBound_le`), `Q = QA + 12674 N` for `N` records:
  `Q · 2^-128 + 9 Q² · 2^-256`;
* each collision event (`failure_le`): `5 Q² · 2^-256`, `Q = QA + N` for the list's collision and
  `Q = QA + 6 N` for the statement digest's;
* the batching (`batching_rom` with leanVM's `batchε_eq_pow` and `failBound_batchSeeds`),
  `Q = QA + N · batchingQueryBound bytecode M`: `Q · max(M, 1) · 2^-191 + 5 Q² · 2^-256`;
* membership (`membershipBound_le`), `Q = QA + 263171 N`: `Q · 2^-178 + 65 Q² · 2^-256`.
-/

namespace Recursion.Rom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

@[expose] public section

/-- The verifier's cost in quarters is at most four of its query bound. -/
theorem leanVmCost_le : leanVmCost ≤ 4 * leanVmQueryBound := by
  have h := leanVmQueryBound_eq
  unfold leanVmQueryBound at h ⊢
  omega

/-- **The failure term at leanVM's seeding**: `5 N / 2^256`. -/
theorem failBound_leanVmSeeds (N : ℕ) :
    failBound leanVmSeeds N = ((5 * N : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  simp [failBound, leanVmSeeds]

/-- **The collision bound**: `Q · failBound Q = 5 Q² / 2^256`. -/
theorem failure_le (Q : ℕ) :
    (Q : ℝ≥0∞) * failBound leanVmSeeds Q = ((5 * Q ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  rw [failBound_leanVmSeeds, ← mul_div_assoc, ← Nat.cast_mul]
  congr 2
  ring

/-- **The awareness and escape bound**: at most `Q · 2^-128 + 9 Q² · 2^-256`, for
`Q = QA + 12674 N`. -/
theorem coreBound_le (QA N : ℕ) :
    ((QA + N * leanVmQueryBound : ℕ) : ℝ≥0∞) *
        (εLean + failBound leanVmSeeds (QA + N * leanVmQueryBound)) +
      ((N * leanVmQueryBound : ℕ) : ℝ≥0∞) * (((N * leanVmCost : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
      ((QA + N * leanVmQueryBound : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        ((9 * (QA + N * leanVmQueryBound) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  set Q := QA + N * leanVmQueryBound with hQ
  have hc := leanVmCost_le
  have h2 : ((N * leanVmQueryBound : ℕ) : ℝ≥0∞) * (((N * leanVmCost : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
      ((4 * Q ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
    rw [← mul_div_assoc, ← Nat.cast_mul]
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
    have h1 : N * leanVmQueryBound ≤ Q := by omega
    have h3 : N * leanVmCost ≤ 4 * Q := by
      calc N * leanVmCost ≤ N * (4 * leanVmQueryBound) := Nat.mul_le_mul_left _ hc
        _ = 4 * (N * leanVmQueryBound) := by ring
        _ ≤ 4 * Q := by omega
    calc N * leanVmQueryBound * (N * leanVmCost) ≤ Q * (4 * Q) := Nat.mul_le_mul h1 h3
      _ = 4 * Q ^ 2 := by ring
  rw [mul_add, failure_le]
  calc (Q : ℝ≥0∞) * εLean + ((5 * Q ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
        ((N * leanVmQueryBound : ℕ) : ℝ≥0∞) * (((N * leanVmCost : ℕ) : ℝ≥0∞) / 2 ^ 256)
      ≤ (Q : ℝ≥0∞) * εLean + ((5 * Q ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 +
          ((4 * Q ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by gcongr
    _ = (Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 + ((9 * Q ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
      rw [add_assoc, ENNReal.div_add_div_same, ← Nat.cast_add]
      congr 3
      ring

/-- **The membership bound**: at most `Q · 2^-178 + 65 Q² · 2^-256`. -/
theorem membershipBound_le (Q : ℕ) :
    (Q : ℝ≥0∞) * (membershipε + membershipFailBound Q) ≤
      (Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 178 + ((65 * Q ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  rw [mul_add]
  refine add_le_add (mul_le_mul_right ?_ _) (le_of_eq ?_)
  · rw [membershipε]
    calc ((2 : ℝ≥0∞) ^ 14 - 1) / 2 ^ 192 ≤ 2 ^ 14 / 2 ^ 192 := by gcongr; exact tsub_le_self
      _ = (2 : ℝ≥0∞)⁻¹ ^ 178 := by
        rw [← ENNReal.inv_pow, show (2 : ℝ≥0∞) ^ 192 = 2 ^ 14 * 2 ^ 178 by rw [← pow_add],
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_right_comm,
          ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  · rw [membershipFailBound, ← mul_div_assoc, ← Nat.cast_mul]
    congr 2
    ring

/-- `membershipQueryBound = 263171`. -/
theorem membershipQueryBound_eq : membershipQueryBound = 263171 := rfl

/-- `membershipPermCalls = 2229251`. -/
theorem membershipPermCalls_eq : membershipPermCalls = 2229251 := rfl

end
end Recursion.Rom
