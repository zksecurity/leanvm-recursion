/-
  Recursion.Salted.Soundness

  Soundness of salted aggregation: the reduction, the hypothesis on Keccak at the reduction program,
  and the densities' bounds.
-/

module

public import Recursion.Salted.Reduction
public import Recursion.Aggregation

/-!
# Soundness of salted aggregation

`saltedAggregationSoundness` proves `SaltedAggregationSoundness`: the reduction
(`saltedReduction`) bounds the bad event by the reduction program's winning probabilities in the
five local games, the hypothesis on Keccak bounds each at the reduction program's bit length and
budget, and the densities' bounds (`roundError_le`, `batchingError_eq`, `membershipError_le`,
`batching_add_membership_le`) give the numbers: the five bounds sum to
`2e(δ_P + δ_B + δ_M) + 43e²·2^-256 + (12(S+512) + 2)e²·2^-256 + 8e²·2^-508` and five advice terms,
with `δ_P ≤ 2^-128` and `δ_B + δ_M ≤ 2^-177`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost
open scoped ENNReal

@[expose] public section

/-- **The five bounds sum** to the zero-testing terms at the three densities, `43e²·2^-256`, the
seed-link term, `8e²·2^-508` and five advice terms. -/
theorem bounds_sum (S : ℕ) (e δP δB δM : ℝ≥0∞) :
    collisionBound S e + seedLinkBound S e + zeroTestBound δP S e + zeroTestBound δB S e +
        zeroTestBound δM S e =
      2 * e * (δP + (δB + δM)) + 43 * e ^ 2 * 2⁻¹ ^ 256 +
        (12 * (S + 512) + 2) * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
        5 * adviceBound S e := by
  unfold collisionBound seedLinkBound zeroTestBound
  ring

/-- **Soundness of salted aggregation**: `SaltedAggregationSoundness`. -/
theorem saltedAggregationSoundness : SaltedAggregationSoundness := by
  intro G hG T hT keccakCost hKeccak A depth budget
  obtain ⟨h1, h2, h3, h4, h5⟩ := hKeccak (reductionProgram A T.program depth)
    (reductionBudget G A T depth budget)
  refine (saltedReduction G hG T hT A depth budget).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5).trans ?_
  rw [bounds_sum]
  gcongr
  · exact roundError_le _
  · rw [batchingError_eq]
    exact (add_le_add le_rfl membershipError_le).trans batching_add_membership_le

end
end Recursion.Salted
