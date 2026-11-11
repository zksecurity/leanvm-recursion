/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RecordOracle
public import LeanVmSecurity.Compiled.ErrorLevels
public import LeanVmSecurity.Compiled.RootCount

/-! The random-oracle record games at the production parameters, in bits. Every challenge call
costs at most `2^-104`, and every challenge key references at most six roots, so the hash-exception
term is `7 Q² / 2^256`. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open OracleComp OracleSpec
open scoped ENNReal

section Cost

variable {ι : Type} {spec : OracleSpec ι} [∀ t, Nonempty (spec.Range t)]

/-- A budget under one cost model scales to every pointwise smaller multiple of it. -/
theorem worstCaseCostBound_scale {α : Type} (program : OracleComp spec α)
    (cost scaled : ι → ℝ≥0∞) (finite : ∀ query, cost query ≠ ⊤) (factor : ℝ≥0∞) (pointwise : ∀ query, scaled query ≤ factor * cost query)
    (budget : ℝ≥0∞) (bounded : WorstCaseCostBound program ⟨cost⟩ budget) :
    WorstCaseCostBound program ⟨scaled⟩ (factor * budget) := by
  induction program using OracleComp.inductionOn generalizing budget with
  | pure value => simp only [worstCaseCostBound_pure, zero_le]
  | query_bind query next ih =>
    rw [worstCaseCostBound_query_bind_iff] at bounded ⊢
    intro answer z supported
    obtain ⟨x, hx⟩ := OracleComp.support_nonempty (next answer)
    have hx' : x ∈ support (Prod.fst <$> costDist (next answer) ⟨cost⟩) := by
      simpa only [fst_map_costDist] using hx
    rw [support_map] at hx'
    obtain ⟨⟨_, c⟩, hc, -⟩ := hx'
    have first : cost query ≤ budget :=
      le_trans le_self_add (bounded answer _ hc)
    have rest : WorstCaseCostBound (next answer) ⟨cost⟩ (budget - cost query) := by
      rw [worstCaseCostBound_iff_support_bound]
      intro w hw
      exact ENNReal.le_sub_of_add_le_left (finite query) (bounded answer w hw)
    have restScaled := (worstCaseCostBound_iff_support_bound _ _ _).mp
      (ih answer (budget - cost query) rest) z supported
    calc (⟨scaled⟩ : CostModel spec ℝ≥0∞).queryCost query + Multiplicative.toAdd z.2
        ≤ factor * cost query + factor * (budget - cost query) := add_le_add (pointwise query) restScaled
      _ = factor * budget := by rw [← mul_add, add_tsub_cancel_of_le first]

end Cost

namespace RecordOracle

variable (prog : Semantics.Program)

/-- The production family selected by statements with checked announcements. -/
abbrev Production := Indexed.productionFamily prog Instance.productionChoices

/-- One unit per challenge call; raw hash calls are free. -/
def challengeCalls : ByteArray ⊕ JointWitnessOracle.Key (Production prog) → ℝ≥0∞
  | .inl _ => 0
  | .inr _ => 1

/-- Challenge-call counts are finite. -/
theorem challengeCalls_finite (query : ByteArray ⊕ JointWitnessOracle.Key (Production prog)) :
    challengeCalls prog query ≠ ⊤ := by
  cases query <;> simp [challengeCalls]

/-- Every production charge is at most `2^-104` per challenge call. -/
theorem production_queryError_le (query : ByteArray ⊕ JointWitnessOracle.Key (Production prog)) :
    JointWitnessOracle.queryError (Production prog) query ≤
      ((2 : ℝ≥0∞) ^ 104)⁻¹ * challengeCalls prog query := by
  cases query with
  | inl input => simp only [JointWitnessOracle.queryError, challengeCalls, mul_zero, le_refl]
  | inr key =>
    simp only [JointWitnessOracle.queryError, challengeCalls, mul_one]
    refine (production_witnessQueryError_le prog key).trans ?_
    apply ENNReal.inv_le_inv.mpr
    apply pow_le_pow_right₀ (by norm_num)
    unfold productionLevel
    split
    · generalize (⟨key.1.val.announcement.rate - 1, _⟩ : Fin 4) = r
      fin_cases r <;> decide
    · decide

variable [DecidableEq (JointWitnessOracle.Key (Production prog))]

/-- Random-oracle knowledge soundness of one compiled production proof, in bits: with at most
`queries` oracle calls of which at most `challenges` are challenge calls, accepted extraction failure
has probability at most `challenges · 2^-104 + 7 queries² / 2^256`. -/
theorem knowledgeSoundness_bits (bytecode : ByteArray)
    (A : OracleComp (JointWitnessOracle.Spec (Production prog)) (Indexed.Proof (Production prog)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment _ ((fun proof => [proof]) <$> A)) queries)
    (challenges : ℝ≥0∞)
    (calls : WorstCaseCostBound (experiment _ ((fun proof => [proof]) <$> A)) ⟨challengeCalls prog⟩ challenges) :
    Pr{let result ← (simulateQ randomOracle (experiment _ ((fun proof => [proof]) <$> A))).run' ∅}[
      Fails _ bytecode result] ≤
      challenges * ((2 : ℝ≥0∞) ^ 104)⁻¹ + (7 * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  have bound := knowledgeSoundness_le_weighted _ bytecode A queries bounded 6 (production_roots_le prog)
    _ (worstCaseCostBound_scale _ _ _ (challengeCalls_finite prog) _ (production_queryError_le prog) _ calls)
  rw [mul_comm] at bound
  simpa only [show max 2 6 + 1 = 7 by decide] using bound

/-- Some listed production record is unaware or wins the witness game with probability at most
`challenges · 2^-104 + 7 queries² / 2^256`. -/
theorem experiment_bits
    (A : OracleComp (JointWitnessOracle.Spec (Production prog)) (List (Indexed.Proof (Production prog))))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment _ A) queries)
    (challenges : ℝ≥0∞) (calls : WorstCaseCostBound (experiment _ A) ⟨challengeCalls prog⟩ challenges) :
    Pr{let result ← (simulateQ randomOracle (experiment _ A)).run' ∅}[Win _ result] ≤
      challenges * ((2 : ℝ≥0∞) ^ 104)⁻¹ + (7 * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  have bound := experiment_le_weighted _ A queries bounded 6 (production_roots_le prog)
    _ (worstCaseCostBound_scale _ _ _ (challengeCalls_finite prog) _ (production_queryError_le prog) _ calls)
  rw [mul_comm] at bound
  simpa only [show max 2 6 + 1 = 7 by decide] using bound

/-- Some listed production record is unaware with probability at most
`challenges · 2^-104 + 7 queries² / 2^256`. -/
theorem aware_bits
    (A : OracleComp (JointWitnessOracle.Spec (Production prog)) (List (Indexed.Proof (Production prog))))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment _ A) queries)
    (challenges : ℝ≥0∞) (calls : WorstCaseCostBound (experiment _ A) ⟨challengeCalls prog⟩ challenges) :
    Pr{let result ← (simulateQ randomOracle (experiment _ A)).run' ∅}[
      ∃ proof ∈ result.1, Indexed.Aware (logHash _ result.2.2) _ result.2.1 (logTable _ result.2.2) proof] ≤
      challenges * ((2 : ℝ≥0∞) ^ 104)⁻¹ + (7 * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  have bound := aware_le_weighted _ A queries bounded 6 (production_roots_le prog)
    _ (worstCaseCostBound_scale _ _ _ (challengeCalls_finite prog) _ (production_queryError_le prog) _ calls)
  rw [mul_comm] at bound
  simpa only [show max 2 6 + 1 = 7 by decide] using bound

end RecordOracle

end LeanVmSecurity.Compiled
