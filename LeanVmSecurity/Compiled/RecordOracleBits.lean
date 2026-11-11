/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RecordOracle
public import LeanVmSecurity.Compiled.ErrorLevels
public import LeanVmSecurity.Compiled.RootCount
public import LeanVmSecurity.Compiled.CostScale
public import LeanVmSecurity.Compiled.GrindOracle

/-! The random-oracle record games at the production parameters, in bits. Every challenge call costs
at most `2^-104`; with grinding at the oracle's probes, at most `2^-121`. Every challenge key
references at most six roots, so the hash-exception term is `7 Q² / 2^256`. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open OracleComp OracleSpec
open scoped ENNReal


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

omit [DecidableEq (JointWitnessOracle.Key (Production prog))] in
/-- With grinding, every production charge is at most `2^-121` per challenge call: a column query pays
`2^-104` times the `2^-17` of its grinding probe, and every other key at most `2^-132`. -/
theorem production_grindQueryError_le (query : ByteArray ⊕ JointWitnessOracle.Key (Production prog)) :
    grindQueryError (Production prog) query ≤ ((2 : ℝ≥0∞) ^ 121)⁻¹ * challengeCalls prog query := by
  classical
  cases query with
  | inl input => simp only [grindQueryError, challengeCalls, mul_zero, le_refl]
  | inr key =>
    simp only [grindQueryError, challengeCalls, mul_one, grindError]
    have error := production_witnessQueryError_le prog key
    by_cases query : Indexed.ColumnQuery (Production prog) key
    · simp only [Indexed.columnQuery_keyGrind _ key query, ↓reduceIte]
      have level : ((2 : ℝ≥0∞) ^ productionLevel prog key)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 104)⁻¹ := by
        apply ENNReal.inv_le_inv.mpr
        apply pow_le_pow_right₀ (by norm_num)
        unfold productionLevel
        simp only [query, ↓reduceIte]
        generalize (⟨key.1.val.announcement.rate - 1, _⟩ : Fin 4) = r
        fin_cases r <;> decide
      calc Indexed.witnessQueryError (Production prog) key * ((2 : ℝ≥0∞) ^ 17)⁻¹
          ≤ ((2 : ℝ≥0∞) ^ 104)⁻¹ * ((2 : ℝ≥0∞) ^ 17)⁻¹ := by gcongr; exact error.trans level
        _ = ((2 : ℝ≥0∞) ^ 121)⁻¹ := by
          rw [← ENNReal.mul_inv (by simp) (by simp), ← pow_add]
    · have level : productionLevel prog key = Instance.algebraicLevel := by
        unfold productionLevel
        simp only [query, ↓reduceIte]
      rw [level] at error
      calc Indexed.witnessQueryError (Production prog) key *
            (if (presentation ((Production prog).params key.1)).keyGrind key.2 none = some 17
              then ((2 : ℝ≥0∞) ^ 17)⁻¹ else 1)
          ≤ ((2 : ℝ≥0∞) ^ Instance.algebraicLevel)⁻¹ * 1 := by
            gcongr
            split
            · exact ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
            · exact le_rfl
        _ ≤ ((2 : ℝ≥0∞) ^ 121)⁻¹ := by
            rw [mul_one]
            apply ENNReal.inv_le_inv.mpr
            exact pow_le_pow_right₀ (by norm_num) (by decide)

/-- Random-oracle knowledge soundness of one compiled production proof with grinding at the oracle's
probes, in bits: with at most `queries` oracle calls of which at most `challenges` are challenge calls,
accepted, grinding extraction failure has probability at most
`challenges · 2^-121 + 7 queries² / 2^256`. -/
theorem knowledgeSoundnessGrind_bits (bytecode : ByteArray)
    (A : OracleComp (JointWitnessOracle.Spec (Production prog)) (Indexed.Proof (Production prog)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment _ ((fun proof => [proof]) <$> A)) queries)
    (challenges : ℝ≥0∞)
    (calls : WorstCaseCostBound (experiment _ ((fun proof => [proof]) <$> A)) ⟨challengeCalls prog⟩ challenges) :
    Pr{let result ← (simulateQ randomOracle (experiment _ ((fun proof => [proof]) <$> A))).run' ∅}[
      FailsGrind _ bytecode result] ≤
      challenges * ((2 : ℝ≥0∞) ^ 121)⁻¹ + (7 * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  have bound := knowledgeSoundnessGrind_le_weighted _ bytecode A queries bounded 6 (production_roots_le prog)
    _ (worstCaseCostBound_scale _ _ _ (challengeCalls_finite prog) _ (production_grindQueryError_le prog) _ calls)
  rw [mul_comm] at bound
  simpa only [show max 2 6 + 1 = 7 by decide] using bound

/-- Some listed production record grinds at the oracle's probes and is unaware or wins the witness game
with probability at most `challenges · 2^-121 + 7 queries² / 2^256`. -/
theorem experimentGrind_bits
    (A : OracleComp (JointWitnessOracle.Spec (Production prog)) (List (Indexed.Proof (Production prog))))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment _ A) queries)
    (challenges : ℝ≥0∞) (calls : WorstCaseCostBound (experiment _ A) ⟨challengeCalls prog⟩ challenges) :
    Pr{let result ← (simulateQ randomOracle (experiment _ A)).run' ∅}[WinGrind _ result] ≤
      challenges * ((2 : ℝ≥0∞) ^ 121)⁻¹ + (7 * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  have bound := experimentGrind_le_weighted _ A queries bounded 6 (production_roots_le prog)
    _ (worstCaseCostBound_scale _ _ _ (challengeCalls_finite prog) _ (production_grindQueryError_le prog) _ calls)
  rw [mul_comm] at bound
  simpa only [show max 2 6 + 1 = 7 by decide] using bound

end RecordOracle

end LeanVmSecurity.Compiled
