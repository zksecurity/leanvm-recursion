/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WitnessDensity
public import LeanVmSecurity.Compiled.WitnessRandomOracle

/-! The authored error table supplies the probability charges of the authenticated ROM game.
Constructing its authentication envelope is a separate hypothesis. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled.Indexed

open Interaction Interaction.Oracle Interaction.Oracle.Security
open StandardBcs StateRestoration OracleComp OracleSpec
open scoped ENNReal

/-- Probability charge at a key, read directly from its production layout's authored error table. -/
noncomputable def witnessQueryError {S : Type} (family : Family S)
    (key : WitnessRandomOracle.ChallengeKey (Com := Commit.Digest) (coin family)) : ℝ≥0∞ :=
  (errorBounds (family.params key.1))[prefixRank (coin family key.1) key.2]?.getD 0

/-- The refinement's own error is bounded by the authored error-table entry at its rank. -/
theorem witness_error_le {S : Type} (family : Family S)
    (key : WitnessRandomOracle.ChallengeKey (Com := Commit.Digest) (coin family)) :
    ((witnessRefinement family).error key).out ≤ witnessQueryError family key :=
  (SchemaBounds.at (coin family key.1) (composedSchemas (family.params key.1))
    _ (composed_schemaBounds (family.params key.1)) key.2).2

/-- With an authenticated envelope, adaptive wins are bounded by the budget charged at the actual ranks.
This theorem does not construct a production Merkle envelope or idealize the Keccak duplex. -/
theorem witness_randomOracle_le {S : Type} (family : Family S)
    [DecidableEq (WitnessRandomOracle.ChallengeKey (Com := Commit.Digest) (coin family))]
    (envelope : WitnessRandomOracle.Envelope (witnessRefinement family).toWitnessCIRelation)
    (A : OracleComp (WitnessRandomOracle.challengeSpec (Com := Commit.Digest) (coin family))
      (Option (WitnessCIOutput (witnessRefinement family).toWitnessCIRelation)))
    (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound
      (WitnessRandomOracle.experiment (witnessRefinement family).toWitnessCIRelation A)
      ⟨witnessQueryError family⟩ budget) :
    Pr{let won ← (simulateQ randomOracle
      (WitnessRandomOracle.experiment (witnessRefinement family).toWitnessCIRelation A)).run' ∅}[
        won = true] ≤ budget :=
  WitnessRandomOracle.experiment_le_weighted _ envelope A _ budget bounded (witness_error_le family)

end LeanVmSecurity.Compiled.Indexed
