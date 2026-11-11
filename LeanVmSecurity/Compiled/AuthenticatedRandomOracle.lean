/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.SnapshotDensity
public import LeanVmSecurity.Compiled.FreshOracleLog

/-! Production authenticated algebraic checks have a random-oracle bound without an envelope assumption. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled.JointWitnessOracle
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec Commit.RandomOracleTrace ChallengeSnapshot
open scoped ENNReal

variable {S : Type} (family : Indexed.Family S) [DecidableEq (Key family)]

/-- On nonexceptional traces, adaptive algebraic success pays the actual program's query budget. -/
theorem good_experiment_le (A : OracleComp (Spec family) (Option (Output family)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family A) queries)
    (error : ℝ≥0∞) (errors : ∀ key,
      (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key = false →
        Indexed.witnessQueryError family key ≤ error) :
    Pr{let result ← (simulateQ randomOracle (experiment family A).withQueryLog).run' ∅}[
      result.1 = true ∧ ¬ Bad (MerkleTrace.references (roots family)) (freshen result.2 [])] ≤
        queries * error := by
  classical
  apply prEvent_randomOracle_le_of_bad_queries (experiment family A).withQueryLog queries
    ((isTotalQueryBound_withQueryLog_iff _ _).mpr bounded) _
    (fun query table => match query with
      | .inl _ => False
      | .inr key => FrozenBad family (experiment family A) key table) error
  · intro query table
    cases query with
    | inl input => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le.trans (zero_le)
    | inr key =>
        by_cases algebraic : (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key = false
        · exact (frozenBad_density family (experiment family A) key table).trans (errors key algebraic)
        · have empty : ∀ value, ¬ FrozenBad family (experiment family A) key
              (Function.update table (.inr key) value) := fun _ bad => algebraic bad.1
          exact (prEvent_eq_zero_of_forall_not _ _ empty).le.trans zero_le
  · intro table event
    rw [eval_withQueryLog] at event
    obtain ⟨key, queried, bad⟩ := experiment_frozenBad family A table event.2 event.1
    refine ⟨⟨.inr key, table (.inr key)⟩, ?_, bad⟩
    rw [tableLog_withQueryLog]
    exact queried

/-- Algebraic challenges carry their authored rank error; hashes and column-query ranks have zero charge. -/
noncomputable def queryError : ByteArray ⊕ Key family → ℝ≥0∞
  | .inl _ => 0
  | .inr key => if (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key then 0
      else Indexed.witnessQueryError family key

/-- Good-trace success is bounded by the sum of actual key-dependent algebraic charges along each run. -/
theorem good_experiment_le_weighted (A : OracleComp (Spec family) (Option (Output family)))
    (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound (experiment family A) ⟨queryError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment family A).withQueryLog).run' ∅}[
      result.1 = true ∧ ¬ Bad (MerkleTrace.references (roots family)) (freshen result.2 [])] ≤
        budget := by
  classical
  apply prEvent_randomOracle_le_of_bad_queries_weighted (experiment family A).withQueryLog
    (queryError family) budget ((costBound_withQueryLog_iff _ _ _).mpr bounded) _
    (fun query table => match query with
      | .inl _ => False
      | .inr key => FrozenBad family (experiment family A) key table)
  · intro query table
    cases query with
    | inl input => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le
    | inr key =>
        cases kind : (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key with
        | false =>
            rw [queryError, kind]
            exact frozenBad_density family (experiment family A) key table
        | true =>
            have empty : ∀ value, ¬ FrozenBad family (experiment family A) key
                (Function.update table (.inr key) value) := by
              intro value bad
              exact Bool.noConfusion (kind.symm.trans bad.1)
            simpa only [queryError, kind, ↓reduceIte] using
              (prEvent_eq_zero_of_forall_not _ _ empty).le
  · intro table event
    rw [eval_withQueryLog] at event
    obtain ⟨key, queried, bad⟩ := experiment_frozenBad family A table event.2 event.1
    refine ⟨⟨.inr key, table (.inr key)⟩, ?_, bad⟩
    rw [tableLog_withQueryLog]
    exact queried

/-- Hash exceptions in the exact same logged execution have the explicit 256-bit birthday bound. -/
theorem experiment_exception_le (A : OracleComp (Spec family) (Option (Output family)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family A) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (roots family key).length ≤ rootCount) :
    Pr{let result ← (simulateQ randomOracle (experiment family A).withQueryLog).run' ∅}[
      Bad (MerkleTrace.references (roots family)) (freshen result.2 [])] ≤
        ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  have bound := MerkleTrace.exception_probability_le (roots family) rootCount boundedRoots
    (experiment family A) queries bounded
  rw [← randomOracle_fresh_log] at bound
  simpa only [prEvent_map] using bound

/-- The shared-oracle authenticated witness game pays algebraic density plus chronological hash exceptions.
The budget includes adversary and verifier queries; no global authentication envelope is assumed. -/
theorem experiment_le (A : OracleComp (Spec family) (Option (Output family)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family A) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (roots family key).length ≤ rootCount)
    (error : ℝ≥0∞) (errors : ∀ key,
      (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key = false →
        Indexed.witnessQueryError family key ≤ error) :
    Pr{let won ← (simulateQ randomOracle (experiment family A)).run' ∅}[won = true] ≤
      queries * error + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  classical
  let run := (simulateQ randomOracle (experiment family A).withQueryLog).run' ∅
  have projection : Prod.fst <$> run = (simulateQ randomOracle (experiment family A)).run' ∅ := by
    have eq := congrArg (fun computation => Prod.fst <$> computation) (randomOracle_fresh_log (experiment family A))
    simpa only [Functor.map_map, Function.comp_def, handler_output, Bcs.cacheOf_nil, run] using eq
  have split := prEvent_le_prEvent_add_prEvent_and_not run
    (fun result => result.1 = true)
    (fun result => Bad (MerkleTrace.references (roots family)) (freshen result.2 []))
  have bound := split.trans (add_le_add
    (experiment_exception_le family A queries bounded rootCount boundedRoots)
    (good_experiment_le family A queries bounded error errors))
  rw [← projection, prEvent_map]
  exact bound.trans_eq (add_comm _ _)

/-- The authenticated game's key-dependent algebraic budget uses each queried statement and rank separately.
Hashes and column-query ranks contribute only to the chronological hash-exception term. -/
theorem experiment_le_weighted (A : OracleComp (Spec family) (Option (Output family)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family A) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (roots family key).length ≤ rootCount)
    (budget : ℝ≥0∞)
    (weighted : WorstCaseCostBound (experiment family A) ⟨queryError family⟩ budget) :
    Pr{let won ← (simulateQ randomOracle (experiment family A)).run' ∅}[won = true] ≤
      budget + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  classical
  let run := (simulateQ randomOracle (experiment family A).withQueryLog).run' ∅
  have projection : Prod.fst <$> run = (simulateQ randomOracle (experiment family A)).run' ∅ := by
    have eq := congrArg (fun computation => Prod.fst <$> computation) (randomOracle_fresh_log (experiment family A))
    simpa only [Functor.map_map, Function.comp_def, handler_output, Bcs.cacheOf_nil, run] using eq
  have split := prEvent_le_prEvent_add_prEvent_and_not run
    (fun result => result.1 = true)
    (fun result => Bad (MerkleTrace.references (roots family)) (freshen result.2 []))
  have bound := split.trans (add_le_add
    (experiment_exception_le family A queries bounded rootCount boundedRoots)
    (good_experiment_le_weighted family A budget weighted))
  rw [← projection, prEvent_map]
  exact bound.trans_eq (add_comm _ _)

/-- Independent private random tapes preserve uniform total and weighted oracle-budget bounds. -/
theorem randomized_experiment_le_weighted {Coins : Type} [SampleableType Coins]
    (A : Coins → OracleComp (Spec family) (Option (Output family)))
    (queries : ℕ) (bounded : ∀ coins, IsTotalQueryBound (experiment family (A coins)) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (roots family key).length ≤ rootCount)
    (budget : ℝ≥0∞)
    (weighted : ∀ coins, WorstCaseCostBound (experiment family (A coins)) ⟨queryError family⟩ budget) :
    Pr{let coins ← ($ᵗ Coins : ProbComp Coins);
       let won ← (simulateQ randomOracle (experiment family (A coins))).run' ∅}[won = true] ≤
      budget + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  simpa only [prEvent_norm] using
    (prEvent_bind_le_of_forall_le ($ᵗ Coins : ProbComp Coins)
      (fun coins => (simulateQ randomOracle (experiment family (A coins))).run' ∅)
      (fun won => won = true) (fun coins => experiment_le_weighted family (A coins) queries
        (bounded coins) rootCount boundedRoots budget (weighted coins)))

end LeanVmSecurity.Compiled.JointWitnessOracle
