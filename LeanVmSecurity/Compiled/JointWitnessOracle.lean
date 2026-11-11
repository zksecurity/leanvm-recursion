/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.AuthenticatedSnapshot
public import LeanVmSecurity.Compiled.IndexedRandomOracle

/-! The production authenticated algebraic game with shared commitment and challenge oracles. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled.JointWitnessOracle
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec
open Commit.RandomOracleTrace ChallengeSnapshot
open scoped ENNReal

variable {S : Type} (family : Indexed.Family S)

/-- Keys retain their statement, announcement and exact strict production prefix. -/
abbrev Key := WitnessRandomOracle.ChallengeKey (Com := Commit.Digest) (Indexed.coin family)

/-- One oracle handles raw commitment bytes and the protocol's typed challenges. -/
abbrev Spec := MerkleTrace.Spec (fun key : Key family => key.Challenge)

/-- The exact authenticated output accepted by the production witness-CI game. -/
abbrev Output := WitnessCIOutput (Indexed.witnessRefinement family).toWitnessCIRelation

/-- Every earlier root in a selected key becomes protected when that key is queried. -/
def roots (key : Key family) : List Commit.Digest :=
  (presentation (family.params key.1)).prefixRoots key.2

/-- Read strict ancestor challenges and the selected challenge through the shared oracle. -/
noncomputable def readChallenges (key : Key family) :
    OracleComp (Spec family) (Table S PUnit (fun s => compiledCoin Commit.Digest (Indexed.coin family s))) := by
  classical
  exact simulateQ (fun q => liftM ((Spec family).query (.inr q)))
    (WitnessRandomOracle.readTable (fun q => Classical.arbitrary q.Challenge)
      (WitnessRandomOracle.verificationKeys key))

/-- Deterministic challenge reads recover all coordinates needed by the exact checker. -/
theorem readChallenges_agrees (key : Key family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    ∀ q ∈ WitnessRandomOracle.verificationKeys key,
      evalWithAnswerFn (QueryImpl.ofFn table) (readChallenges family key) q = table (.inr q) := by
  classical
  simpa only [readChallenges, evalWithAnswerFn_simulateQ, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, QueryImpl.ofFn] using
    WitnessRandomOracle.readTable_agrees (fun q : Key family => Classical.arbitrary q.Challenge)
      (fun q => table (.inr q)) (WitnessRandomOracle.verificationKeys key)

/-- The challenge verification log contains exactly the strict ancestors and target. -/
theorem readChallenges_log (key : Key family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    tableQueryLog (readChallenges family key) table =
      (WitnessRandomOracle.verificationKeys key).map (fun q => ⟨.inr q, table (.inr q)⟩) := by
  classical
  simp only [readChallenges, tableQueryLog_simulateQ, evalWithAnswerFn_liftM_query,
    QueryImpl.ofFn_apply, WitnessRandomOracle.readTable_log, List.flatMap_map, tableQueryLog_query]
  exact (List.map_eq_flatMap ..).symm

/-- Reading the selected challenge and its ancestors charges one call per listed key. -/
theorem readChallenges_queryBound (key : Key family) :
    IsTotalQueryBound (readChallenges family key) (WitnessRandomOracle.verificationKeys key).length := by
  classical
  unfold readChallenges
  simpa only [Nat.mul_one] using
    (WitnessRandomOracle.readTable_queryBound
      (fun q : Key family => Classical.arbitrary q.Challenge)
      (WitnessRandomOracle.verificationKeys key)).simulateQ_of_step_le
      (impl := fun q : Key family => (liftM ((Spec family).query (.inr q)) :
        OracleComp (Spec family) q.Challenge)) (step := 1)
      (fun _ => ⟨Nat.zero_lt_one, fun _ => trivial⟩)

/-- Deterministic witness checking with the same raw hash used for every commitment. -/
def checkWith (hash : ByteArray → Commit.Digest)
    (challenges : Table S PUnit (fun s => compiledCoin Commit.Digest (Indexed.coin family s)))
    (output : Option (Output family)) : Bool := match output with
  | none => false
  | some ⟨key, words, auth⟩ =>
      let relation := (Indexed.witnessRefinement family).toWitnessCIRelation
      (!relation.isQuery key || relation.complete key words) &&
        prefixConsistent (Indexed.coin family key.1) key.2 words (Table.fibre challenges key.1)
          (fun pre => relation.challengeEq ⟨key.1, pre⟩) &&
        (presentation (family.params key.1)).authenticatePrefixWith hash key.2 words auth &&
        relation.check key words (challenges key)

/-- The joint checker specializes exactly to the concrete production witness checker. -/
theorem checkWith_concrete
    (challenges : Table S PUnit (fun s => compiledCoin Commit.Digest (Indexed.coin family s)))
    (output : Option (Output family)) :
    checkWith family Commit.hash challenges output =
      witnessCheck (Indexed.witnessRefinement family).toWitnessCIRelation challenges output := by
  cases output with
  | none => rfl
  | some output =>
      simp only [checkWith, witnessCheck, Presentation.authenticatePrefixWith_concrete]
      rfl

/-- Authentication and all challenge checks run on the adversary's shared cached oracle. -/
noncomputable def check (output : Option (Output family)) : OracleComp (Spec family) Bool :=
  match output with
  | none => pure false
  | some ⟨key, words, auth⟩ => do
      let authenticated ← OracleAuthentication.checkPrefix (presentation (family.params key.1)) key.2 words auth
      let challenges ← readChallenges family key
      let relation := (Indexed.witnessRefinement family).toWitnessCIRelation
      return (!relation.isQuery key || relation.complete key words) &&
        prefixConsistent (Indexed.coin family key.1) key.2 words (Table.fibre challenges key.1)
          (fun pre => relation.challengeEq ⟨key.1, pre⟩) &&
        authenticated && relation.check key words (challenges key)

/-- Replaying the shared-oracle checker gives the exact hash-parameterized witness predicate. -/
theorem check_eq (output : Option (Output family))
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    evalWithAnswerFn (QueryImpl.ofFn table) (check family output) =
      checkWith family (fun input => table (.inl input)) (fun key => table (.inr key)) output := by
  cases output with
  | none => rfl
  | some output =>
      obtain ⟨key, words, auth⟩ := output
      simp only [check, evalWithAnswerFn_bind, evalWithAnswerFn_pure, OracleAuthentication.checkPrefix_eq, checkWith]
      apply congrArg₂ Bool.and
      · apply congrArg (fun b => ((!((Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key) ||
          (Indexed.witnessRefinement family).toWitnessCIRelation.complete key words) && b) && _)
        apply WitnessRandomOracle.prefixConsistent_congr
        intro pre member
        exact readChallenges_agrees family key table ⟨key.1, pre⟩
          (List.mem_append_left _ (List.mem_map.mpr ⟨pre, member, rfl⟩))
      · exact congrArg ((Indexed.witnessRefinement family).toWitnessCIRelation.check key words)
          (readChallenges_agrees family key table key (WitnessRandomOracle.target_mem_verificationKeys key))

/-- Every authentication query belongs to the actual witness checker's execution log. -/
theorem check_authentication_log (output : Output family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    ∀ entry ∈ tableQueryLog
      (OracleAuthentication.checkPrefix (presentation (family.params output.1.1)) output.1.2 output.2.1 output.2.2) table,
      entry ∈ tableQueryLog (check family (some output)) table := by
  intro entry member
  rw [check, tableQueryLog_bind]
  exact List.mem_append_left _ member

/-- The verifier itself queries the selected challenge even if the adversary omitted it. -/
theorem check_target_queried (output : Output family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    ⟨.inr output.1, table (.inr output.1)⟩ ∈ tableQueryLog (check family (some output)) table := by
  simp only [check, tableQueryLog_bind, tableQueryLog_pure, List.append_nil, readChallenges_log]
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨output.1, WitnessRandomOracle.target_mem_verificationKeys output.1, rfl⟩)

/-- The adversary and verification share one random-oracle cache for both namespaces. -/
noncomputable def experiment (A : OracleComp (Spec family) (Option (Output family))) : OracleComp (Spec family) Bool :=
  A >>= check family

/-- The verifier charges all raw authentication inputs and all ancestor/target challenge reads. -/
def verificationQueries (output : Output family) : ℕ :=
  ((presentation (family.params output.1.1)).authenticationInputs output.1.2 output.2.2).length +
    (WitnessRandomOracle.verificationKeys output.1).length

/-- Authentication and challenge replay compose to the stated complete verifier query budget. -/
theorem check_queryBound (output : Output family) :
    IsTotalQueryBound (check family (some output)) (verificationQueries family output) := by
  obtain ⟨key, words, auth⟩ := output
  unfold check verificationQueries
  apply isTotalQueryBound_bind (OracleAuthentication.checkPrefix_queryBound _ _ _ _)
  intro authenticated
  simpa only [Nat.add_zero] using
    isTotalQueryBound_bind (readChallenges_queryBound family key) (n₂ := 0) (fun _ => by trivial)

/-- A uniform cap on output verification adds to the adversary's budget, including rejected outputs. -/
theorem experiment_queryBound (A : OracleComp (Spec family) (Option (Output family)))
    (adversaryQueries verifierQueries : ℕ) (bounded : IsTotalQueryBound A adversaryQueries)
    (cap : ∀ output, verificationQueries family output ≤ verifierQueries) :
    IsTotalQueryBound (experiment family A) (adversaryQueries + verifierQueries) := by
  apply isTotalQueryBound_bind bounded
  intro output
  cases output with
  | none => trivial
  | some output => exact (check_queryBound family output).mono (cap output)

end LeanVmSecurity.Compiled.JointWitnessOracle
