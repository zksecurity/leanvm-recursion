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

/-- The low seventeen bits of the duplex squeeze that WHIR grinding discards right before a challenge. -/
abbrev GrindProbe := Fin (2 ^ 17)

/-- One oracle handles raw commitment bytes and the protocol's typed challenges. Each challenge answer
carries the grinding probe of its key, which only the grinding check reads. -/
abbrev Spec := MerkleTrace.Spec (fun key : Key family => key.Challenge × GrindProbe)

/-- The exact authenticated output accepted by the production witness-CI game. -/
abbrev Output := Indexed.WitnessOutput family

/-- Every earlier root in a selected key becomes protected when that key is queried. -/
def roots (key : Key family) : List Commit.Digest :=
  (presentation (family.params key.1)).prefixRoots key.2

/-- Read strict ancestor challenges and the selected challenge through the shared oracle. -/
noncomputable def readChallenges (key : Key family) :
    OracleComp (Spec family) (Table S PUnit (fun s => compiledCoin Commit.Digest (Indexed.coin family s))) := by
  classical
  exact do
    let answers ← simulateQ (fun q => liftM ((Spec family).query (.inr q)))
      (WitnessRandomOracle.readTable (fun q => (Classical.arbitrary q.Challenge, 0))
        (WitnessRandomOracle.verificationKeys key))
    return fun q => (answers q).1

/-- Deterministic challenge reads recover all coordinates needed by the exact checker. -/
theorem readChallenges_agrees (key : Key family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    ∀ q ∈ WitnessRandomOracle.verificationKeys key,
      evalWithAnswerFn (QueryImpl.ofFn table) (readChallenges family key) q = (table (.inr q)).1 := by
  classical
  intro q member
  have agrees := WitnessRandomOracle.readTable_agrees
    (fun q : Key family => ((Classical.arbitrary q.Challenge, 0) : q.Challenge × GrindProbe))
    (fun q => table (.inr q)) (WitnessRandomOracle.verificationKeys key) q member
  simp only [readChallenges, evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_simulateQ,
    evalWithAnswerFn_liftM_query, QueryImpl.ofFn] at agrees ⊢
  rw [agrees]

/-- The challenge verification log contains exactly the strict ancestors and target. -/
theorem readChallenges_log (key : Key family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    tableQueryLog (readChallenges family key) table =
      (WitnessRandomOracle.verificationKeys key).map (fun q => ⟨.inr q, table (.inr q)⟩) := by
  classical
  simp only [readChallenges, tableQueryLog_bind, tableQueryLog_pure, List.append_nil, tableQueryLog_simulateQ, evalWithAnswerFn_liftM_query,
    QueryImpl.ofFn_apply, WitnessRandomOracle.readTable_log, List.flatMap_map, tableQueryLog_query]
  exact (List.map_eq_flatMap ..).symm

/-- Reading the selected challenge and its ancestors charges one call per listed key. -/
theorem readChallenges_queryBound (key : Key family) :
    IsTotalQueryBound (readChallenges family key) (WitnessRandomOracle.verificationKeys key).length := by
  classical
  unfold readChallenges
  refine (isTotalQueryBound_bind (n₁ := (WitnessRandomOracle.verificationKeys key).length) (n₂ := 0) ?_
    (fun _ => by trivial)).mono (by omega)
  simpa only [Nat.mul_one] using
    (WitnessRandomOracle.readTable_queryBound
      (fun q : Key family => ((Classical.arbitrary q.Challenge, 0) : q.Challenge × GrindProbe))
      (WitnessRandomOracle.verificationKeys key)).simulateQ_of_step_le
      (impl := fun q : Key family => (liftM ((Spec family).query (.inr q)) :
        OracleComp (Spec family) (q.Challenge × GrindProbe))) (step := 1)
      (fun _ => ⟨Nat.zero_lt_one, fun _ => trivial⟩)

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
      Indexed.checkWith family (fun input => table (.inl input)) (fun key => (table (.inr key)).1) output := by
  cases output with
  | none => rfl
  | some output =>
      obtain ⟨key, words, auth⟩ := output
      simp only [check, evalWithAnswerFn_bind, evalWithAnswerFn_pure, OracleAuthentication.checkPrefix_eq, Indexed.checkWith]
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

/-- Check every record through the shared oracle; the game is won when some record passes. -/
noncomputable def checkAll : List (Output family) → OracleComp (Spec family) Bool
  | [] => pure false
  | output :: rest => do
      let won ← check family (some output)
      let others ← checkAll rest
      return won || others

/-- Replaying the record checker decides whether some record passes the hash-parameterized checker. -/
theorem checkAll_eq (outputs : List (Output family))
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    evalWithAnswerFn (QueryImpl.ofFn table) (checkAll family outputs) =
      outputs.any fun output =>
        Indexed.checkWith family (fun input => table (.inl input)) (fun key => (table (.inr key)).1) (some output) := by
  induction outputs with
  | nil => rfl
  | cons output rest ih =>
      rw [checkAll.eq_2]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, check_eq, ih, List.any_cons]

/-- Every query of a listed record's check belongs to the record checker's log. -/
theorem checkAll_log (outputs : List (Output family))
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query)
    (output : Output family) (member : output ∈ outputs) :
    ∀ entry ∈ tableQueryLog (check family (some output)) table,
      entry ∈ tableQueryLog (checkAll family outputs) table := by
  intro entry entryMember
  induction outputs with
  | nil => cases member
  | cons head rest ih =>
      rw [checkAll.eq_2]
      simp only [tableQueryLog_bind, tableQueryLog_pure, List.append_nil]
      rcases List.mem_cons.mp member with rfl | member
      · exact List.mem_append_left _ entryMember
      · exact List.mem_append_right _ (ih member)

/-- The adversary outputs a list of records; the verifier checks each on the shared cache. -/
noncomputable def experiment (A : OracleComp (Spec family) (List (Output family))) :
    OracleComp (Spec family) Bool :=
  A >>= checkAll family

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

/-- Checking a list of records costs the sum of the records' verifier budgets. -/
theorem checkAll_queryBound (outputs : List (Output family)) :
    IsTotalQueryBound (checkAll family outputs) (outputs.map (verificationQueries family)).sum := by
  induction outputs with
  | nil => trivial
  | cons output rest ih =>
      rw [checkAll.eq_2]
      simp only [List.map_cons, List.sum_cons]
      apply isTotalQueryBound_bind (check_queryBound family output)
      intro won
      simpa only [Nat.add_zero] using isTotalQueryBound_bind ih (n₂ := 0) (fun _ => by trivial)

/-- A uniform cap on the verification of every output list adds to the adversary's budget. -/
theorem experiment_queryBound (A : OracleComp (Spec family) (List (Output family)))
    (adversaryQueries verifierQueries : ℕ) (bounded : IsTotalQueryBound A adversaryQueries)
    (cap : ∀ outputs : List (Output family), (outputs.map (verificationQueries family)).sum ≤ verifierQueries) :
    IsTotalQueryBound (experiment family A) (adversaryQueries + verifierQueries) := by
  apply isTotalQueryBound_bind bounded
  intro outputs
  exact (checkAll_queryBound family outputs).mono (cap outputs)

end LeanVmSecurity.Compiled.JointWitnessOracle
