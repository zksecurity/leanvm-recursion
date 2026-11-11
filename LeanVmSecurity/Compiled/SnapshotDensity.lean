/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.JointWitnessOracle

/-! Per-cell algebraic density for the frozen prefix of an actual joint-oracle execution. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled.JointWitnessOracle
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec Commit.RandomOracleTrace ChallengeSnapshot
open scoped ENNReal

variable {S α : Type} (family : Indexed.Family S)
variable [DecidableEq (Key family)]

/-- The candidate prefix uses only hashes read before the first selected challenge and earlier challenges. -/
noncomputable def frozenWords (program : OracleComp (Spec family) α)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) (key : Key family) :
    PrefixMessages (Indexed.coin family key.1) key.2 := by
  classical
  exact (presentation (family.params key.1)).snapshotMessages
    (freshen (before program table (.inr key)) []) key.2 (fun pre => (table (.inr ⟨key.1, pre⟩)).1)

/-- Resampling the selected challenge leaves the entire frozen production prefix unchanged. -/
theorem frozenWords_update (program : OracleComp (Spec family) α)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query)
    (key : Key family) (value : key.Challenge × GrindProbe) :
    frozenWords family program (Function.update table (.inr key) value) key =
      frozenWords family program table key := by
  classical
  unfold frozenWords
  rw [freshen_before_update]
  apply Presentation.snapshotMessages_congr
  intro ancestor member
  apply congrArg Prod.fst
  apply Function.update_of_ne
  intro same
  have sameKey := Sum.inr.inj same
  rcases key with ⟨statement, pre⟩
  have equal : ancestor = pre := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using sameKey
  subst ancestor
  exact CorrelationIntractable.not_mem_strictAncestors _ pre member

/-- A queried cell is bad for the single prefix fixed before its first answer. -/
def FrozenBad (program : OracleComp (Spec family) α) (key : Key family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) : Prop :=
  (Indexed.witnessRefinement family).toWitnessCIRelation.Bad key
    (frozenWords family program table key) (table (.inr key)).1

/-- The actual frozen-prefix bad event has the authored density under cell resampling. -/
theorem frozenBad_density (program : OracleComp (Spec family) α) (key : Key family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    Pr{let value ← ($ᵗ (key.Challenge × GrindProbe) : ProbComp (key.Challenge × GrindProbe))}[
      FrozenBad family program key (Function.update table (.inr key) value)] ≤
        Indexed.witnessQueryError family key := by
  classical
  simp only [FrozenBad, frozenWords_update, Function.update_self]
  apply SampleableType.prEvent_uniformSample_prod_le_of_forall_snd
  intro _
  exact ((Indexed.witnessRefinement family).toWitnessCIRelation.bad_bound key
    (frozenWords family program table key)).trans (Indexed.witness_error_le family key)

/-- On a nonexceptional trace, winning the exact oracle game with some listed record yields a
frozen-prefix bad event. -/
theorem experiment_frozenBad (A : OracleComp (Spec family) (List (Output family)))
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query)
    (good : ¬ Bad (MerkleTrace.references (roots family))
      (freshen (tableQueryLog (experiment family A) table) []))
    (won : evalWithAnswerFn (QueryImpl.ofFn table) (experiment family A) = true) :
    ∃ key, ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table ∧
      FrozenBad family (experiment family A) key table := by
  classical
  simp only [experiment, evalWithAnswerFn_bind, checkAll_eq] at won
  obtain ⟨output, member, win⟩ := List.any_eq_true.mp won
  have logged : ∀ entry ∈ tableQueryLog (check family (some output)) table,
      entry ∈ tableQueryLog (experiment family A) table := by
    intro entry entryMember
    rw [experiment, tableQueryLog_bind]
    exact List.mem_append_right _ (checkAll_log family _ table output member entry entryMember)
  obtain ⟨key, words, auth⟩ := output
  simp only [Indexed.checkWith, Bool.and_eq_true] at win
  have target : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table :=
    logged _ (check_target_queried family ⟨key, words, auth⟩ table)
  refine ⟨key, target, ?_⟩
  have related := composed_authenticated_first_snapshot (roots family) (experiment family A) table key
    target good (family.params key.1) key.2 words auth (fun _ member => member)
    (fun pre => (table (.inr ⟨key.1, pre⟩)).1)
    (fun pre => (Indexed.witnessRefinement family).toWitnessCIRelation.challengeEq ⟨key.1, pre⟩)
    win.1.1.2
    (by rw [OracleAuthentication.checkPrefix_eq]; exact win.1.2)
    (fun entry entryMember => logged entry (check_authentication_log family ⟨key, words, auth⟩ table entry entryMember))
  exact (Indexed.witnessRefinement family).toWitnessCIRelation.monotone key words
    (frozenWords family (experiment family A) table key) related
    (fun query => by simpa only [query, Bool.not_true, Bool.false_or] using win.1.1.1)
    (table (.inr key)).1
    (((Indexed.witnessRefinement family).toWitnessCIRelation.check_iff _ _ _).mp win.2)

end LeanVmSecurity.Compiled.JointWitnessOracle
