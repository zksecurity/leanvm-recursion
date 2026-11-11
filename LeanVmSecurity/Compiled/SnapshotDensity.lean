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
    (freshen (before program table (.inr key)) []) key.2 (fun pre => table (.inr ⟨key.1, pre⟩))

/-- Resampling the selected challenge leaves the entire frozen production prefix unchanged. -/
theorem frozenWords_update (program : OracleComp (Spec family) α)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query)
    (key : Key family) (value : key.Challenge) :
    frozenWords family program (Function.update table (.inr key) value) key =
      frozenWords family program table key := by
  classical
  unfold frozenWords
  rw [freshen_before_update]
  apply Presentation.snapshotMessages_congr
  intro ancestor member
  apply Function.update_of_ne
  intro same
  have sameKey := Sum.inr.inj same
  rcases key with ⟨statement, pre⟩
  have equal : ancestor = pre := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using sameKey
  subst ancestor
  exact CorrelationIntractable.not_mem_strictAncestors _ pre member

/-- A queried algebraic cell is bad for the single prefix fixed before its first answer. -/
def FrozenBad (program : OracleComp (Spec family) α) (key : Key family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) : Prop :=
  (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key = false ∧
    (Indexed.witnessRefinement family).toWitnessCIRelation.Bad key
      (frozenWords family program table key) (table (.inr key))

/-- The actual frozen-prefix bad event has the authored algebraic density under cell resampling. -/
theorem frozenBad_density (program : OracleComp (Spec family) α) (key : Key family)
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query) :
    Pr{let value ← ($ᵗ key.Challenge : ProbComp key.Challenge)}[
      FrozenBad family program key (Function.update table (.inr key) value)] ≤
        Indexed.witnessQueryError family key := by
  classical
  by_cases algebraic : (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key = false
  · simp only [FrozenBad, algebraic, true_and, frozenWords_update, Function.update_self]
    exact ((Indexed.witnessRefinement family).toWitnessCIRelation.bad_bound key
      (frozenWords family program table key) algebraic).trans (Indexed.witness_error_le family key)
  · have empty : ∀ value, ¬ FrozenBad family program key (Function.update table (.inr key) value) :=
      fun _ bad => algebraic bad.1
    exact (prEvent_eq_zero_of_forall_not _ _ empty).le.trans (zero_le)

/-- On a nonexceptional trace, winning the exact oracle game yields a frozen-prefix algebraic event. -/
theorem experiment_frozenBad (A : OracleComp (Spec family) (Option (Output family)))
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query)
    (good : ¬ Bad (MerkleTrace.references (roots family))
      (freshen (tableQueryLog (experiment family A) table) []))
    (won : evalWithAnswerFn (QueryImpl.ofFn table) (experiment family A) = true) :
    ∃ key, ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table ∧
      FrozenBad family (experiment family A) key table := by
  classical
  simp only [experiment, evalWithAnswerFn_bind, check_eq] at won
  cases result : evalWithAnswerFn (QueryImpl.ofFn table) A with
  | none => simp only [result, checkWith, Bool.false_eq_true] at won
  | some output =>
      rw [result] at won
      obtain ⟨key, words, auth⟩ := output
      have win := won
      simp only [checkWith, Bool.and_eq_true, Bool.not_eq_true'] at win
      have target : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table := by
        rw [experiment, tableQueryLog_bind, result]
        exact List.mem_append_right _ (check_target_queried family ⟨key, words, auth⟩ table)
      refine ⟨key, target, win.1.1.1, ?_⟩
      have related := composed_authenticated_first_snapshot (roots family) (experiment family A) table key
        target good (family.params key.1) key.2 words auth (fun _ member => member)
        (fun pre => table (.inr ⟨key.1, pre⟩))
        (fun pre => (Indexed.witnessRefinement family).toWitnessCIRelation.challengeEq ⟨key.1, pre⟩)
        win.1.1.2
        (by rw [OracleAuthentication.checkPrefix_eq]; exact win.1.2)
        (fun entry member => by
          rw [experiment, tableQueryLog_bind, result]
          exact List.mem_append_right _ (check_authentication_log family ⟨key, words, auth⟩ table entry member))
      exact (Indexed.witnessRefinement family).toWitnessCIRelation.monotone key words
        (frozenWords family (experiment family A) table key) related (table (.inr key))
        (((Indexed.witnessRefinement family).toWitnessCIRelation.check_iff _ _ _).mp win.2)

end LeanVmSecurity.Compiled.JointWitnessOracle
