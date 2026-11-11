/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WitnessCertificate

/-! Certified preparation of every authenticated witness checker along one extracted path. -/

set_option Elab.async false
set_option smartUnfolding true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

@[expose] public section
open Interaction Interaction.Oracle Interaction.Oracle.Security
open Interaction.Oracle.Security.StateRestoration
namespace Interaction.Oracle.Security.StandardBcs

/-- Prepare every local checker in one traversal, retaining shared decoded-prefix data. -/
def BadAnnotation.prepareCheckers {Com Result : Type} [DecidableEq Com] :
    {protocol : Protocol} → (coin : PublicCoin protocol) → (schemas : BadSchemas coin) →
    {state : KnowledgeState} → (extractor : RoundExtractor protocol.tree state) →
    BadAnnotation coin schemas extractor →
    (path : (compile Com coin).tree.ExecutionPath) → ExtractedMessages coin path →
    PrefixTable PUnit (compiledCoin Com coin) →
    ((pre : Prefix PUnit (compiledCoin Com coin)) → PrefixMessages coin pre → (Unit → Bool) → Result) →
    List Result
  | _, .done, _, _, _, _, _, _, _, _ => []
  | _, @PublicCoin.sender _ _ _ next, schemas, _, extractor, annotation, path, messages, table, finish =>
      prepareCheckers (next path.1) (schemas path.1) (extractor path.1).2.2 (annotation path.1)
        path.2 messages (fun pre => table ⟨path.1, pre⟩)
        (fun pre words => finish ⟨path.1, pre⟩ words)
  | _, @PublicCoin.oracle _ _ _ _ next, schemas, _, extractor, annotation, path, messages, table, finish =>
      prepareCheckers next schemas (extractor (messages (.inl ()))).2.2 (annotation (messages (.inl ())))
        path.2 (fun i => messages (.inr i)) (fun pre => table ⟨path.1, pre⟩)
        (fun pre words => finish ⟨path.1, pre⟩ ⟨messages (.inl ()), words⟩)
  | _, @PublicCoin.challenge _ _ _ next, schemas, _, extractor, annotation, path, messages, table, finish =>
      finish (.inl PUnit.unit) PUnit.unit (fun _ => schemas.1.check annotation.1 (table (.inl PUnit.unit))) ::
        prepareCheckers next schemas.2 (extractor path.1).2.2 (annotation.2.2 path.1)
          path.2 messages (fun pre => table (.inr ⟨PUnit.unit, pre⟩))
          (fun pre words => finish (.inr ⟨PUnit.unit, pre⟩) ⟨path.1, words⟩)

/-- Prepare local inputs without evaluating the extractor retained only in their type indices. -/
def BadAnnotation.prepareErasedCheckers {Com Result : Type} [DecidableEq Com] :
    {protocol : Protocol} → (coin : PublicCoin protocol) → (schemas : BadSchemas coin) →
    (extractor : Erased ((state : KnowledgeState) × RoundExtractor protocol.tree state)) →
    BadAnnotation coin schemas extractor.out.2 →
    (path : (compile Com coin).tree.ExecutionPath) → ExtractedMessages coin path →
    PrefixTable PUnit (compiledCoin Com coin) →
    ((pre : Prefix PUnit (compiledCoin Com coin)) → PrefixMessages coin pre → (Unit → Bool) → Result) →
    List Result
  | _, .done, _, _, _, _, _, _, _ => []
  | _, @PublicCoin.sender _ _ _ next, schemas, extractor, annotation, path, messages, table, finish =>
      prepareErasedCheckers (next path.1) (schemas path.1) (Erased.mk ⟨(extractor.out.2 path.1).1, (extractor.out.2 path.1).2.2⟩)
        (by rw [Erased.out_mk]; exact annotation path.1)
        path.2 messages (fun pre => table ⟨path.1, pre⟩)
        (fun pre words => finish ⟨path.1, pre⟩ words)
  | _, @PublicCoin.oracle _ _ _ _ next, schemas, extractor, annotation, path, messages, table, finish =>
      prepareErasedCheckers next schemas (Erased.mk ⟨(extractor.out.2 (messages (.inl ()))).1,
          (extractor.out.2 (messages (.inl ()))).2.2⟩)
        (by rw [Erased.out_mk]; exact annotation (messages (.inl ())))
        path.2 (fun i => messages (.inr i)) (fun pre => table ⟨path.1, pre⟩)
        (fun pre words => finish ⟨path.1, pre⟩ ⟨messages (.inl ()), words⟩)
  | _, @PublicCoin.challenge _ _ _ next, schemas, extractor, annotation, path, messages, table, finish =>
      finish (.inl PUnit.unit) PUnit.unit (fun _ => schemas.1.check annotation.1 (table (.inl PUnit.unit))) ::
        prepareErasedCheckers next schemas.2 (Erased.mk ⟨(extractor.out.2 path.1).1, (extractor.out.2 path.1).2.2⟩)
          (by rw [Erased.out_mk]; exact annotation.2.2 path.1)
          path.2 messages (fun pre => table (.inr ⟨PUnit.unit, pre⟩))
          (fun pre words => finish (.inr ⟨PUnit.unit, pre⟩) ⟨path.1, words⟩)

/-- Equal packed extractor indices and annotations prepare the same local checker list. -/
theorem BadAnnotation.prepareCheckers_index_eq {Com Result : Type} [DecidableEq Com]
    {protocol : Protocol} (coin : PublicCoin protocol) (schemas : BadSchemas coin)
    {first second : (state : KnowledgeState) × RoundExtractor protocol.tree state}
    (same : first = second)
    (left : BadAnnotation coin schemas first.2) (right : BadAnnotation coin schemas second.2)
    (annotations : HEq left right)
    (path : (compile Com coin).tree.ExecutionPath) (messages : ExtractedMessages coin path)
    (table : PrefixTable PUnit (compiledCoin Com coin))
    (finish : (pre : Prefix PUnit (compiledCoin Com coin)) → PrefixMessages coin pre → (Unit → Bool) → Result) :
    prepareCheckers coin schemas first.2 left path messages table finish =
      prepareCheckers coin schemas second.2 right path messages table finish := by
  cases same
  cases annotations
  rfl

/-- Erasing the extractor index preserves every prepared local checker. -/
theorem BadAnnotation.prepareErasedCheckers_eq {Com Result : Type} [DecidableEq Com]
    {protocol : Protocol} (coin : PublicCoin protocol) (schemas : BadSchemas coin)
    (extractor : Erased ((state : KnowledgeState) × RoundExtractor protocol.tree state))
    (annotation : BadAnnotation coin schemas extractor.out.2)
    (path : (compile Com coin).tree.ExecutionPath) (messages : ExtractedMessages coin path)
    (table : PrefixTable PUnit (compiledCoin Com coin))
    (finish : (pre : Prefix PUnit (compiledCoin Com coin)) → PrefixMessages coin pre → (Unit → Bool) → Result) :
    prepareErasedCheckers coin schemas extractor annotation path messages table finish =
      prepareCheckers coin schemas extractor.out.2 annotation path messages table finish := by
  induction coin with
  | done => rfl
  | sender next ih =>
      simp only [prepareErasedCheckers, prepareCheckers]
      rw [ih path.1]
      exact prepareCheckers_index_eq _ _ (Erased.out_mk _) _ _ (cast_heq _ _) _ _ _ _
  | oracle next ih =>
      simp only [prepareErasedCheckers, prepareCheckers]
      rw [ih]
      exact prepareCheckers_index_eq _ _ (Erased.out_mk _) _ _ (cast_heq _ _) _ _ _ _
  | challenge next ih =>
      simp only [prepareErasedCheckers, prepareCheckers]
      congr 1
      rw [ih]
      exact prepareCheckers_index_eq _ _ (Erased.out_mk _) _ _ (cast_heq _ _) _ _ _ _

/-- Runtime preparation erases the proof-indexed extractor before traversing the actual path. -/
def BadAnnotation.prepareCheckersErased {Com Result : Type} [DecidableEq Com]
    {protocol : Protocol} (coin : PublicCoin protocol) (schemas : BadSchemas coin)
    {state : KnowledgeState} (extractor : RoundExtractor protocol.tree state)
    (annotation : BadAnnotation coin schemas extractor)
    (path : (compile Com coin).tree.ExecutionPath) (messages : ExtractedMessages coin path)
    (table : PrefixTable PUnit (compiledCoin Com coin))
    (finish : (pre : Prefix PUnit (compiledCoin Com coin)) → PrefixMessages coin pre → (Unit → Bool) → Result) :
    List Result :=
  prepareErasedCheckers coin schemas (Erased.mk ⟨state, extractor⟩)
    (by rw [Erased.out_mk]; exact annotation) path messages table finish

/-- Erased runtime preparation computes exactly the original checker list. -/
@[csimp] theorem BadAnnotation.prepareCheckers_code : @prepareCheckers = @prepareCheckersErased := by
  funext Com Result inst protocol coin schemas state extractor annotation path messages table finish
  symm
  unfold prepareCheckersErased
  rw [prepareErasedCheckers_eq]
  exact prepareCheckers_index_eq _ _ (Erased.out_mk _) _ _ (cast_heq _ _) _ _ _ _

/-- Each prepared checker is exactly the original strict-prefix checker at the same rank. -/
theorem BadAnnotation.prepareCheckers_getElem? {Com Result : Type} [DecidableEq Com]
    {protocol : Protocol} (coin : PublicCoin protocol) (schemas : BadSchemas coin)
    {state : KnowledgeState} (extractor : RoundExtractor protocol.tree state)
    (annotation : BadAnnotation coin schemas extractor)
    (path : (compile Com coin).tree.ExecutionPath) (messages : ExtractedMessages coin path)
    (table : PrefixTable PUnit (compiledCoin Com coin))
    (finish : (pre : Prefix PUnit (compiledCoin Com coin)) → PrefixMessages coin pre → (Unit → Bool) → Result)
    (rank : Nat) :
    (annotation.prepareCheckers coin schemas extractor path messages table finish)[rank]? =
      (selectedPrefix coin path messages rank).map fun selected =>
        finish selected.1 selected.2 (fun _ => (schemaAt coin schemas selected.1).check
          (annotatedInput coin schemas extractor annotation selected.1 selected.2) (table selected.1)) := by
  induction coin generalizing state rank with
  | done => rfl
  | sender next ih =>
      simp only [BadAnnotation.prepareCheckers, selectedPrefix, Option.map_map]
      exact ih path.1 _ _ _ _ _ _ _ _
  | oracle next ih =>
      simp only [BadAnnotation.prepareCheckers, selectedPrefix, Option.map_map]
      exact ih _ _ _ _ _ _ _ _
  | challenge next ih =>
      cases rank with
      | zero => rfl
      | succ rank =>
          simp only [BadAnnotation.prepareCheckers, List.getElem?_cons_succ, selectedPrefix, Option.map_map]
          exact ih _ _ _ _ _ _ _ _
end Interaction.Oracle.Security.StandardBcs

set_option smartUnfolding false

namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- The complete executable factors of one authenticated witness-CI game. -/
structure WitnessCheckResult where
  /-- Query ranks enter the game only on complete prefixes. -/
  isQuery : Bool
  /-- Every committed word read by a query event reveals all of its columns. -/
  complete : Bool
  /-- Every earlier retained challenge matches the table. -/
  consistent : Bool
  /-- All revealed columns authenticate under the key. -/
  authenticated : Bool
  /-- The actual algebraic bad-event decision. -/
  bad : Bool

/-- The complete game accepts exactly when every required factor accepts. -/
def WitnessCheckResult.wins (result : WitnessCheckResult) : Bool :=
  (!result.isQuery || result.complete) && result.consistent && result.authenticated && result.bad

/-- Prepare full game checks while sharing the decoded candidate lists along the actual masked path. -/
@[noinline, nospecialize] def preparedWitnessChecks {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (path : (compile Commit.Digest (coin params)).tree.ExecutionPath)
    (messages : ExtractedMessages (coin params) path)
    (table : StateRestoration.Table PUnit PUnit (fun _ => compiledCoin Commit.Digest (coin params)))
    (authentication : (pre : StateRestoration.Prefix PUnit (compiledCoin Commit.Digest (coin params))) →
      (presentation params).PrefixAuthentication pre) :
    List (Unit → WitnessCIOutput (witnessCertificate params).toWitnessCIRelation × WitnessCheckResult) :=
  BadAnnotation.prepareCheckers (coin params) (composedSchemas params) (extractor params)
    (composedAnnotation params) path messages (StateRestoration.Table.fibre table PUnit.unit)
    fun pre words checkBad => fun _ =>
      let key : StateRestoration.Key PUnit PUnit (fun _ => compiledCoin Commit.Digest (coin params)) :=
        ⟨PUnit.unit, pre⟩
      let auth := authentication pre
      let relation := (witnessCertificate params).toWitnessCIRelation
      (⟨key, words, auth⟩,
        { isQuery := relation.isQuery key
          complete := relation.complete key words
          consistent := prefixConsistent (coin params) pre words
            (StateRestoration.Table.fibre table PUnit.unit) (fun pre => relation.challengeEq ⟨PUnit.unit, pre⟩)
          authenticated := relation.authenticate key words auth
          bad := checkBad () })

/-- Every prepared result equals the original witness checker on the same extracted prefix. -/
theorem preparedWitnessChecks_wins {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : Nat}
    (params : Compose.Parameters prog input M p)
    (path : (compile Commit.Digest (coin params)).tree.ExecutionPath)
    (messages : ExtractedMessages (coin params) path)
    (table : StateRestoration.Table PUnit PUnit (fun _ => compiledCoin Commit.Digest (coin params)))
    (authentication : (pre : StateRestoration.Prefix PUnit (compiledCoin Commit.Digest (coin params))) →
      (presentation params).PrefixAuthentication pre) (rank : Nat) :
    ((preparedWitnessChecks params path messages table authentication)[rank]?).map
      (fun check => (check ()).2.wins) =
    (selectedPrefix (coin params) path messages rank).map fun selected =>
      witnessCheck (witnessCertificate params).toWitnessCIRelation table
        (some ⟨⟨PUnit.unit, selected.1⟩, selected.2, authentication selected.1⟩) := by
  unfold preparedWitnessChecks
  rw [BadAnnotation.prepareCheckers_getElem?]
  simp only [Option.map_map]
  rfl

end LeanVmSecurity.Compiled
