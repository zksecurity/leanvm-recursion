/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RefinementTransport

/-! Prefix-indexed executable refinements under concrete presentation and sequential composition. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- Identical extractors have identical local escape events at every node. -/
theorem localEscapeSubset_refl : {tree : Oracle.TypeTree} → {state : KnowledgeState} →
    (extractor : RoundExtractor tree state) → LocalEscapeSubset extractor extractor
  | .done, _, _ => trivial
  | .public _ _, _, extractor => ⟨fun _ bad => bad, fun move => localEscapeSubset_refl (extractor move).2.2⟩
  | .oracle _ _, _, extractor => ⟨fun _ bad => bad, fun word => localEscapeSubset_refl (extractor word).2.2⟩

/-- Replacing a compatible root carrier preserves every local escape. -/
theorem changeInputState_localEscapeSubset {tree : Oracle.TypeTree} {state : KnowledgeState}
    (extractor : RoundExtractor tree state) (input : KnowledgeState)
    (equiv : input.Witness ≃ state.Witness)
    (compatible : ∀ witness, input.holds witness ↔ state.holds (equiv witness)) :
    LocalEscapeSubset extractor (extractor.changeInputState input equiv) := by
  cases tree with
  | done => trivial
  | «public» Moves next =>
      exact ⟨fun r bad => (RoundExtractor.badChallenge_changeInputState extractor input equiv compatible r).mp bad,
        fun move => localEscapeSubset_refl (extractor move).2.2⟩
  | oracle Messages next =>
      refine ⟨?_, fun word => localEscapeSubset_refl (extractor word).2.2⟩
      rintro word ⟨witness, wrong, good⟩
      refine ⟨witness, ?_, good⟩
      intro known
      exact wrong ((compatible _).mpr (by simpa only [RoundExtractor.changeInputState, Equiv.apply_symm_apply] using known))

/-- Root-carrier changes preserve the same executable annotation after normalization. -/
def Presentation.changeInputAnnotation {original : Protocol} (presentation : Presentation original)
    {state : KnowledgeState} (extractor : RoundExtractor original.tree state)
    (input : KnowledgeState) (equiv : input.Witness ≃ state.Witness)
    (compatible : ∀ witness, input.holds witness ↔ state.holds (equiv witness))
    (schemas : BadSchemas presentation.coin)
    (annotation : BadAnnotation presentation.coin schemas (presentation.extractor extractor)) :
    BadAnnotation presentation.coin schemas (presentation.extractor (extractor.changeInputState input equiv)) :=
  transportAnnotation presentation.coin schemas _ _
    (presentation.localEscapeSubset _ _ (changeInputState_localEscapeSubset extractor input equiv compatible)) annotation

/-- A structural presentation retains every authored node without a causal projection. -/
def Presentation.Structural : {original : Protocol} → Presentation original → Prop
  | _, .refine _ _ => False
  | _, .done => True
  | _, @Presentation.sender _ _ _ _ next => ∀ move, (next move).Structural
  | _, @Presentation.reveal _ _ _ _ _ next => next.Structural
  | _, @Presentation.merkle _ _ _ _ _ next => next.Structural
  | _, @Presentation.announce _ _ _ _ _ next => ∀ move, (next move).Structural
  | _, .grind _ next => next.Structural
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next => next.Structural

/-- Append the runtime schemas along the actual structural presentation. -/
def Presentation.appendSchemas {second : Protocol} (suffix : Presentation second)
    (suffixSchemas : BadSchemas suffix.coin) : {first : Protocol} → (presentation : Presentation first) →
    presentation.Structural → BadSchemas presentation.coin → BadSchemas (presentation.append suffix).coin
  | _, .refine _ _, valid, _ => valid.elim
  | _, .done, _, _ => suffixSchemas
  | _, @Presentation.sender _ _ _ _ next, valid, schemas => fun move =>
      Presentation.appendSchemas suffix suffixSchemas (next move) (valid move) (schemas move)
  | _, @Presentation.reveal _ _ _ _ _ next, valid, schemas => fun message => Presentation.appendSchemas suffix suffixSchemas next valid (schemas message)
  | _, @Presentation.merkle _ _ _ _ _ next, valid, schemas => Presentation.appendSchemas suffix suffixSchemas next valid schemas
  | _, @Presentation.announce _ _ _ _ _ next, valid, schemas => fun move =>
      Presentation.appendSchemas suffix suffixSchemas (next move) (valid move) (schemas move)
  | _, .grind _ next, valid, schemas => fun move => Presentation.appendSchemas suffix suffixSchemas next valid (schemas move)
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, valid, schemas =>
      ⟨schemas.1, Presentation.appendSchemas suffix suffixSchemas next valid schemas.2⟩

/-- Transport an appended extractor and its suffix annotations across an authored protocol equality. -/
def appendAnnotation_transport {first next second : Protocol} (equal : first = next)
    (presentation : Presentation next) (suffix : Presentation second)
    (schemas : BadSchemas presentation.coin) (suffixSchemas : BadSchemas suffix.coin)
    (valid : presentation.Structural) {state : KnowledgeState}
    (firstExtractor : RoundExtractor first.tree state)
    (annotation : BadAnnotation presentation.coin schemas (presentation.extractor (equal ▸ firstExtractor)))
    (secondExtractor : (path : first.tree.ExecutionPath) →
      RoundExtractor second.tree (firstExtractor.terminalState path))
    (secondAnnotation : (path : first.tree.ExecutionPath) →
      BadAnnotation suffix.coin suffixSchemas (suffix.extractor (secondExtractor path)))
    (build : ∀ (extractor : RoundExtractor next.tree state),
      BadAnnotation presentation.coin schemas (presentation.extractor extractor) →
      ∀ (after : (path : next.tree.ExecutionPath) →
        RoundExtractor second.tree (extractor.terminalState path)),
      ((path : next.tree.ExecutionPath) → BadAnnotation suffix.coin suffixSchemas (suffix.extractor (after path))) →
      BadAnnotation (presentation.append suffix).coin
        (Presentation.appendSchemas suffix suffixSchemas presentation valid schemas)
        ((presentation.append suffix).extractor (extractor.append (fun _ => second.tree) after))) :
    BadAnnotation (presentation.append suffix).coin
      (Presentation.appendSchemas suffix suffixSchemas presentation valid schemas)
      ((presentation.append suffix).extractor
        (congrArg (fun protocol => Compose.appendProtocol protocol second) equal ▸
          (show RoundExtractor (Compose.appendProtocol first second).tree state from
            firstExtractor.append (fun _ => second.tree) secondExtractor))) := by
  subst next
  exact build firstExtractor annotation secondExtractor secondAnnotation

/-- The suffix annotation reads the complete extracted first prefix under the concrete presentation. -/
def Presentation.appendAnnotation {first second : Protocol} (presentation : Presentation first)
    (suffix : Presentation second) (valid : presentation.Structural)
    (schemas : BadSchemas presentation.coin) (suffixSchemas : BadSchemas suffix.coin)
    {state : KnowledgeState} (firstExtractor : RoundExtractor first.tree state)
    (annotation : BadAnnotation presentation.coin schemas (presentation.extractor firstExtractor))
    (secondExtractor : (path : first.tree.ExecutionPath) →
      RoundExtractor second.tree (firstExtractor.terminalState path))
    (secondAnnotation : (path : first.tree.ExecutionPath) →
      BadAnnotation suffix.coin suffixSchemas (suffix.extractor (secondExtractor path))) :
    BadAnnotation (presentation.append suffix).coin
      (Presentation.appendSchemas suffix suffixSchemas presentation valid schemas)
      ((presentation.append suffix).extractor
        (firstExtractor.append (fun _ => second.tree) secondExtractor))
   := match first, presentation with
  | _, .refine _ _ => valid.elim
  | _, .done => secondAnnotation PUnit.unit
  | _, @Presentation.sender _ _ _ _encode next => fun move =>
      (next move).appendAnnotation suffix (valid move) (schemas move) suffixSchemas
        (firstExtractor move).2.2 (annotation move)
        (fun path => secondExtractor ⟨move, path⟩) (fun path => secondAnnotation ⟨move, path⟩)
  | _, @Presentation.reveal _ _ _ _ _encode next => fun word =>
      next.appendAnnotation suffix valid (schemas word) suffixSchemas
        (firstExtractor word).2.2 (annotation word)
        (fun path => secondExtractor ⟨word, path⟩) (fun path => secondAnnotation ⟨word, path⟩)
  | _, @Presentation.merkle _ _ _ _ _layout next => fun word =>
      next.appendAnnotation suffix valid schemas suffixSchemas (firstExtractor word).2.2 (annotation word)
        (fun path => secondExtractor ⟨word, path⟩) (fun path => secondAnnotation ⟨word, path⟩)
  | _, @Presentation.announce _ _ _ _encode _check next => fun move =>
      (next move).appendAnnotation suffix (valid move) (schemas move) suffixSchemas
        firstExtractor (annotation move) secondExtractor secondAnnotation
  | _, .grind _ next => fun nonce =>
      next.appendAnnotation suffix valid (schemas nonce) suffixSchemas
        firstExtractor (annotation nonce) secondExtractor secondAnnotation
  | _, @Presentation.challenge _ _ _ _ _ move shape _draw next =>
      ⟨annotation.1, annotation.2.1, fun r =>
        appendAnnotation_transport (shape r) next suffix schemas.2 suffixSchemas valid
          (firstExtractor (move r)).2.2 (annotation.2.2 r)
          (fun path => secondExtractor ⟨move r, path⟩) (fun path => secondAnnotation ⟨move r, path⟩)
          (fun extractor given after checked =>
            next.appendAnnotation suffix valid schemas.2 suffixSchemas extractor given after checked)⟩

/-- Sequential retained reductions preserve each stage's executable refinement at its parsed endpoint. -/
def thenAnnotation {first second : Protocol} {W A B : Type}
    (presentation : Presentation first) (suffix : Presentation second) (valid : presentation.Structural)
    (schemas : BadSchemas presentation.coin) (suffixSchemas : BadSchemas suffix.coin)
    (head : Compose.ReductionMaps first W A) (tail : A → Compose.ReductionMaps second W B)
    (seam : ∀ claim witness, (tail claim).input witness ↔ head.relation claim witness)
    (fixed : W)
    (annotation : BadAnnotation presentation.coin schemas (presentation.extractor (head.extractor fixed)))
    (after : ∀ claim, BadAnnotation suffix.coin suffixSchemas (suffix.extractor ((tail claim).extractor fixed))) :
    BadAnnotation (presentation.append suffix).coin
      (Presentation.appendSchemas suffix suffixSchemas presentation valid schemas)
      ((presentation.append suffix).extractor ((head.then tail seam).extractor fixed)) := by
  apply presentation.appendAnnotation suffix valid schemas suffixSchemas (head.extractor fixed) annotation
  intro path
  apply suffix.changeInputAnnotation _ _ _ ((head.terminal fixed).knowledge_iff path) suffixSchemas
  apply suffix.changeInputAnnotation ((tail (head.output path)).extractor fixed)
    (KnowledgeState.ofProblem (Compose.endpointProblem W A fixed head.relation) () (head.output path))
    (Equiv.refl W) _ suffixSchemas (after (head.output path))
  intro witness
  exact and_congr_right (fun _ => (seam (head.output path) witness).symm)

/-- Equality-bound physical labels preserve the same annotation after root rebasing. -/
def boundAnnotation {W : Type} {original : Protocol} (presentation : Presentation original)
    (labels : ListLift.Labels W original.tree) (fixed : W) (schemas : BadSchemas presentation.coin)
    (annotation : BadAnnotation presentation.coin schemas
      (presentation.extractor (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q) labels)))) :
    BadAnnotation presentation.coin schemas (presentation.extractor (ListLift.boundExtractor fixed labels)) :=
  presentation.changeInputAnnotation
    (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q) labels))
    (ListLift.bound fixed (ListLift.input labels)) (Equiv.refl W)
    (fun witness => by rw [ListLift.input_map]; exact Iff.rfl) schemas annotation

end LeanVmSecurity.Compiled
