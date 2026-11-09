/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RefinementAppend

/-! Candidate unions commute with structural normalization. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- Protocol transport preserves the candidate index and its entire extractor. -/
theorem listLift_transport {first second : Protocol} (equal : first = second)
    {I : Type} (candidates : Finset I) {states : I → KnowledgeState}
    (family : (i : I) → RoundExtractor first.tree (states i)) :
    (equal ▸ (show RoundExtractor first.tree (ListLift.state candidates states) from
      ListLift.extractor candidates family)) =
      ListLift.extractor candidates (fun i => equal ▸ family i) := by
  subst second
  rfl

/-- Equal suffix extractors determine equal dependent node records. -/
theorem extractorStep_congr {tree : Oracle.TypeTree} {state next : KnowledgeState}
    (backward : next.Witness → state.Witness) {first second : RoundExtractor tree next}
    (equal : first = second) :
    (⟨next, backward, first⟩ : (after : KnowledgeState) ×
      (after.Witness → state.Witness) × RoundExtractor tree after) = ⟨next, backward, second⟩ :=
  congrArg (fun suffix => (⟨next, backward, suffix⟩ : (after : KnowledgeState) ×
    (after.Witness → state.Witness) × RoundExtractor tree after)) equal

/-- Structural normalization retains the candidate chosen before the first challenge. -/
theorem Presentation.extractor_listLift {original : Protocol} (presentation : Presentation original)
    (valid : presentation.Structural) {I : Type} (candidates : Finset I)
    {states : I → KnowledgeState} (family : (i : I) → RoundExtractor original.tree (states i)) :
    presentation.extractor (ListLift.extractor candidates family) =
      ListLift.extractor candidates (fun i => presentation.extractor (family i)) := by
  induction presentation generalizing states with
  | refine wire projection ih => exact valid.elim
  | done => rfl
  | sender encode next ih =>
      funext move
      exact extractorStep_congr _ (ih move (valid move) (fun i => (family i move).2.2))
  | reveal encode next ih =>
      funext word
      exact extractorStep_congr _ (ih valid (fun i => (family i word).2.2))
  | merkle layout next ih =>
      funext word
      exact extractorStep_congr _ (ih valid (fun i => (family i word).2.2))
  | announce encode check next ih =>
      funext move
      exact extractorStep_congr _ (ih move (valid move) family)
  | grind bits next ih =>
      funext nonce
      exact extractorStep_congr _ (ih valid family)
  | @challenge Challenge Moves sampler rest tail move shape draw next ih =>
      funext r
      apply extractorStep_congr
      change next.extractor (shape r ▸ (show RoundExtractor (rest (move r)).tree _ from
        ListLift.extractor candidates (fun i => (family i (move r)).2.2))) = _
      rw [listLift_transport (shape r)]
      exact ih valid (fun i => shape r ▸
        (show RoundExtractor (rest (move r)).tree _ from (family i (move r)).2.2))

/-- The normalized candidate union uses the actual bounded decoder list at every rank. -/
def Presentation.listUnionAnnotation {original : Protocol} (presentation : Presentation original)
    (valid : presentation.Structural) {I : Type} [DecidableEq I] (candidates : List I)
    (bound : Erased ℝ) (length_le : (candidates.length : ℝ) ≤ bound.out)
    (schemas : BadSchemas presentation.coin) {states : I → KnowledgeState}
    (family : (i : I) → RoundExtractor original.tree (states i))
    (annotation : ∀ i, BadAnnotation presentation.coin schemas (presentation.extractor (family i))) :
    BadAnnotation presentation.coin (BadSchemas.listUnion bound presentation.coin schemas)
      (presentation.extractor (ListLift.extractor candidates.toFinset family)) := by
  rw [presentation.extractor_listLift valid]
  exact BadAnnotation.listUnion candidates bound length_le presentation.coin schemas
    (fun i => presentation.extractor (family i)) annotation

/-- A fixed public frame only removes local escapes from a retained extractor. -/
theorem frame_localEscapeSubset (gate : Prop) : {tree : Oracle.TypeTree} → {state : KnowledgeState} →
    (extractor : RoundExtractor tree state) → LocalEscapeSubset extractor (ListLift.frameExtractor gate extractor)
  | .done, _, _ => trivial
  | .public _ _, _, extractor =>
      ⟨(fun move escape => by
          obtain ⟨witness, absent, good⟩ := escape
          exact ⟨witness, fun known => absent ⟨good.1, known⟩, good.2⟩),
        fun move => frame_localEscapeSubset gate (extractor move).2.2⟩
  | .oracle _ _, _, extractor =>
      ⟨(fun word escape => by
          obtain ⟨witness, absent, good⟩ := escape
          exact ⟨witness, fun known => absent ⟨good.1, known⟩, good.2⟩),
        fun word => frame_localEscapeSubset gate (extractor word).2.2⟩

/-- Replacing the root backward map preserves local events when it preserves true knowledge. -/
theorem rebase_localEscapeSubset {tree : Oracle.TypeTree} {state target : KnowledgeState}
    (nonempty : tree ≠ .done) (extractor : RoundExtractor tree state)
    (backward : state.Witness → target.Witness)
    (preserves : ∀ witness, state.holds witness → target.holds (backward witness)) :
    LocalEscapeSubset extractor (ListLift.rebaseExtractor nonempty extractor backward) := by
  cases tree with
  | done => exact (nonempty rfl).elim
  | «public» Moves next =>
      refine ⟨?_, fun move => localEscapeSubset_refl (extractor move).2.2⟩
      rintro move ⟨witness, absent, good⟩
      exact ⟨witness, fun known => absent (preserves _ known), good⟩
  | oracle Messages next =>
      refine ⟨?_, fun word => localEscapeSubset_refl (extractor word).2.2⟩
      rintro word ⟨witness, absent, good⟩
      exact ⟨witness, fun known => absent (preserves _ known), good⟩

/-- Public framing preserves the normalized executable bad-event annotation. -/
def Presentation.frameAnnotation {original : Protocol} (presentation : Presentation original)
    (gate : Prop) {state : KnowledgeState} (extractor : RoundExtractor original.tree state)
    (schemas : BadSchemas presentation.coin)
    (annotation : BadAnnotation presentation.coin schemas (presentation.extractor extractor)) :
    BadAnnotation presentation.coin schemas (presentation.extractor (ListLift.frameExtractor gate extractor)) :=
  transportAnnotation presentation.coin schemas _ _
    (presentation.localEscapeSubset _ _ (frame_localEscapeSubset gate extractor)) annotation

/-- Root rebasing preserves the normalized executable annotation under its knowledge implication. -/
def Presentation.rebaseAnnotation {original : Protocol} (presentation : Presentation original)
    {state target : KnowledgeState} (nonempty : original.tree ≠ .done)
    (extractor : RoundExtractor original.tree state) (backward : state.Witness → target.Witness)
    (preserves : ∀ witness, state.holds witness → target.holds (backward witness))
    (schemas : BadSchemas presentation.coin)
    (annotation : BadAnnotation presentation.coin schemas (presentation.extractor extractor)) :
    BadAnnotation presentation.coin schemas
      (presentation.extractor (ListLift.rebaseExtractor nonempty extractor backward)) :=
  transportAnnotation presentation.coin schemas _ _
    (presentation.localEscapeSubset _ _ (rebase_localEscapeSubset nonempty extractor backward preserves)) annotation

end LeanVmSecurity.Compiled
