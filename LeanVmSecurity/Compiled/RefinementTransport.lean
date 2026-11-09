/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.TableRefinement
public import LeanVmSecurity.Compose.WitnessListLift

/-! Structural transport of executable annotations along local escape containment. -/

@[expose] public section
namespace LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- Every local escape of the second extractor is an escape of the first at the same public move. -/
def LocalEscapeSubset : {tree : Oracle.TypeTree} → {firstState secondState : KnowledgeState} →
    RoundExtractor tree firstState → RoundExtractor tree secondState → Prop
  | .done, _, _, _, _ => True
  | .public _ _, _, _, first, second =>
      (∀ move, second.badChallenge move → first.badChallenge move) ∧
        ∀ move, LocalEscapeSubset (first move).2.2 (second move).2.2
  | .oracle _ _, firstState, secondState, first, second =>
      (∀ word, (∃ witness, ¬ secondState.holds ((second word).2.1 witness) ∧
        (second word).1.holds witness) →
        ∃ witness, ¬ firstState.holds ((first word).2.1 witness) ∧ (first word).1.holds witness) ∧
      ∀ word, LocalEscapeSubset (first word).2.2 (second word).2.2

/-- Local escape containment transports the entire computable annotation without changing inputs. -/
def transportAnnotation : {protocol : Protocol} → (coin : PublicCoin protocol) →
    (schemas : BadSchemas coin) → {firstState secondState : KnowledgeState} →
    (first : RoundExtractor protocol.tree firstState) →
    (second : RoundExtractor protocol.tree secondState) → LocalEscapeSubset first second →
    BadAnnotation coin schemas first → BadAnnotation coin schemas second
  | _, .done, _, _, _, _, _, _, _ => PUnit.unit
  | _, @PublicCoin.sender _ _ _ next, schemas, _, _, first, second, subset, annotation =>
      fun move => transportAnnotation (next move) (schemas move) (first move).2.2
        (second move).2.2 (subset.2 move) (annotation move)
  | _, @PublicCoin.oracle _ _ _ _ next, schemas, _, _, first, second, subset, annotation =>
      fun word => transportAnnotation next schemas (first word).2.2 (second word).2.2
        (subset.2 word) (annotation word)
  | _, @PublicCoin.challenge _ _ _ next, schemas, _, _, first, second, subset, annotation =>
      ⟨annotation.1, (fun r query escape => annotation.2.1 r query (subset.1 r escape)),
        fun r => transportAnnotation next schemas.2 (first r).2.2 (second r).2.2
          (subset.2 r) (annotation.2.2 r)⟩

/-- Causal projection preserves pointwise local escape containment. -/
theorem Projection.localEscapeSubset : {source target : Protocol} →
    (projection : Projection source target) → {firstState secondState : KnowledgeState} →
    (first : RoundExtractor target.tree firstState) →
    (second : RoundExtractor target.tree secondState) → LocalEscapeSubset first second →
    LocalEscapeSubset (projection.extractor first) (projection.extractor second)
  | _, _, .refl _, _, _, _, _, subset => subset
  | _, _, .read next, _, _, first, second, subset =>
      ⟨(fun _ escape => False.elim (escape.choose_spec.1 escape.choose_spec.2)),
        fun move => localEscapeSubset (next move) first second subset⟩
  | _, _, .sender map next, _, _, first, second, subset =>
      ⟨(fun move => subset.1 (map move)), fun move =>
        localEscapeSubset (next move) (first (map move)).2.2 (second (map move)).2.2
          (subset.2 (map move))⟩
  | _, _, .challenge next, _, _, first, second, subset =>
      ⟨subset.1, fun move => localEscapeSubset (next move) (first move).2.2
        (second move).2.2 (subset.2 move)⟩
  | _, _, .oracle next, _, _, first, second, subset =>
      ⟨subset.1, fun word => localEscapeSubset next (first word).2.2 (second word).2.2 (subset.2 word)⟩

/-- Concrete normalization preserves containment at every sampled challenge. -/
theorem Presentation.localEscapeSubset {original : Protocol} (presentation : Presentation original)
    {firstState secondState : KnowledgeState}
    (first : RoundExtractor original.tree firstState)
    (second : RoundExtractor original.tree secondState) (subset : LocalEscapeSubset first second) :
    LocalEscapeSubset (presentation.extractor first) (presentation.extractor second) := by
  induction presentation generalizing firstState secondState with
  | refine wire projection ih =>
      exact ih _ _ (projection.localEscapeSubset first second subset)
  | done => trivial
  | sender encode next ih => exact ⟨subset.1, fun move => ih move _ _ (subset.2 move)⟩
  | reveal encode next ih => exact ⟨subset.1, fun word => ih _ _ (subset.2 word)⟩
  | merkle layout next ih => exact ⟨subset.1, fun word => ih _ _ (subset.2 word)⟩
  | announce encode valid next ih =>
      exact ⟨(fun _ escape => False.elim (escape.choose_spec.1 escape.choose_spec.2)),
        fun move => ih move first second subset⟩
  | grind bits next ih =>
      exact ⟨(fun _ escape => False.elim (escape.choose_spec.1 escape.choose_spec.2)),
        fun _ => ih first second subset⟩
  | challenge move shape draw next ih =>
      refine ⟨fun r => subset.1 (move r), fun r => ?_⟩
      have sub := subset.2 (move r)
      cases shape r
      exact ih _ _ sub

/-- Fixed physical views and unchanged frames preserve every local component escape. -/
theorem pull_localEscapeSubset {V W : Type} (view : W → V) (frame : W → Prop) (fixed : W) :
    {tree : Oracle.TypeTree} → (labels : LeanVmSecurity.Protocol.Retained.Labels V tree) →
    LocalEscapeSubset (LeanVmSecurity.Protocol.Retained.extractor (view fixed) labels)
      (ListLift.retained (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
        (Compose.pullLabels view frame labels)))
  | .done, _ => trivial
  | .public _ _, labels =>
      ⟨Compose.pull_bad_subset view frame fixed labels, fun move =>
        pull_localEscapeSubset view frame fixed (labels.2 move)⟩
  | .oracle _ _, labels =>
      ⟨(fun word escape => by
          obtain ⟨witness, wrong, good⟩ := escape
          change W at witness
          change ListLift.input (ListLift.map (fun predicate q => q = fixed ∧ predicate q)
            (Compose.pullLabels view frame (labels.2 word))) witness at good
          rw [ListLift.input_map, Compose.input_pullLabels] at good
          change ¬ (witness = fixed ∧ ListLift.input (Compose.pullLabels view frame labels) witness) at wrong
          rw [Compose.input_pullLabels] at wrong
          refine ⟨view witness, ?_, congrArg view good.1, good.2.1⟩
          intro old
          exact wrong ⟨good.1, old.2, good.2.2⟩),
        fun word => pull_localEscapeSubset view frame fixed (labels.2 word)⟩

end LeanVmSecurity.Compiled
