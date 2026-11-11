/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RefinementOrder

/-! Annotation order under sequential composition with a shared outer execution. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs

/-- A shared head execution precedes independently ordered suffix oracle messages. -/
def Presentation.appendOrders {second : Protocol} (suffix : Presentation second)
    (orders : MessageOrders suffix.coin) : {first : Protocol} → (presentation : Presentation first) →
    presentation.Structural → MessageOrders (presentation.append suffix).coin
  | _, .refine _ _, valid => valid.elim
  | _, .done, _ => orders
  | _, @Presentation.sender _ _ _ _ next, valid => fun move => Presentation.appendOrders suffix orders (next move) (valid move)
  | _, @Presentation.reveal _ _ _ _ _ next, valid => fun _ => Presentation.appendOrders suffix orders next valid
  | _, @Presentation.merkle _ _ _ _ _ next, valid => (Eq, Presentation.appendOrders suffix orders next valid)
  | _, @Presentation.announce _ _ _ _ _ next, valid => fun move => Presentation.appendOrders suffix orders (next move) (valid move)
  | _, .grind _ next, valid => fun _ => Presentation.appendOrders suffix orders next valid
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, valid => Presentation.appendOrders suffix orders next valid

/-- A structural append preserves ordered heads and pointwise ordered suffix annotations. -/
def AppendOrdered {first second : Protocol} (presentation : Presentation first) (suffix : Presentation second)
    (valid : presentation.Structural) (schemas : BadSchemas presentation.coin)
    (suffixSchemas : BadSchemas suffix.coin) (orders : MessageOrders suffix.coin) : Prop :=
  ∀ {leftState rightState : KnowledgeState.{0}}
    (left : RoundExtractor first.tree leftState) (right : RoundExtractor first.tree rightState)
    (small : BadAnnotation presentation.coin schemas (presentation.extractor left))
    (large : BadAnnotation presentation.coin schemas (presentation.extractor right))
    (leftAfter : (path : first.tree.ExecutionPath) → RoundExtractor second.tree (left.terminalState path))
    (rightAfter : (path : first.tree.ExecutionPath) → RoundExtractor second.tree (right.terminalState path))
    (smallAfter : ∀ path, BadAnnotation suffix.coin suffixSchemas (suffix.extractor (leftAfter path)))
    (largeAfter : ∀ path, BadAnnotation suffix.coin suffixSchemas (suffix.extractor (rightAfter path))),
    BadAnnotation.Ordered presentation.coin schemas (MessageOrders.equality presentation.coin) _ _ small large →
    (∀ path, BadAnnotation.Ordered suffix.coin suffixSchemas orders _ _ (smallAfter path) (largeAfter path)) →
    BadAnnotation.Ordered (presentation.append suffix).coin
      (Presentation.appendSchemas suffix suffixSchemas presentation valid schemas)
      (Presentation.appendOrders suffix orders presentation valid) _ _
      (presentation.appendAnnotation suffix valid schemas suffixSchemas left small leftAfter smallAfter)
      (presentation.appendAnnotation suffix valid schemas suffixSchemas right large rightAfter largeAfter)

/-- Changing an authored suffix protocol by equality preserves the shared-path append invariant. -/
theorem append_ordered_transport {first next second : Protocol} (equal : first = next)
    (presentation : Presentation next) (suffix : Presentation second)
    (schemas : BadSchemas presentation.coin) (suffixSchemas : BadSchemas suffix.coin)
    (valid : presentation.Structural) (orders : MessageOrders suffix.coin)
    (preserves : AppendOrdered presentation suffix valid schemas suffixSchemas orders)
    {leftState rightState : KnowledgeState.{0}}
    (left : RoundExtractor first.tree leftState) (right : RoundExtractor first.tree rightState)
    (small : BadAnnotation presentation.coin schemas (presentation.extractor (equal ▸ left)))
    (large : BadAnnotation presentation.coin schemas (presentation.extractor (equal ▸ right)))
    (leftAfter : (path : first.tree.ExecutionPath) → RoundExtractor second.tree (left.terminalState path))
    (rightAfter : (path : first.tree.ExecutionPath) → RoundExtractor second.tree (right.terminalState path))
    (smallAfter : ∀ path, BadAnnotation suffix.coin suffixSchemas (suffix.extractor (leftAfter path)))
    (largeAfter : ∀ path, BadAnnotation suffix.coin suffixSchemas (suffix.extractor (rightAfter path)))
    (head : BadAnnotation.Ordered presentation.coin schemas (MessageOrders.equality presentation.coin) _ _ small large)
    (tail : ∀ path, BadAnnotation.Ordered suffix.coin suffixSchemas orders _ _ (smallAfter path) (largeAfter path)) :
    BadAnnotation.Ordered (presentation.append suffix).coin
      (Presentation.appendSchemas suffix suffixSchemas presentation valid schemas)
      (Presentation.appendOrders suffix orders presentation valid) _ _
      (appendAnnotation_transport equal presentation suffix schemas suffixSchemas valid left small leftAfter smallAfter
        (fun extractor annotation after checked =>
          presentation.appendAnnotation suffix valid schemas suffixSchemas extractor annotation after checked))
      (appendAnnotation_transport equal presentation suffix schemas suffixSchemas valid right large rightAfter largeAfter
        (fun extractor annotation after checked =>
          presentation.appendAnnotation suffix valid schemas suffixSchemas extractor annotation after checked)) := by
  subst next
  exact preserves left right small large leftAfter rightAfter smallAfter largeAfter head tail

/-- The executable structural append preserves mask order at every outer and suffix challenge. -/
theorem append_ordered {first second : Protocol} (presentation : Presentation first) (suffix : Presentation second)
    (valid : presentation.Structural) (schemas : BadSchemas presentation.coin)
    (suffixSchemas : BadSchemas suffix.coin) (orders : MessageOrders suffix.coin) :
    AppendOrdered presentation suffix valid schemas suffixSchemas orders := by
  induction presentation with
  | refine => exact valid.elim
  | done =>
      intro leftState rightState left right small large leftAfter rightAfter smallAfter largeAfter head tail
      exact tail PUnit.unit
  | sender encode next ih =>
      intro leftState rightState left right small large leftAfter rightAfter smallAfter largeAfter head tail move
      exact ih move (valid move) (schemas move) _ _ _ _ _ _ _ _ (head move) (fun path => tail ⟨move, path⟩)
  | reveal encode next ih =>
      intro leftState rightState left right small large leftAfter rightAfter smallAfter largeAfter head tail word
      exact ih valid (schemas word) _ _ _ _ _ _ _ _ (head word) (fun path => tail ⟨word, path⟩)
  | merkle layout next ih =>
      intro leftState rightState left right small large leftAfter rightAfter smallAfter largeAfter head tail a b same
      cases same
      exact ih valid schemas _ _ _ _ _ _ _ _ (head a a rfl) (fun path => tail ⟨a, path⟩)
  | announce encode check next ih =>
      intro leftState rightState left right small large leftAfter rightAfter smallAfter largeAfter head tail move
      exact ih move (valid move) (schemas move) _ _ _ _ _ _ _ _ (head move) tail
  | grind bits next ih =>
      intro leftState rightState left right small large leftAfter rightAfter smallAfter largeAfter head tail nonce
      exact ih valid (schemas nonce) _ _ _ _ _ _ _ _ (head nonce) tail
  | challenge move shape draw next ih =>
      intro leftState rightState left right small large leftAfter rightAfter smallAfter largeAfter head tail
      refine ⟨head.1, fun r => ?_⟩
      exact append_ordered_transport (shape r) next suffix schemas.2 suffixSchemas valid orders
        (ih valid schemas.2) _ _ _ _ _ _ _ _ (head.2 r) (fun path => tail ⟨move r, path⟩)

end LeanVmSecurity.Compiled
