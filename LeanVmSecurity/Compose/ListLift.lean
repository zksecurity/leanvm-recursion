/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArkLib.Interaction.Oracle.Security.KnowledgeComposition

/-! Finite unions of knowledge certificates. The candidate set is fixed before any challenge. A tagged backward map keeps the candidate's index, including when the candidate carriers differ. The common sampler is an explicit premise; its error is multiplied by the real list bound without integer rounding. -/

@[expose] public section

namespace Interaction.Oracle.Security.ListLift

open Interaction.Oracle PFunctor.FreeM OracleComp

universe w

noncomputable section

/-- A finite union with a total carrier, even when the candidate set is empty. Only the predicate restricts the index to the prefix-fixed finite set. -/
def state {I : Type w} (candidates : Finset I) (states : I → KnowledgeState.{w}) :
    KnowledgeState.{w} where
  Witness := (i : I) × (states i).Witness
  holds witness := witness.1 ∈ candidates ∧ (states witness.1).holds witness.2

/-- Lift each backward map through its own candidate, never selecting an index after a challenge. -/
def extractor {I : Type w} (candidates : Finset I) :
    {tree : Oracle.TypeTree} → {states : I → KnowledgeState.{w}} →
    ((i : I) → RoundExtractor tree (states i)) → RoundExtractor tree (state candidates states)
  | .done, _, _ => PUnit.unit
  | .public _ _, _, family => fun move =>
      ⟨state candidates (fun i => (family i move).1),
        (fun witness => ⟨witness.1, (family witness.1 move).2.1 witness.2⟩),
        extractor candidates (fun i => (family i move).2.2)⟩
  | .oracle _ _, _, family => fun message =>
      ⟨state candidates (fun i => (family i message).1),
        (fun witness => ⟨witness.1, (family witness.1 message).2.1 witness.2⟩),
        extractor candidates (fun i => (family i message).2.2)⟩

/-- Keep every sampler and multiply every verifier-node error by the same nonnegative real factor. -/
def scale : {tree : Oracle.TypeTree} → (roles : tree.RoleDecoration) →
    ℝ → RoundExtractor.ChallengeSchedule tree roles →
    RoundExtractor.ChallengeSchedule tree roles
  | .done, _, _, _ => PUnit.unit
  | .public _ _, ⟨.sender, roles⟩, L, schedule =>
      ⟨PUnit.unit, fun move => scale (roles move) L (schedule.2 move)⟩
  | .public _ _, ⟨.receiver, roles⟩, L, schedule =>
      ⟨⟨schedule.1.1, ENNReal.ofReal L * schedule.1.2⟩,
        fun move => scale (roles move) L (schedule.2 move)⟩
  | .oracle _ _, roles, L, schedule =>
      fun message => scale (roles.2 PUnit.unit) L (schedule message)

/-- At a fixed prefix a bad union witness belongs to one of the original candidate bad events. -/
theorem badChallenge_subset {I : Type w} (candidates : Finset I)
    {Moves : Type} {next : Moves → Oracle.TypeTree} {states : I → KnowledgeState.{w}}
    (family : (i : I) → RoundExtractor (.public Moves next) (states i)) (move : Moves) :
    RoundExtractor.badChallenge (extractor candidates family) move →
      ∃ i ∈ candidates, RoundExtractor.badChallenge (family i) move := by sorry

/-- Generic finite-list composition over arbitrary knowledge certificates with the same authored schedule. Bounds and samplers must agree at every prefix, including unreachable prefixes. -/
def certificate {I : Type w} (candidates : Finset I) (L : ℝ)
    (card_le : (candidates.card : ℝ) ≤ L) (nonneg : 0 ≤ L)
    {tree : Oracle.TypeTree} {roles : tree.RoleDecoration} {states : I → KnowledgeState.{w}}
    (family : (i : I) → KnowledgeCertificate tree roles (states i))
    (common : RoundExtractor.ChallengeSchedule tree roles)
    (same : ∀ i, (family i).challenges = common) :
    KnowledgeCertificate tree roles (state candidates states) where
  extractor := extractor candidates (fun i => (family i).extractor)
  challenges := scale roles L common
  prover_preserving := by sorry
  local_bound := by sorry

/-- Change a nonterminal root by a total backward map. Child states and their extractors are retained exactly. -/
def rebaseExtractor {state target : KnowledgeState.{w}} :
    {tree : Oracle.TypeTree} → (tree ≠ .done) → RoundExtractor tree state →
    (state.Witness → target.Witness) → RoundExtractor tree target
  | .done, nonempty, _, _ => False.elim (nonempty rfl)
  | .public _ _, _, original, backward => fun move =>
      ⟨(original move).1, backward ∘ (original move).2.1, (original move).2.2⟩
  | .oracle _ _, _, original, backward => fun message =>
      ⟨(original message).1, backward ∘ (original message).2.1, (original message).2.2⟩

/-- Root rebasing needs only preservation of true knowledge, so it also handles an untagged PCS witness lifting to a candidate-tagged outer endpoint. -/
def rebase {tree : Oracle.TypeTree} {roles : tree.RoleDecoration}
    {state : KnowledgeState.{w}} (original : KnowledgeCertificate tree roles state)
    (nonempty : tree ≠ .done) (target : KnowledgeState.{w})
    (backward : state.Witness → target.Witness)
    (preserves : ∀ witness, state.holds witness → target.holds (backward witness)) :
    KnowledgeCertificate tree roles target where
  extractor := rebaseExtractor nonempty original.extractor backward
  challenges := original.challenges
  prover_preserving := by sorry
  local_bound := by sorry

/-- Rebasing a nonterminal root keeps the concrete terminal carrier. -/
def rebaseTerminalEquiv {state target : KnowledgeState.{w}} :
    {tree : Oracle.TypeTree} → (nonempty : tree ≠ .done) →
    (original : RoundExtractor tree state) → (backward : state.Witness → target.Witness) →
    (path : tree.ExecutionPath) →
      ((rebaseExtractor nonempty original backward).terminalState path).Witness ≃
        (original.terminalState path).Witness
  | .done, nonempty, _, _, _ => False.elim (nonempty rfl)
  | .public _ _, _, _, _, _ => Equiv.refl _
  | .oracle _ _, _, _, _, _ => Equiv.refl _

/-- Identify the tagged terminal carrier with the family of actual component terminal carriers. -/
def terminalEquiv {I : Type w} (candidates : Finset I) :
    {tree : Oracle.TypeTree} → {states : I → KnowledgeState.{w}} →
    (family : (i : I) → RoundExtractor tree (states i)) → (path : tree.ExecutionPath) →
    ((extractor candidates family).terminalState path).Witness ≃
      ((i : I) × ((family i).terminalState path).Witness)
  | .done, _, _, _ => Equiv.refl _
  | .public _ _, _, family, path => terminalEquiv candidates
      (fun i => (family i path.1).2.2) path.2
  | .oracle _ _, _, family, path => terminalEquiv candidates
      (fun i => (family i path.1).2.2) path.2

/-- Conjoin a public prefix-fixed gate to a knowledge state without changing its carrier. -/
def frameState (gate : Prop) (original : KnowledgeState.{w}) : KnowledgeState.{w} :=
  ⟨original.Witness, fun witness => gate ∧ original.holds witness⟩

/-- Frame a public rejection flag through every backward map. -/
def frameExtractor (gate : Prop) : {tree : Oracle.TypeTree} → {state : KnowledgeState.{w}} →
    RoundExtractor tree state → RoundExtractor tree (frameState gate state)
  | .done, _, _ => PUnit.unit
  | .public _ _, _, original => fun move =>
      ⟨frameState gate (original move).1, (original move).2.1,
        frameExtractor gate (original move).2.2⟩
  | .oracle _ _, _, original => fun message =>
      ⟨frameState gate (original message).1, (original message).2.1,
        frameExtractor gate (original message).2.2⟩

/-- A prefix-fixed public gate introduces no additional challenge error. -/
def frame {tree : Oracle.TypeTree} {roles : tree.RoleDecoration} {state : KnowledgeState.{w}}
    (original : KnowledgeCertificate tree roles state) (gate : Prop) :
    KnowledgeCertificate tree roles (frameState gate state) where
  extractor := frameExtractor gate original.extractor
  challenges := original.challenges
  prover_preserving := by sorry
  local_bound := by sorry

/-- Predicates on a common retained carrier at all authored public and oracle prefixes. -/
def Labels (W : Type) : Oracle.TypeTree → Type
  | .done => W → Prop
  | .public M next => (W → Prop) × ((move : M) → Labels W (next move))
  | .oracle M next => (W → Prop) × (M → Labels W (next PUnit.unit))

/-- The predicate at the root of an authored retained-carrier tree. -/
def input {W : Type} : {tree : Oracle.TypeTree} → Labels W tree → W → Prop
  | .done, labels => labels
  | .public _ _, labels => labels.1
  | .oracle _ _, labels => labels.1

/-- Apply one predicate transformation at every prefix. -/
def map {W : Type} (f : (W → Prop) → W → Prop) :
    {tree : Oracle.TypeTree} → Labels W tree → Labels W tree
  | .done, labels => f labels
  | .public _ _, labels => ⟨f labels.1, fun move => map f (labels.2 move)⟩
  | .oracle _ _, labels => ⟨f labels.1, fun message => map f (labels.2 message)⟩

/-- Identity backward maps on a common carrier with independently specified prefix predicates. -/
def retained {W : Type} : {tree : Oracle.TypeTree} → (labels : Labels W tree) →
    RoundExtractor tree ⟨W, input labels⟩
  | .done, _ => PUnit.unit
  | .public _ _, labels => fun move =>
      ⟨⟨W, input (labels.2 move)⟩, id, retained (labels.2 move)⟩
  | .oracle _ _, labels => fun message =>
      ⟨⟨W, input (labels.2 message)⟩, id, retained (labels.2 message)⟩

/-- An equality-bound retained state. -/
def bound {W : Type} (fixed : W) (predicate : W → Prop) : KnowledgeState :=
  ⟨W, fun witness => witness = fixed ∧ predicate witness⟩

/-- The identity extractor for an equality-bound candidate. -/
def boundExtractor {W : Type} (fixed : W) {tree : Oracle.TypeTree} (labels : Labels W tree) :
    RoundExtractor tree (bound fixed (input labels)) :=
  (retained (map (fun predicate witness => witness = fixed ∧ predicate witness) labels)).changeInputState
    (bound fixed (input labels)) (Equiv.refl W)

/-- A fresh evaluation separates every pair in a prefix-fixed list only outside the pair-collision event. An answer chosen after the point does not single out a reference candidate. -/
def PairCollision {W Point Value : Type} (candidates : Finset W)
    (evaluate : W → Point → Value) (point : Point) : Prop :=
  ∃ f ∈ candidates, ∃ g ∈ candidates, f ≠ g ∧ evaluate f point = evaluate g point

/-- Outside pair collision, any claimed value is consistent with at most one candidate. -/
theorem atMostOne_of_no_pairCollision {W Point Value : Type} (candidates : Finset W)
    (evaluate : W → Point → Value) (point : Point) (value : Value)
    (separated : ¬ PairCollision candidates evaluate point) :
    ∀ f ∈ candidates, ∀ g ∈ candidates,
      evaluate f point = value → evaluate g point = value → f = g := by sorry

end
end Interaction.Oracle.Security.ListLift
