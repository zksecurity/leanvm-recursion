/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ArkLib.ProofSystem.Sumcheck.Interaction.Knowledge

/-! Identity backward maps on concrete public/oracle transcript trees. Predicates are separately authored at each prefix and always bind the retained witness to the fixed committed object. -/

@[expose] public section

namespace LeanVmSecurity.Protocol.Retained

open Interaction Interaction.Oracle Interaction.Oracle.Security

/-- Predicates at every concrete prefix; oracle payloads index predicates without changing the public tree. -/
def Labels (W : Type) : Oracle.TypeTree.{0} → Type
  | .done => W → Prop
  | .public M next => (W → Prop) × ((m : M) → Labels W (next m))
  | .oracle M next => (W → Prop) × (M → Labels W (next PUnit.unit))

/-- Predicate before the next move. -/
def input {W : Type} : {tree : Oracle.TypeTree} → Labels W tree → W → Prop
  | .done, p => p
  | .public _ _, p => p.1
  | .oracle _ _, p => p.1

/-- Bind the witness to the committed object at every prefix. -/
def state {W : Type} (q₀ : W) (p : W → Prop) : KnowledgeState :=
  ⟨W, fun w ↦ w = q₀ ∧ p w⟩

/-- Total identity maps; neither extraction nor witness selection inspects a knowledge proof. -/
def extractor {W : Type} (q₀ : W) : {tree : Oracle.TypeTree} →
    (p : Labels W tree) → RoundExtractor tree (state q₀ (input p))
  | .done, _ => PUnit.unit
  | .public _ _, p => fun m ↦ ⟨state q₀ (input (p.2 m)), id, extractor q₀ (p.2 m)⟩
  | .oracle _ _, p => fun m ↦ ⟨state q₀ (input (p.2 m)), id, extractor q₀ (p.2 m)⟩

/-- Concrete terminal carrier identification, with no existential choice of a witness. -/
def terminalEquiv {W : Type} (q₀ : W) : {tree : Oracle.TypeTree} →
    (p : Labels W tree) → (path : tree.ExecutionPath) →
    ((extractor q₀ p).terminalState path).Witness ≃ W
  | .done, _, _ => Equiv.refl W
  | .public _ _, p, path => terminalEquiv q₀ (p.2 path.1) path.2
  | .oracle _ _, p, path => terminalEquiv q₀ (p.2 path.1) path.2

/-- Complete-path extraction keeps the exact supplied stack. -/
theorem extract_eq {W : Type} (q₀ : W) {tree : Oracle.TypeTree} (p : Labels W tree)
    (path : tree.ExecutionPath) (w : ((extractor q₀ p).terminalState path).Witness) :
    (extractor q₀ p).extractWitness path w = terminalEquiv q₀ p path w := by sorry

/-- A deterministic prover with private coins fixed, retaining adaptive choices after each public challenge. -/
def Strategy : (tree : Oracle.TypeTree.{0}) → tree.RoleDecoration → Type
  | .done, _ => PUnit
  | .public M next, roles => match roles.1 with
    | .sender => (m : M) × Strategy (next m) (roles.2 m)
    | .receiver => (m : M) → Strategy (next m) (roles.2 m)
  | .oracle M next, roles => (_message : M) × Strategy (next PUnit.unit) (roles.2 PUnit.unit)

/-- Execute the public-coin schedule against a prover with fixed private coins. -/
def play : {tree : Oracle.TypeTree.{0}} → (roles : tree.RoleDecoration) →
    RoundExtractor.ChallengeSchedule tree roles → Strategy tree roles → ProbComp tree.ExecutionPath
  | .done, _, _, _ => pure PUnit.unit
  | .public _ _, ⟨.sender, roles⟩, schedule, strategy => do
      let rest ← play (roles strategy.1) (schedule.2 strategy.1) strategy.2
      return ⟨strategy.1, rest⟩
  | .public _ _, ⟨.receiver, roles⟩, schedule, strategy => do
      let r ← schedule.1.1
      let rest ← play (roles r) (schedule.2 r) (strategy r)
      return ⟨r, rest⟩
  | .oracle _ _, roles, schedule, strategy => do
      let rest ← play (roles.2 PUnit.unit) (schedule strategy.1) strategy.2
      return ⟨strategy.1, rest⟩

/-- An accepting endpoint witness whose named complete-path extraction fails at the input. -/
def Failure {tree : Oracle.TypeTree.{0}} {state : KnowledgeState}
    (extractor : RoundExtractor tree state) (path : tree.ExecutionPath) : Prop :=
  ∃ w : (extractor.terminalState path).Witness,
    (extractor.terminalState path).holds w ∧ ¬ state.holds (extractor.extractWitness path w)

end LeanVmSecurity.Protocol.Retained
