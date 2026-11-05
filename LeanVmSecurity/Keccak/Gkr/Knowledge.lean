/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.Claims

/-!
# Keccak GKR knowledge for a PCS-supplied table

Every state binds its retained witness to the table supplied before GKR starts. The PCS supplies that table before the public reduction begins. Intermediate states retain the honest residual claim and a
compatible accepting completion; this records the verifier equations needed to transport
knowledge backwards. Identity maps retain the table through all messages and challenges.
The named certificate separates these maps and the fresh challenge schedule from its two
security proof obligations.
-/

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open Polynomial Interaction.Oracle Interaction.Oracle.Security
open scoped BigOperators ENNReal
@[expose] public section

namespace LeanVmSecurity.Keccak.Gkr


/-- A retained witness is the table supplied by the enclosing PCS extraction. -/
@[reducible]
def boundState {p : Nat} (q₀ : Witness p) (claim : Witness p → Prop) : KnowledgeState where
  Witness := Witness p
  holds w := w = q₀ ∧ claim w

/-- Fixing the table fixes every summand derived from an admissible witness. -/
theorem boundState_bindsSummand {p : Nat} {α : Type*} (q₀ : Witness p)
    (claim : Witness p → Prop) (summand : Witness p → α) (w : Witness p)
    (known : (boundState (p := p) q₀ claim).holds w) : summand w = summand q₀ := by
  rw [known.1]

/-- The initial relation is about the fixed committed table, including the middle chain. -/
def inputState {E : Type} [CommRing E] [CharP E 2] {p : Nat} (q₀ : Witness p)
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) : KnowledgeState :=
  boundState (p := p) q₀ (InputRelation x output)

/-- Identity maps retain the PCS table at every strict prefix of the public reduction. -/
noncomputable def wireExtractor {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) :
    (s : List WireStep) → (history : List (List E)) → (current : Witness p → Prop) →
    RoundExtractor (wireTree E s) (boundState (p := p) q₀ current)
  | [], _, _ => PUnit.unit
  | .message _ :: rest, history, _ => fun message =>
      let next := nextPrefixClaim x output rest (history ++ [List.ofFn message])
      ⟨boundState (p := p) q₀ next, id, wireExtractor (p := p) q₀ x output rest (history ++ [List.ofFn message]) next⟩
  | .challenge _ :: rest, history, _ => fun r =>
      let next := nextPrefixClaim x output rest (history ++ [[r]])
      ⟨boundState (p := p) q₀ next, id, wireExtractor (p := p) q₀ x output rest (history ++ [[r]]) next⟩

/-- The public reduction starts with the fixed-table input relation supplied by the PCS layer. -/
noncomputable def roundExtractor {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) :
    RoundExtractor (protocol E p) (inputState (p := p) q₀ x output) :=
  wireExtractor (p := p) q₀ x output (steps p) [] (InputRelation x output)

/-- Identity backward maps identify the terminal carrier with the retained table carrier. -/
noncomputable def wireWitnessEquiv {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) :
    (s : List WireStep) → (history : List (List E)) → (current : Witness p → Prop) →
    (path : (wireTree E s).ExecutionPath) →
    ((wireExtractor (p := p) q₀ x output s history current).terminalState path).Witness ≃ Witness p
  | [], _, _, _ => Equiv.refl _
  | .message _ :: rest, history, _, path => wireWitnessEquiv (p := p) q₀ x output rest
      (history ++ [List.ofFn path.1]) (nextPrefixClaim x output rest (history ++ [List.ofFn path.1])) path.2
  | .challenge _ :: rest, history, _, path => wireWitnessEquiv (p := p) q₀ x output rest
      (history ++ [[(show E from path.1)]])
      (nextPrefixClaim x output rest (history ++ [[(show E from path.1)]])) path.2

/-- Extracting along any wire path retains the supplied table unchanged. -/
theorem wire_extract_eq {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (output : Fin (2^(p+4)) → Fin 25 → E)
    (s : List WireStep) (history : List (List E)) (current : Witness p → Prop)
    (path : (wireTree E s).ExecutionPath)
    (w : ((wireExtractor (p := p) q₀ x output s history current).terminalState path).Witness) :
    (wireExtractor (p := p) q₀ x output s history current).extractWitness path w =
      wireWitnessEquiv (p := p) q₀ x output s history current path w := by
  induction s generalizing history current with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | message => rcases path with ⟨_,tail⟩; exact ih _ _ tail w
    | challenge => rcases path with ⟨_,tail⟩; exact ih _ _ tail w

/-- Append actual path messages in the same recursive order as the identity extractor. -/
def finishHistory {E : Type} : (s : List WireStep) → List (List E) →
    (wireTree E s).ExecutionPath → List (List E)
  | [], history, _ => history
  | .message _ :: rest, history, path => finishHistory rest (history ++ [List.ofFn path.1]) path.2
  | .challenge _ :: rest, history, path => finishHistory rest (history ++ [[(show E from path.1)]]) path.2

/-- Accumulating the strict prefixes appends exactly the wire encoding of the path. -/
theorem finishHistory_eq {E : Type} (s : List WireStep) (history : List (List E))
    (path : (wireTree E s).ExecutionPath) : finishHistory s history path = history ++ pathMessages s path := by
  induction s generalizing history with
  | nil => exact (List.append_nil _).symm
  | cons step rest ih =>
    cases step with
    | message =>
      change finishHistory rest (history ++ [List.ofFn path.1]) path.2 = _
      rw [ih]
      simp only [pathMessages, List.append_assoc, List.singleton_append]
    | challenge =>
      change finishHistory rest (history ++ [[(show E from path.1)]]) path.2 = _
      rw [ih]
      simp only [pathMessages, List.append_assoc, List.singleton_append]

/-- Terminal knowledge is exactly the retained-table binding and the final opening relation. -/
theorem wire_terminal_iff {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (output : Fin (2^(p+4)) → Fin 25 → E)
    (s : List WireStep) (history : List (List E)) (current : Witness p → Prop)
    (path : (wireTree E s).ExecutionPath)
    (w : ((wireExtractor (p := p) q₀ x output s history current).terminalState path).Witness) :
    ((wireExtractor (p := p) q₀ x output s history current).terminalState path).holds w ↔
      let q := wireWitnessEquiv (p := p) q₀ x output s history current path w
      q = q₀ ∧ if s.isEmpty then current q else endpointClaim (p := p) x output (finishHistory s history path) q := by
  induction s generalizing history current with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | message =>
      rcases path with ⟨message,tail⟩
      have h := ih (history ++ [List.ofFn message])
        (nextPrefixClaim x output rest (history ++ [List.ofFn message])) tail w
      cases rest <;> exact h
    | challenge =>
      rcases path with ⟨r,tail⟩
      have h := ih (history ++ [[(show E from r)]])
        (nextPrefixClaim x output rest (history ++ [[(show E from r)]])) tail w
      cases rest <;> exact h

/-- The GKR schedule always includes fresh initial challenges. -/
theorem steps_ne_nil (p : Nat) : steps p ≠ [] := by
  apply List.ne_nil_of_mem (a := WireStep.challenge Challenge.segment)
  simp only [steps, List.mem_append, List.mem_cons, eq_self, or_true, true_or]

/-- Named terminal identification for the committed-table extractor. -/
noncomputable def terminalWitnessEquiv {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (output : Fin (2^(p+4)) → Fin 25 → E)
    (path : (protocol E p).ExecutionPath) :
    ((roundExtractor (p := p) q₀ x output).terminalState path).Witness ≃ Witness p :=
  wireWitnessEquiv (p := p) q₀ x output (steps p) [] (InputRelation x output) path

/-- The extractor returns the same retained table on every actual path. -/
theorem roundExtractor_extract_eq {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (output : Fin (2^(p+4)) → Fin 25 → E)
    (path : (protocol E p).ExecutionPath)
    (w : ((roundExtractor (p := p) q₀ x output).terminalState path).Witness) :
    (roundExtractor (p := p) q₀ x output).extractWitness path w = terminalWitnessEquiv (p := p) q₀ x output path w :=
  wire_extract_eq q₀ x output (steps p) [] (InputRelation x output) path w

/-- The terminal predicate pins the extracted witness to the PCS table and both openings. -/
theorem roundExtractor_terminal_iff {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (output : Fin (2^(p+4)) → Fin 25 → E)
    (path : (protocol E p).ExecutionPath)
    (w : ((roundExtractor (p := p) q₀ x output).terminalState path).Witness) :
    ((roundExtractor (p := p) q₀ x output).terminalState path).holds w ↔
      let q := (roundExtractor (p := p) q₀ x output).extractWitness path w
      q = q₀ ∧ endpointClaim (p := p) x output (pathMessages (steps p) path) q := by
  change ((wireExtractor (p := p) q₀ x output (steps p) [] (InputRelation x output)).terminalState path).holds w ↔ _
  rw [wire_terminal_iff q₀ x output (steps p) [] (InputRelation x output) path w, finishHistory_eq]
  have hn : (steps p).isEmpty = false := by
    cases h : steps p with
    | nil => exact False.elim (steps_ne_nil p h)
    | cons => rfl
  simp only [hn, Bool.false_eq_true, ite_false, List.nil_append]
  change _ ↔ (let q := (wireExtractor (p := p) q₀ x output (steps p) [] (InputRelation x output)).extractWitness path w
    q = q₀ ∧ endpointClaim (p := p) x output (pathMessages (steps p) path) q)
  rw [wire_extract_eq]

/-- The public-coin certificate for the table supplied by the enclosing PCS extraction. -/
noncomputable def certificate {E : Type} [Field E] [Fintype E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (_hx : IndependentLanePowers x)
    (output : Fin (2^(p+4)) → Fin 25 → E) :
    KnowledgeCertificate (protocol E p) (roles E p) (inputState (p := p) q₀ x output) where
  extractor := roundExtractor (p := p) q₀ x output
  challenges := challenges E p
  prover_preserving := by sorry
  local_bound := by sorry

/-- The named certificate samples exactly the concrete uniform challenge schedule. -/
theorem certificate_challenges {E : Type} [Field E] [Fintype E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (hx : IndependentLanePowers x)
    (output : Fin (2^(p+4)) → Fin 25 → E) :
    (certificate (p := p) q₀ x hx output).challenges = challenges E p := rfl

/-- The named certificate's extraction data retains the terminal witness unchanged. -/
theorem certificate_extract_eq {E : Type} [Field E] [Fintype E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (hx : IndependentLanePowers x)
    (output : Fin (2^(p+4)) → Fin 25 → E) (path : (protocol E p).ExecutionPath)
    (w : ((certificate (p := p) q₀ x hx output).extractor.terminalState path).Witness) :
    (certificate (p := p) q₀ x hx output).extractor.extractWitness path w = terminalWitnessEquiv (p := p) q₀ x output path w :=
  roundExtractor_extract_eq q₀ x output path w

/-- Terminal knowledge is exactly the fixed-table binding, acceptance, and both opening relations. -/
theorem certificate_terminal_iff {E : Type} [Field E] [Fintype E] [CharP E 2] {p : Nat}
    (q₀ : Witness p) (x : E) (hx : IndependentLanePowers x)
    (output : Fin (2^(p+4)) → Fin 25 → E) (path : (protocol E p).ExecutionPath)
    (w : ((certificate (p := p) q₀ x hx output).extractor.terminalState path).Witness) :
    ((certificate (p := p) q₀ x hx output).extractor.terminalState path).holds w ↔
      let q := (certificate (p := p) q₀ x hx output).extractor.extractWitness path w
      q = q₀ ∧ endpointClaim (p := p) x output (pathMessages (steps p) path) q :=
  roundExtractor_terminal_iff q₀ x output path w

end LeanVmSecurity.Keccak.Gkr
