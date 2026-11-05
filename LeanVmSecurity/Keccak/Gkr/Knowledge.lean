/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.Protocol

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

/-- A sumcheck residual fixes the sampled coordinates and sums the remaining Boolean cube. -/
def residualSum {E : Type*} [CommRing E] {n : Nat}
    (summand : (Fin n → E) → E) (point : Fin n → E) (used : Nat) : E :=
  ∑ b : Fin (2^(n-used)), summand fun i =>
    if i.val < used then point i else if b.val.testBit (i.val-used) then 1 else 0

/-- A running sumcheck target is the last sampled message evaluation, or the initial target. -/
def runningValue {E : Type*} [CommRing E] {n degree : Nat}
    (polys : Fin n → Fin (degree+1) → E) (point : Fin n → E) (value : E) (used : Nat) : E :=
  if used = 0 then value else ∑ i, if i.val+1 = used then polyEval (polys i) (point i) else 0

/-- The pack-and-segment multilinear extension of one packed linear-layer position. -/
noncomputable def linearAtPack {E : Type*} [CommRing E] [CharP E 2] {p : Nat}
    (q : Witness p) (d : Fin 12) (s : E) (r : Fin (p+1) → E) (j : Fin 1600) : E :=
  ∑ m : Fin 2, ∑ b : Fin (2^p), eqWeight r (b.val+2^p*m.val) *
    (packedLinear q d m b j).eval s

/-- The cubic pack-and-segment summand after evaluating the product polynomial. -/
noncomputable def packSummand {E : Type*} [CommRing E] [CharP E 2] {p : Nat}
    (q : Witness p) (d : Fin 12) (c : Claim E p) (s : E) (r : Fin (p+1) → E) : E :=
  let one := ∑ i, muAt s i
  let a := linearAtPack q d s r
  eqEval c.point r * ∑ j, c.weights j * (one*a j + (one+a (along j 1))*a (along j 2))

/-- One of the three shifted, zero-padded position evaluations. -/
noncomputable def shiftedEvaluation {E : Type*} [CommRing E] [CharP E 2] {p : Nat}
    (q : Witness p) (d : Fin 12) (s : E) (r : Fin (p+1) → E)
    (z : Fin 11 → E) (shift : Nat) : E :=
  mle (fun j : Fin 2048 => if h : j.val < 1600 then
    linearAtPack q d s r (along ⟨j.val,h⟩ shift) else 0) z

/-- The cubic position summand, with the pack-and-segment coordinates fixed. -/
noncomputable def positionSummand {E : Type*} [CommRing E] [CharP E 2] {p : Nat}
    (q : Witness p) (d : Fin 12) (c : Claim E p) (t : LayerTranscript E p)
    (z : Fin 11 → E) : E :=
  let one := ∑ i, muAt t.point i
  let a := shiftedEvaluation q d t.point t.packPoint z
  eqEval c.point t.packPoint *
    mle (fun j : Fin 2048 => if h : j.val < 1600 then c.weights ⟨j.val,h⟩ else 0) z *
      (one*a 0 + (one+a 1)*a 2)

/-- The exact middle-word table at the initial batch point. -/
def middleWord {E : Type*} [CommRing E] [CharP E 2] {p : Nat}
    (x : E) (q : Witness p) (t : Transcript E p) (slot : Fin 64) : E :=
  mle (fun b => laneValue x (q b slot)) t.instancePoint

/-- The middle claim is weighted by the segment and lane challenges before the first layer. -/
def MiddleHolds {E : Type*} [CommRing E] [CharP E 2] {p : Nat}
    (x : E) (q : Witness p) (t : Transcript E p) : Prop :=
  t.middleValue = (1-t.segment) *
    ∑ l : Fin 25, eqWeight t.lanePoint l.val * middleWord x q t ⟨25+l.val,by omega⟩

/-- The true quadratic summand in the six committed-middle opening rounds. -/
def wordSummand {E : Type*} [CommRing E] [CharP E 2] {p : Nat}
    (x : E) (q : Witness p) (t : Transcript E p) (r : Fin 6 → E) : E :=
  mle (fun slot : Fin 64 => if _h : 25 ≤ slot.val ∧ slot.val < 50 then
    (1-t.segment)*eqWeight t.lanePoint (slot.val-25) else 0) r *
      mle (middleWord x q t) r

/-- The true quadratic input-opening summand, for a fixed committed table. -/
noncomputable def inputSummand {E : Type*} [CommRing E] [CharP E 2] {p : Nat}
    (q : Witness p) (t : Transcript E p) (r : Fin 10 → E) : E :=
  let c := nextClaim (t.layers (Fin.last 11))
  let low : Fin 4 → E := fun i => r ⟨i.val,by omega⟩
  let slot : Fin 6 → E := fun i => r ⟨i.val+4,by omega⟩
  let inst : Fin (p+4) → E := fun i => if h : i.val < 4 then low ⟨i.val,h⟩
    else c.point ⟨i.val-4,by omega⟩
  mle c.mu low * ∑ z : Fin 64,
    mle (fun s => inputWeight c s z) slot *
      mle (fun s => mle (fun b => ZMod.castHom (dvd_refl 2) E (q b s z)) inst) slot

/-- The scalar identity tested by the initial point, with the middle value fixed honestly. -/
noncomputable def initialIdentity {E : Type*} [CommRing E] [CharP E 2] {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (r : Fin (p+10) → E) : Prop :=
  let t : Transcript E p := {
    instancePoint := fun i => r ⟨i.val,by omega⟩
    segment := r ⟨p+4,by omega⟩
    lanePoint := fun i => r ⟨p+5+i.val,by omega⟩
    middleValue := 0
    layers := fun _ => ⟨0,0,0,0,0,0,0,0⟩
    openings := ⟨0,0,0,0,0,0⟩ }
  let middle := (1-t.segment) *
    ∑ l : Fin 25, eqWeight t.lanePoint l.val * middleWord x q t ⟨25+l.val,by omega⟩
  ClaimHolds q 0 (firstClaim x output { t with middleValue := middle })

/-- Flatten the initial instance, segment, and lane challenges in wire order. -/
def initialPoint {E : Type*} {p : Nat} (t : Transcript E p) (i : Fin (p+10)) : E :=
  if h : i.val < p+4 then t.instancePoint ⟨i.val,h⟩
  else if h' : i.val = p+4 then t.segment else t.lanePoint ⟨i.val-(p+5),by omega⟩

/-- Mathematical claim at a cut in the public message schedule. -/
inductive Cut where
  | start (used : Nat)
  | layer (d : Fin 12)
  | product (d : Fin 12)
  | pack (d : Fin 12) (used : Nat)
  | position (d : Fin 12) (used : Nat)
  | batch (d : Fin 12)
  | word (used : Nat)
  | wordEnd
  | input (used : Nat)
  | inputEnd

/-- A message and its challenge have the same pre-challenge semantic sum claim. -/
def roundCuts (count : Nat) (cut : Nat → Cut) : List Cut :=
  (List.range count).flatMap fun i => [cut i, cut i]

/-- Semantic cuts in exactly the order of the wire schedule. -/
def cuts (p : Nat) : List Cut :=
  (List.range (p+10)).map .start ++ [.start (p+10)] ++
  (List.ofFn fun d : Fin 12 =>
    [.layer d, .product d] ++ roundCuts (p+1) (.pack d) ++ roundCuts 11 (.position d) ++
      [.position d 11, .batch d]).flatten ++
  roundCuts 6 .word ++ [.wordEnd] ++ roundCuts 10 .input ++ [.inputEnd]

/-- The honest residual claim at one cut, evaluated only on data already authored there.
Compatible accepting completions supply the deterministic verifier checks. -/
noncomputable def cutHolds {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (t : Transcript E p) : Cut → Prop
  | .start used => ∀ r : Fin (p+10) → E,
      (∀ i, i.val < used → r i = initialPoint t i) → initialIdentity x output q r
  | .layer d | .product d => MiddleHolds x q t ∧ ClaimHolds q d.castSucc (claimAt x output t d.castSucc)
  | .pack d used => MiddleHolds x q t ∧
      runningValue (t.layers d).packPolys (t.layers d).packPoint
        (polyEval (t.layers d).product (t.layers d).point) used =
      residualSum (packSummand q d (claimAt x output t d.castSucc) (t.layers d).point)
        (t.layers d).packPoint used
  | .position d used => MiddleHolds x q t ∧
      runningValue (t.layers d).positionPolys (t.layers d).positionPoint
        (roundsEnd (t.layers d).packPolys (t.layers d).packPoint
          (polyEval (t.layers d).product (t.layers d).point)) used =
      residualSum (positionSummand q d (claimAt x output t d.castSucc) (t.layers d))
        (t.layers d).positionPoint used
  | .batch d => MiddleHolds x q t ∧ ∀ k : Fin 3,
      (t.layers d).evaluations k = shiftedEvaluation q d (t.layers d).point
        (t.layers d).packPoint (t.layers d).positionPoint k.val
  | .word used => ClaimHolds q (Fin.last 12) (claimAt x output t (Fin.last 12)) ∧
      runningValue t.openings.outputPolys t.openings.outputPoint t.middleValue used =
        residualSum (wordSummand x q t) t.openings.outputPoint used
  | .wordEnd => ClaimHolds q (Fin.last 12) (claimAt x output t (Fin.last 12)) ∧
      runningValue t.openings.outputPolys t.openings.outputPoint t.middleValue 6 =
        residualSum (wordSummand x q t) t.openings.outputPoint 6
  | .input used => t.openings.outputValue = mle (middleWord x q t) t.openings.outputPoint ∧
      runningValue t.openings.inputPolys t.openings.inputPoint
        (claimAt x output t (Fin.last 12)).value used =
        residualSum (inputSummand q t) t.openings.inputPoint used
  | .inputEnd => t.openings.outputValue = mle (middleWord x q t) t.openings.outputPoint ∧
      runningValue t.openings.inputPolys t.openings.inputPoint
        (claimAt x output t (Fin.last 12)).value 10 =
        residualSum (inputSummand q t) t.openings.inputPoint 10

/-- A prefix retains its fixed-table residual claim and can be completed to accepting checks. -/
noncomputable def prefixClaim {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (history : List (List E))
    (q : Witness p) : Prop :=
  ∃ cut, (cuts p)[history.length]? = some cut ∧ ∃ t : Transcript E p,
    history <+: transcriptMessages t ∧ Accepts x output t ∧ cutHolds x output q t cut

/-- The endpoint is exactly acceptance and the two opening relations for the fixed committed table. -/
noncomputable def endpointClaim {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (history : List (List E))
    (q : Witness p) : Prop :=
  ∃ t : Transcript E p, transcriptMessages t = history ∧ Accepts x output t ∧ TerminalRelation x q t

/-- The next prefix retains its honest residual claim or its final opening relation. -/
noncomputable def nextPrefixClaim {E : Type} [CommRing E] [CharP E 2] {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E)
    (rest : List WireStep) (history : List (List E)) (w : Witness p) : Prop :=
  if rest.isEmpty then endpointClaim (p := p) x output history w else prefixClaim x output history w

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
