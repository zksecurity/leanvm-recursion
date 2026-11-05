/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Layout
public import LeanVmSecurity.Compose.Transport

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-! The §8 oracle message order, including the recycled Keccak instance point. Acceptance flags represent explicit rejection on malformed bus/table prefixes. The mathematical GKR and WHIR coefficient messages still require their compressed-wire refinements. -/

@[expose] public section

namespace LeanVmSecurity.Compose

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp

noncomputable section

/-- Public input contributes one fresh scalar, with no prover message. -/
def publicInputProtocol : Protocol := .public .receiver E fun _ => .done

/-- Annex C after its external instance-point adapter; §8 supplies that point from the table phase. -/
def gkrSteps (packs : ℕ) : List Keccak.Gkr.WireStep :=
  (Keccak.Gkr.steps packs).drop (packs + 4)

/-- The public GKR suffix has no oracle messages and keeps the existing message/role decoration. -/
def gkrProtocol (packs : ℕ) : Protocol :=
  ⟨Keccak.Gkr.wireTree E (gkrSteps packs), Keccak.Gkr.wireRoles E (gkrSteps packs),
    noOracles (gkrSteps packs)⟩
where
  /-- GKR's public coefficient vectors require no oracle interface. -/
  noOracles : (steps : List Keccak.Gkr.WireStep) →
      (Keccak.Gkr.wireTree E steps).OracleDecoration
    | [] => PUnit.unit
    | .message _ :: rest => ⟨PUnit.unit, fun _ => noOracles rest⟩
    | .challenge _ :: rest => ⟨PUnit.unit, fun _ => noOracles rest⟩

/-- Bus and table aborts remain explicit in every subsequent predicate. -/
abbrev TableOutput := Option TableSumcheck.Output

/-- Locate the known Keccak column in the parsed table's fixed-width column list. The zero defaults only totalize rejected or malformed authored endpoints. -/
def tableColumn (out : TableOutput) (column : ℕ) : Option ColumnClaim := do
  let out ← out
  out.columns.find? fun claim => match claim.column with
    | .table table c => table.val == 5 && c == column
    | .boundary _ => false

/-- The table phase's existing Keccak point, without sampling a replacement. -/
def instancePoint (packs : ℕ) (out : TableOutput) : Fin (packs + 4) → E :=
  fun i => ((tableColumn out 0).map ColumnClaim.point).getD [] |>.getD i.val 0

/-- The fixed public output-lane values are those sent by the table phase. -/
def outputValues (out : TableOutput) (lane : Fin 25) : E :=
  ((tableColumn out (90 + lane.val)).map ColumnClaim.value).getD 0

/-- A constant table with the public output evaluations; GKR uses it only at the already-fixed instance point. -/
def outputTable (packs : ℕ) (out : TableOutput) : Fin (2 ^ (packs + 4)) → Fin 25 → E :=
  fun _ lane => outputValues out lane

/-- The existing column claim pool, retaining source order and appending the public-input claims. -/
def columnPool (prog : Program) (layout : Layout) (input : PublicInput)
    (out : TableOutput) (publicPoint : Option E) : List ColumnClaim :=
  match out with
  | none => []
  | some out => out.bus.claims prog layout ++ out.columns ++
      match publicPoint with | none => [] | some r => publicInputClaims layout input r

/-- Public shape/check flags and every actual committed-column claim. Virtual output values are consumed by GKR. -/
def pooled {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    (out : TableOutput) (publicPoint : Option E) (q : Whir.Table K M) : Prop :=
  match out with
  | none => False
  | some out => out.active = true ∧ (stack.interpret q).Fits layout ∧
      out.bus.point.length = layout.busDepth prog ∧
      (∀ claim ∈ columnPool prog layout input (some out) publicPoint,
        ¬ virtualOutput claim → claim.Holds (stack.interpret q) layout)

/-- The GKR residual before segment/lane batching, evaluated at the recycled instance point. -/
def initialPoint {p : ℕ} (point : Fin (p + 4) → E) (rest : Fin 6 → E) : Fin (p + 10) → E :=
  fun i => if h : i.val < p + 4 then point ⟨i.val, h⟩ else rest ⟨i.val - (p + 4), by omega⟩

/-- The GKR residual before segment/lane batching, evaluated at the recycled instance point. -/
def keccakStart {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (out : TableOutput) (q : Whir.Table K M) : Prop :=
  ∀ rest : Fin 6 → E, Keccak.Gkr.initialIdentity (ofK g) (outputTable p out)
    (stack.bits q) (initialPoint (instancePoint p out) rest)

/-- The Keccak discrepancy is restricted on the same descending-coordinate draws as the table sumcheck. Its individual degree is one; it is not tested at an independent point. -/
def keccakRider {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (draws : List E) (q : Whir.Table K M) : Prop :=
  ∀ point : Fin (p + 4) → E,
    (∀ i, layout.maxHeight - 1 - i.val < draws.length →
      point i = draws.getD (layout.maxHeight - 1 - i.val) 0) →
    ∀ rest : Fin 6 → E, Keccak.Gkr.initialIdentity (ofK g) (stack.outputs q)
      (stack.bits q) (initialPoint point rest)

/-- The obligations framed through the bus while its own certificate reduces balance and AIR riders. -/
def busFrame {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (q : Whir.Table K M) : Prop :=
  (stack.interpret q).execution.PublicBoundary input ∧
    Keccak.Gkr.InputRelation (ofK g) (stack.outputs q) (stack.bits q)

/-- Adapt the bus certificate's logical stack and named identity maps to the physical candidate, framing public input and Keccak. -/
def busReduction {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) :
    Reduction (Bus.protocol prog layout) (Whir.Table K M) (Option Bus.Output) :=
  componentReduction (Bus.protocol prog layout)
    (pullLabels stack.interpret (busFrame stack input) (Bus.labels prog layout))
    (Bus.outputClaim prog layout)
    (fun out q => match out with
      | none => False
      | some out => Bus.Terminal layout out (stack.interpret q) ∧ busFrame stack input q)
    (Bus.challenges prog layout)
    (fun fixed => Bus.certificate prog layout (stack.interpret fixed))
    (fun fixed preserving bounded =>
      ⟨pull_preserving stack.interpret (busFrame stack input) fixed (Bus.labels prog layout)
        _ preserving,
       pull_bounded stack.interpret (busFrame stack input) fixed (Bus.labels prog layout)
        _ _ bounded⟩)
    (by
      have endpoint := pull_endpoint (Bus.protocol prog layout) stack.interpret (busFrame stack input)
        (Bus.labels prog layout) (Bus.outputClaim prog layout)
        (fun out q => match out with | none => False | some out => Bus.Terminal layout out q)
        (fun fixed => (Bus.terminalRelation prog layout fixed).knowledge_iff)
      intro fixed path witness
      refine (endpoint fixed path witness).trans ?_
      apply and_congr_right
      intro _
      cases Bus.outputClaim prog layout path with
      | none => exact and_iff_left_of_imp False.elim
      | some out => exact Iff.rfl)

/-- The table phase transfers both ordinary claims and the sampled Keccak discrepancy, while still owing the public-input line check. -/
def tableEndpoint {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (q : Whir.Table K M) : Prop :=
  pooled stack input out none q ∧
    (stack.interpret q).execution.PublicBoundary input ∧ keccakStart stack out q

/-- Cubic round labels carry the extra multilinear Keccak rider on their actual shared coordinates. -/
def tableRoundsLabels {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Bus.Output) (xi : E) :
    (count : ℕ) → List E → E → Bool →
      ListLift.Labels (Whir.Table K M) (TableSumcheck.roundsProtocol count).tree
  | 0, draws, current, active =>
      ⟨fun q => TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret q) ∧
        (stack.interpret q).execution.PublicBoundary input ∧ keccakRider stack draws q,
        fun values => tableEndpoint stack input (some
          ⟨bus, TableSumcheck.finalClaims layout draws.reverse values,
            active && decide (TableSumcheck.formula prog layout bus xi draws.reverse values = current)⟩)⟩
  | count + 1, draws, current, active =>
      ⟨fun q => TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret q) ∧
        (stack.interpret q).execution.PublicBoundary input ∧ keccakRider stack draws q,
        fun message =>
          ⟨fun q => TableSumcheck.roundRelation layout bus xi draws current active (stack.interpret q) ∧
            (stack.interpret q).execution.PublicBoundary input ∧ keccakRider stack draws q,
            fun
            | none => fun _ => False
            | some r => tableRoundsLabels stack input bus xi count (draws ++ [r])
                (TableSumcheck.messageOps.evaluate current message r)
                (active && TableSumcheck.messageOps.accept current message)⟩⟩

/-- Table samplers following a rejected bus prefix terminate at the first round challenge. -/
def rejectedTableRounds : (count : ℕ) → RoundExtractor.ChallengeSchedule
    (TableSumcheck.roundsProtocol count).tree (TableSumcheck.roundsProtocol count).roles
  | 0 => ⟨PUnit.unit, fun _ => PUnit.unit⟩
  | count + 1 => fun _ => ⟨⟨pure none, overE 3⟩, fun
      | none => PUnit.unit
      | some _ => rejectedTableRounds count⟩

/-- The table adapter uses the existing cubic certificate and its schedule, with a same-coordinate Keccak rider. The local degree-three bound dominates the rider's degree one. -/
def tableReduction {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (bus : Option Bus.Output) :
    Reduction (TableSumcheck.protocol layout) (Whir.Table K M) TableOutput :=
  match bus with
  | none => reduction (TableSumcheck.protocol layout) (falseLabels _ _)
      (fun _ => none) (tableEndpoint stack input)
      ⟨⟨$ᵗ E, overE (constraintCount + 2)⟩, fun _ => rejectedTableRounds layout.maxHeight⟩
      (by sorry) (by sorry) (by sorry)
  | some bus => componentReduction (TableSumcheck.protocol layout)
      ⟨fun q => Bus.Terminal layout bus (stack.interpret q) ∧ busFrame stack input q,
        fun xi => tableRoundsLabels stack input bus xi layout.maxHeight []
          (TableSumcheck.target bus xi) bus.active⟩
      (TableSumcheck.outputClaim prog layout bus) (tableEndpoint stack input)
      (TableSumcheck.challenges layout bus)
      (fun fixed => TableSumcheck.certificate layout bus (stack.interpret fixed))
      (by sorry) (by sorry)

/-- After the public-input draw, the three verifier-derived limb claims replace the global boundary obligation. -/
def publicEndpoint {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (r : E) (q : Whir.Table K M) : Prop :=
  pooled stack input out (some r) q ∧ keccakStart stack out q

/-- The public-input certificate retains the physical stack and pays a single degree-one test. -/
def publicReduction {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) :
    Reduction publicInputProtocol (Whir.Table K M) E :=
  reduction publicInputProtocol
    ⟨tableEndpoint stack input out, fun r => publicEndpoint stack input out r⟩
    (fun path => path.1) (publicEndpoint stack input out)
    ⟨⟨$ᵗ E, overE 1⟩, fun _ => PUnit.unit⟩ (by sorry) (by sorry) (by sorry)

/-- Read an actual coefficient/scalar position in a fixed-width GKR wire encoding. Shape and round-trip laws identify these total reads on typed paths. -/
def wireValue (history : List (List E)) (message coordinate : ℕ) : E :=
  (history.getD message []).getD coordinate 0

/-- Parse Annex C's typed transcript from the actual suffix messages and the externally supplied instance point. -/
def gkrTranscript (packs : ℕ) (out : TableOutput)
    (path : (gkrProtocol packs).tree.ExecutionPath) : Keccak.Gkr.Transcript E packs :=
  let history := (List.ofFn fun i => [instancePoint packs out i]) ++
    Keccak.Gkr.pathMessages (gkrSteps packs) path
  let get := wireValue history
  let opening := packs + 11 + 12 * (2 * packs + 28)
  { instancePoint := instancePoint packs out
    segment := get (packs + 4) 0
    lanePoint := fun i => get (packs + 5 + i.val) 0
    middleValue := get (packs + 10) 0
    layers := fun d =>
      let offset := packs + 11 + (2 * packs + 28) * d.val
      { product := fun i => get offset i.val
        point := get (offset + 1) 0
        packPolys := fun i j => get (offset + 2 + 2 * i.val) j.val
        packPoint := fun i => get (offset + 3 + 2 * i.val) 0
        positionPolys := fun i j => get (offset + 2 * packs + 4 + 2 * i.val) j.val
        positionPoint := fun i => get (offset + 2 * packs + 5 + 2 * i.val) 0
        evaluations := fun i => get (offset + 2 * packs + 26) i.val
        beta := get (offset + 2 * packs + 27) 0 }
    openings := {
      outputPolys := fun i j => get (opening + 2 * i.val) j.val
      outputPoint := fun i => get (opening + 2 * i.val + 1) 0
      outputValue := get (opening + 12) 0
      inputPolys := fun i j => get (opening + 13 + 2 * i.val) j.val
      inputPoint := fun i => get (opening + 14 + 2 * i.val) 0
      slices := fun i => get (opening + 33) i.val } }

/-- The committed-middle opening is an ordinary claim on the packed stack region. -/
def wordClaim {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (transcript : Keccak.Gkr.Transcript E p) :
    Whir.Claim E M :=
  ⟨Whir.eqWeight (stack.ring.lift
    (Keccak.Gkr.appendSlot transcript.instancePoint transcript.openings.outputPoint)),
    transcript.openings.outputValue⟩

/-- The 64 final slice values, at their shared low-instance/pack/slot point. -/
def sliceStatement {p : ℕ} (transcript : Keccak.Gkr.Transcript E p) : RingSwitch.Statement (p + 10) :=
  let last := Keccak.Gkr.nextClaim (transcript.layers (Fin.last 11))
  let instances : Fin (p + 4) → E := fun i =>
    if h : i.val < 4 then transcript.openings.inputPoint ⟨i.val, h.trans (by decide)⟩
    else last.point ⟨i.val - 4, by omega⟩
  ⟨Keccak.Gkr.appendSlot instances (fun i => transcript.openings.inputPoint ⟨i.val + 4, by omega⟩),
    transcript.openings.slices⟩

/-- After GKR only public verifier checks, physical column claims, the word claim, and 64 slice claims remain. -/
def gkrEndpoint {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (transcript : Keccak.Gkr.Transcript E p) (q : Whir.Table K M) : Prop :=
  pooled stack input out (some r) q ∧
    Keccak.Gkr.Accepts (ofK g) (outputTable p out) transcript ∧
    Keccak.Gkr.TerminalRelation (ofK g) (stack.bits q) transcript

/-- GKR prefix predicates from the existing fixed-table certificate, with all physical claims framed through the suffix. -/
def gkrLabels {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E) :
    (steps : List Keccak.Gkr.WireStep) → List (List E) → (Whir.Table K M → Prop) →
      ListLift.Labels (Whir.Table K M) (Keccak.Gkr.wireTree E steps)
  | [], _, current => current
  | .message _ :: rest, history, current => ⟨current, fun message =>
      gkrLabels stack input out r rest (history ++ [List.ofFn message])
        (fun q => pooled stack input out (some r) q ∧
          Keccak.Gkr.nextPrefixClaim (ofK g) (outputTable p out) rest
            (history ++ [List.ofFn message]) (stack.bits q))⟩
  | .challenge _ :: rest, history, current => ⟨current, fun challenge =>
      gkrLabels stack input out r rest (history ++ [[challenge]])
        (fun q => pooled stack input out (some r) q ∧
          Keccak.Gkr.nextPrefixClaim (ofK g) (outputTable p out) rest
            (history ++ [[challenge]]) (stack.bits q))⟩

/-- Restrict the Keccak certificate at the table-supplied instance prefix. The instance-coordinate tests are charged to the table rider, not sampled again. -/
def gkrReduction {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E) :
    Reduction (gkrProtocol p) (Whir.Table K M) (Keccak.Gkr.Transcript E p) :=
  componentReduction (gkrProtocol p)
    (gkrLabels stack input out r (gkrSteps p) (List.ofFn fun i => [instancePoint p out i])
      (publicEndpoint stack input out r))
    (gkrTranscript p out) (gkrEndpoint stack input out r)
    (Keccak.Gkr.wireChallenges E (gkrSteps p))
    (fun fixed => Keccak.Gkr.certificate (stack.bits fixed) (ofK g) independentLanePowers (outputTable p out))
    (by sorry) (by sorry)

/-- Ordinary claims appear after the ring-switched claim; the committed-middle word is pooled last. -/
def openingClaims {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (transcript : Keccak.Gkr.Transcript E p) (coefficients : Vector E 6) : List (Whir.Claim E M) :=
  RingSwitch.outputClaim stack.ring (sliceStatement transcript) coefficients ::
    (physicalClaims stack (columnPool prog layout input out (some r)) ++ [wordClaim stack transcript])

/-- Final public checks are independent of any extracted candidate. -/
def publicAccepted {prog : Program} {layout : Layout} {M p : ℕ}
    (_stack : StackLayout prog layout M p) (out : TableOutput)
    (transcript : Keccak.Gkr.Transcript E p) : Prop :=
  (match out with
    | none => False
    | some out => out.active = true ∧ out.bus.point.length = layout.busDepth prog) ∧
    Keccak.Gkr.Accepts (ofK g) (outputTable p out) transcript

/-- Before ring switching, retain the verified word claim and all ordinary physical claims. -/
def ringFrame {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (transcript : Keccak.Gkr.Transcript E p) (q : Whir.Table K M) : Prop :=
  publicAccepted stack out transcript ∧ (wordClaim stack transcript).Holds (fun u => ofK (q u)) ∧
    ∀ claim ∈ physicalClaims stack (columnPool prog layout input out (some r)),
      claim.Holds (fun u => ofK (q u))

/-- At the PCS seam every remaining obligation is an actual weighted claim on the same physical stack. -/
def openingEndpoint {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (transcript : Keccak.Gkr.Transcript E p) (coefficients : Vector E 6)
    (q : Whir.Table K M) : Prop :=
  publicAccepted stack out transcript ∧
    ∀ claim ∈ openingClaims stack input out r transcript coefficients,
      claim.Holds (fun u => ofK (q u))

/-- The six stage predicates are precisely Annex A's Frobenius equations, with a retained physical-claim frame. -/
def ringLabels {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (transcript : Keccak.Gkr.Transcript E p) :
    (count used : ℕ) → Vector E used → ListLift.Labels (Whir.Table K M) (RingSwitch.draws count).tree
  | 0, _, coefficients => fun q => ringFrame stack input out r transcript q ∧
      (RingSwitch.stageState stack.ring q (sliceStatement transcript) coefficients).holds q
  | count + 1, used, coefficients =>
      ⟨fun q => ringFrame stack input out r transcript q ∧
        (RingSwitch.stageState stack.ring q (sliceStatement transcript) coefficients).holds q,
        fun challenge => ringLabels stack input out r transcript count (used + 1)
          (coefficients.push challenge)⟩

/-- The ring-switch adapter uses the existing six stage maps and their errors, with all earlier physical claims framed through it. -/
def ringReduction {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (transcript : Keccak.Gkr.Transcript E p) :
    Reduction (RingSwitch.draws 6) (Whir.Table K M) (Vector E 6) :=
  componentReduction (RingSwitch.draws 6) (ringLabels stack input out r transcript 6 0 #v[])
    (RingSwitch.coefficients 6) (openingEndpoint stack input out r transcript)
    (RingSwitch.challenges 6)
    (fun fixed => RingSwitch.certificate stack.ring fixed (sliceStatement transcript))
    (by sorry) (by sorry)

/-- The outer §8 reductions end immediately before the PCS's initial lambda draw. -/
def outerProtocol (prog : Program) (layout : Layout) (packs : ℕ) : Protocol :=
  appendProtocol
    (appendProtocol
      (appendProtocol
        (appendProtocol (Bus.protocol prog layout) (TableSumcheck.protocol layout)) publicInputProtocol)
      (gkrProtocol packs))
    (RingSwitch.draws 6)

/-- Closed outer endpoint data, retaining every actual earlier endpoint rather than existentially replacing it. -/
abbrev OuterOutput (packs : ℕ) :=
  ((((Option Bus.Output × TableOutput) × E) × Keccak.Gkr.Transcript E packs) × Vector E 6)

/-- The table adapter starts at the actual bus terminal relation, including explicit rejection. -/
theorem bus_table_seam {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    (claim : Option Bus.Output) (witness : Whir.Table K M) :
    (tableReduction stack input claim).input witness ↔
      (busReduction stack input).relation claim witness := by
  cases claim <;> exact Iff.rfl

/-- Public-input testing starts at the table endpoint on the same retained stack. -/
theorem table_public_seam {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    (bus : Option Bus.Output) (claim : TableOutput) (witness : Whir.Table K M) :
    (publicReduction stack input claim).input witness ↔
      (tableReduction stack input bus).relation claim witness := by
  cases bus <;> exact Iff.rfl

/-- The first predicate of the restricted GKR wire suffix is its supplied input predicate. -/
theorem input_gkrLabels {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (steps : List Keccak.Gkr.WireStep) (history : List (List E))
    (current : Whir.Table K M → Prop) :
    ListLift.input (gkrLabels stack input out r steps history current) = current := by
  cases steps with
  | nil => rfl
  | cons step rest => cases step <;> rfl

/-- GKR consumes the table's recycled-point obligation after the public-input test. -/
theorem public_gkr_seam {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    (out : TableOutput) (r : E) (witness : Whir.Table K M) :
    (gkrReduction stack input out r).input witness ↔
      (publicReduction stack input out).relation r witness := by
  change ListLift.input (gkrLabels stack input out r _ _ _) witness ↔ _
  rw [input_gkrLabels]
  exact Iff.rfl

/-- ArkLib sequential composition of bus, table, public input, the restricted GKR certificate, and ring switching. Each seam is an explicit phase-B proof obligation. -/
def outerReduction {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) :
    Reduction (outerProtocol prog layout p) (Whir.Table K M) (OuterOutput p) :=
  let busTable := (busReduction stack input).then (tableReduction stack input) (bus_table_seam stack input)
  let publicStage := busTable.then (fun endpoint => publicReduction stack input endpoint.2)
    (fun endpoint => table_public_seam stack input endpoint.1 endpoint.2)
  let keccak := publicStage.then (fun endpoint =>
    gkrReduction stack input endpoint.1.2 endpoint.2)
    (fun endpoint => public_gkr_seam stack input endpoint.1.2 endpoint.2)
  keccak.then (fun endpoint =>
    ringReduction stack input endpoint.1.1.2 endpoint.1.2 endpoint.2) (by sorry)

/-- The exact physical weighted-claim list read from an outer execution. -/
def OuterOutput.claims {prog : Program} {layout : Layout} {M p : ℕ}
    (out : OuterOutput p) (stack : StackLayout prog layout M p) (input : PublicInput) :
    List (Whir.Claim E M) :=
  openingClaims stack input out.1.1.1.2 out.1.1.2 out.1.2 out.2

/-- The outer reduction's endpoint has exactly the claims passed to the real WHIR opening. -/
theorem outer_endpoint_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : OuterOutput p)
    (q : Whir.Table K M) :
    (outerReduction stack input).relation out q ↔
      publicAccepted stack out.1.1.1.2 out.1.2 ∧
        ∀ claim ∈ out.claims stack input, claim.Holds (fun u => ofK (q u)) := Iff.rfl

end
end LeanVmSecurity.Compose
