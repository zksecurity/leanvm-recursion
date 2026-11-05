/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.PublicInput
public import LeanVmSecurity.Compose.GkrEncoding

set_option Elab.async false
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

/-- The table draws fix exactly their existing descending instance coordinates. -/
def riderFixed (layout : Layout) (packs : ℕ) (draws : List E) : Fin (packs + 10) → Option E :=
  fun coordinate => if coordinate.val < packs + 4 ∧
    layout.maxHeight - 1 - coordinate.val < draws.length then
      some (draws.getD (layout.maxHeight - 1 - coordinate.val) 0) else none

/-- Every full GKR point decomposes into its instance and six segment/lane coordinates. -/
theorem initialPoint_decompose {p : ℕ} (full : Fin (p + 10) → E) :
    initialPoint (fun i => full ⟨i.val, by omega⟩)
      (fun i => full ⟨p + 4 + i.val, by omega⟩) = full := by
  funext i
  simp only [initialPoint]
  split
  · rfl
  · apply congrArg full
    apply Fin.ext
    dsimp only
    omega

/-- The Keccak rider is a restriction of the fixed multilinear discrepancy table. -/
theorem keccakRider_iff_zeroOn {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (draws : List E) (q : Whir.Table K M) :
    keccakRider stack draws q ↔
      ZeroOn (Keccak.Gkr.mle (Keccak.Gkr.initialTable (ofK g) (stack.outputs q) (stack.bits q)))
        (riderFixed layout p draws) := by
  constructor
  · intro rider full agrees
    apply (Keccak.Gkr.initialIdentity_iff_zero (ofK g) (stack.outputs q) (stack.bits q) full).mp
    rw [← initialPoint_decompose full]
    apply rider
    intro coordinate bounded
    exact agrees ⟨coordinate.val, by omega⟩ _ (by
      simp only [riderFixed, coordinate.isLt, bounded, and_self, ite_true])
  · intro known point agrees rest
    apply (Keccak.Gkr.initialIdentity_iff_zero (ofK g) (stack.outputs q) (stack.bits q) _).mpr
    apply known
    intro coordinate scalar assigned
    dsimp only [riderFixed] at assigned
    split at assigned
    · rename_i bounded
      have scalar_eq := Option.some.inj assigned
      change initialPoint point rest coordinate = scalar
      simp only [initialPoint, bounded.1, dite_true]
      exact (agrees ⟨coordinate.val, bounded.1⟩ bounded.2).trans scalar_eq
    · contradiction

/-- Physical weighted claims and their nonvirtual logical column claims are equivalent candidate by candidate. -/
theorem physicalClaims_hold_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (claims : List ColumnClaim) (q : Whir.Table K M) :
    (∀ claim ∈ physicalClaims stack claims, claim.Holds (fun u => ofK (q u))) ↔
      ∀ claim ∈ claims, ¬ virtualOutput claim → claim.Holds (stack.interpret q) layout := by
  classical
  constructor
  · intro holds claim member ordinary
    apply (stack.column_correct q claim ordinary).mp
    apply holds (stack.columnClaim claim)
    exact List.mem_map.mpr ⟨claim, List.mem_filter.mpr ⟨member, decide_eq_true ordinary⟩, rfl⟩
  · intro holds claim member
    obtain ⟨logical, filtered, rfl⟩ := List.mem_map.mp member
    obtain ⟨member, ordinary⟩ := List.mem_filter.mp filtered
    exact (stack.column_correct q logical (of_decide_eq_true ordinary)).mpr
      (holds logical member (of_decide_eq_true ordinary))

/-- Public table checks together with the physical claims are exactly the pooled column obligation. -/
theorem pooled_physical_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (r : Option E) (q : Whir.Table K M) :
    pooled stack input out r q ↔
      (match out with
        | none => False
        | some out => out.active = true ∧ out.bus.point.length = layout.busDepth prog) ∧
      ∀ claim ∈ physicalClaims stack (columnPool prog layout input out r),
        claim.Holds (fun u => ofK (q u)) := by
  rw [physicalClaims_hold_iff]
  cases out with
  | none => exact ⟨False.elim, And.left⟩
  | some out =>
      constructor
      · rintro ⟨active, _, shape, claims⟩
        exact ⟨⟨active, shape⟩, claims⟩
      · rintro ⟨⟨active, shape⟩, claims⟩
        exact ⟨active, stack.fits q, shape, claims⟩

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
      (fun fixed => false_preserving fixed _ _)
      (fun fixed => false_bounded fixed _ _ _)
      (by
        intro fixed path witness
        change _ ↔ ListLift.boundTerminalEquiv fixed (falseLabels _ _) path witness = fixed ∧ tableEndpoint stack input none
          (ListLift.boundTerminalEquiv fixed (falseLabels _ _) path witness)
        rw [ListLift.bound_terminal_holds, terminalPredicate_falseLabels]
        simp only [tableEndpoint, pooled, false_and])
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

/-- Every verifier-derived public-input claim opens a physical memory limb. -/
theorem publicInputClaims_ordinary (layout : Layout) (input : PublicInput) (r : E)
    (claim : ColumnClaim) (member : claim ∈ publicInputClaims layout input r) :
    ¬ virtualOutput claim := by
  obtain ⟨limb, _, rfl⟩ := List.mem_map.mp member
  exact id

/-- Appending public-input claims retains the old pool and adds exactly the three limb equations. -/
theorem pooled_public_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (r : E) (q : Whir.Table K M) :
    pooled stack input out (some r) q ↔ pooled stack input out none q ∧
      ∀ claim ∈ publicInputClaims layout input r, claim.Holds (stack.interpret q) layout := by
  cases out with
  | none => exact ⟨False.elim, And.left⟩
  | some out =>
    constructor
    · rintro ⟨active, fits, shape, claims⟩
      refine ⟨⟨active, fits, shape, ?_⟩, ?_⟩
      · intro claim member ordinary
        apply claims claim _ ordinary
        simpa only [columnPool, List.append_nil, List.mem_append] using Or.inl member
      · intro claim member
        apply claims claim _ (publicInputClaims_ordinary layout input r claim member)
        exact List.mem_append_right _ member
    · rintro ⟨⟨active, fits, shape, claims⟩, publicClaims⟩
      refine ⟨active, fits, shape, ?_⟩
      intro claim member ordinary
      obtain old | fresh := List.mem_append.mp member
      · apply claims claim _ ordinary
        simpa only [columnPool, List.append_nil] using old
      · exact publicClaims claim fresh

/-- A public-input escape is an affine-line escape on the same fixed physical candidate. -/
theorem public_bad_subset {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (fixed : Whir.Table K M) (r : E) :
    RoundExtractor.badChallenge (next := fun _ : E => .done)
      (ListLift.boundExtractor fixed (tree := publicInputProtocol.tree)
      (⟨tableEndpoint stack input out, fun r => publicEndpoint stack input out r⟩ :
        ListLift.Labels (Whir.Table K M) publicInputProtocol.tree)) r →
      ¬ (stack.interpret fixed).execution.PublicBoundary input ∧
        ∀ claim ∈ publicInputClaims layout input r, claim.Holds (stack.interpret fixed) layout := by
  rintro ⟨q, bad, equal, good⟩
  change Whir.Table K M at q
  change q = fixed at equal
  subst q
  change publicEndpoint stack input out r fixed at good
  obtain ⟨pool, boundary⟩ := (pooled_public_iff stack input out r fixed).mp good.1
  refine ⟨?_, boundary⟩
  intro publicKnown
  exact bad ⟨rfl, pool, publicKnown, good.2⟩

/-- The public-input certificate retains the physical stack and pays a single degree-one test. -/
def publicReduction {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) :
    Reduction publicInputProtocol (Whir.Table K M) E :=
  reduction publicInputProtocol
    ⟨tableEndpoint stack input out, fun r => publicEndpoint stack input out r⟩
    (fun path => path.1) (publicEndpoint stack input out)
    ⟨⟨$ᵗ E, overE 1⟩, fun _ => PUnit.unit⟩
    (by
      intro fixed
      refine ⟨?_, fun _ => trivial⟩
      intro r impossible
      cases impossible)
    (by
      intro fixed
      refine ⟨?_, fun _ => trivial⟩
      rw [_root_.RoundByRound.GameFamily.isBounded_iff]
      intro _ _
      exact (prEvent_mono _ _ _ (public_bad_subset stack input out fixed)).trans
        (publicInput_local_le (stack.interpret fixed) layout (stack.fits fixed) input))
    (endpoint_of_terminalPredicate _ _ _ _ (fun _ _ => Iff.rfl))

/-- Parse Annex C's typed transcript from the actual suffix messages and the externally supplied instance point. -/
def gkrTranscript (packs : ℕ) (out : TableOutput)
    (path : (gkrProtocol packs).tree.ExecutionPath) : Keccak.Gkr.Transcript E packs :=
  let history := (List.ofFn fun i => [instancePoint packs out i]) ++
    Keccak.Gkr.pathMessages (gkrSteps packs) path
  { decodeTranscript packs history with instancePoint := instancePoint packs out }

/-- The parser's externally supplied instance coordinates equal the actual prefix wires. -/
theorem gkrTranscript_decode (packs : ℕ) (out : TableOutput)
    (path : (gkrProtocol packs).tree.ExecutionPath) :
    gkrTranscript packs out path = decodeTranscript packs
      ((List.ofFn fun i => [instancePoint packs out i]) ++
        Keccak.Gkr.pathMessages (gkrSteps packs) path) := by
  apply transcript_ext
  · funext i
    change instancePoint packs out i = wireValue _ i.val 0
    symm
    apply wireValue_scalar
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact i.isLt)]
    simp only [List.getElem?_ofFn, i.isLt, dite_true, Fin.eta]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The parsed GKR transcript encodes precisely the supplied instance prefix and the actual suffix path. -/
theorem gkrTranscript_messages (packs : ℕ) (out : TableOutput)
    (path : (gkrProtocol packs).tree.ExecutionPath) :
    Keccak.Gkr.transcriptMessages (gkrTranscript packs out path) =
      (List.ofFn fun i => [instancePoint packs out i]) ++
        Keccak.Gkr.pathMessages (gkrSteps packs) path := by
  rw [gkrTranscript_decode]
  exact encode_decodeTranscript _ (instanceSuffix_widths (instancePoint packs out) path)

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
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (steps : List Keccak.Gkr.WireStep) (history : List (List E)) (current : Whir.Table K M → Prop) :
    ListLift.Labels (Whir.Table K M) (Keccak.Gkr.wireTree E steps) :=
  wirePullLabels stack.bits (pooled stack input out (some r)) (ofK g) (outputTable p out)
    steps history current

/-- The table-supplied instance prefix weakens the standalone accepting-completion predicate. -/
theorem gkr_input_from_prefix {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (q : Whir.Table K M) (pool : pooled stack input out (some r) q)
    (known : Keccak.Gkr.nextPrefixClaim (ofK g) (outputTable p out) (gkrSteps p)
      (List.ofFn fun i => [instancePoint p out i]) (stack.bits q)) :
    publicEndpoint stack input out r q := by
  refine ⟨pool, ?_⟩
  intro rest
  apply instancePrefix_identity (ofK g) (outputTable p out) (stack.bits q) (instancePoint p out) known
  intro coordinate
  simp only [initialPoint, coordinate.isLt, dite_true]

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
    (by
      intro fixed _ _
      constructor
      · apply wirePull_preserving stack.bits (pooled stack input out (some r)) (ofK g)
          (outputTable p out) fixed (gkrSteps p) (List.ofFn fun i => [instancePoint p out i])
          (Keccak.Gkr.nextPrefixClaim (ofK g) (outputTable p out) (gkrSteps p)
            (List.ofFn fun i => [instancePoint p out i])) (publicEndpoint stack input out r)
          (fun q => gkr_input_from_prefix stack input out r q)
        exact wireSuffix_preserving _ _ _ _ _ List.length_ofFn
      · apply wirePull_bounded stack.bits (pooled stack input out (some r)) (ofK g)
          (outputTable p out) fixed (gkrSteps p) (List.ofFn fun i => [instancePoint p out i])
          (Keccak.Gkr.nextPrefixClaim (ofK g) (outputTable p out) (gkrSteps p)
            (List.ofFn fun i => [instancePoint p out i])) (publicEndpoint stack input out r)
          (fun q => gkr_input_from_prefix stack input out r q)
        exact wireSuffix_bounded _ _ _ _ _ List.length_ofFn)
    (endpoint_of_terminalPredicate _ _ _ _ (by
      intro path q
      change ListLift.terminalPredicate
        (wirePullLabels stack.bits (pooled stack input out (some r)) (ofK g) (outputTable p out)
          (gkrSteps p) (List.ofFn fun i => [instancePoint p out i])
          (publicEndpoint stack input out r)) path q ↔ _
      rw [wirePull_terminalPredicate]
      have nonempty : (gkrSteps p).isEmpty = false := by
        obtain ⟨rest, first⟩ := wireSuffix_first p
        rw [gkrSteps, first]
        rfl
      rw [nonempty]
      simp only [Bool.false_eq_true, ↓reduceIte, Keccak.Gkr.finishHistory_eq]
      rw [← gkrTranscript_messages, endpointClaim_transcript]
      exact Iff.rfl))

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

/-- The lifted packed-region point is exactly the committed-middle word opening. -/
theorem wordClaim_iff {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (transcript : Keccak.Gkr.Transcript E p)
    (q : Whir.Table K M) :
    (wordClaim stack transcript).Holds (fun u => ofK (q u)) ↔
      transcript.openings.outputValue = Keccak.Gkr.mle
        (fun b : Fin (2 ^ (p + 10)) => Keccak.Gkr.laneValue (ofK g)
          (stack.bits q ⟨b.val % 2 ^ (p + 4), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
            ⟨b.val / 2 ^ (p + 4), by
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              simpa only [show p + 10 = p + 4 + 6 by omega, pow_add,
                show (2 ^ 6 : ℕ) = 64 by decide, Nat.mul_comm] using b.isLt⟩))
        (Keccak.Gkr.appendSlot transcript.instancePoint transcript.openings.outputPoint) := by
  change Whir.mle (fun u => ofK (q u))
    (stack.ring.lift (Keccak.Gkr.appendSlot transcript.instancePoint transcript.openings.outputPoint)) =
      transcript.openings.outputValue ↔ _
  rw [← stack.ring.read, stack.packed_correct]
  exact eq_comm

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

/-- Annex A's unfixed stage predicates in the common retained-label format. -/
def ringCoreLabels {n M : ℕ} (layout : RingSwitch.Layout n M) (statement : RingSwitch.Statement n) :
    (count used : ℕ) → Vector E used → Retained.Labels (Whir.Table K M) (RingSwitch.draws count).tree
  | 0, used, coefficients => fun q => ∀ k < 2 ^ (6 - used),
      RingSwitch.frobPair Finset.univ (fun i : Fin 64 => ofK (g ^ i.val))
        (fun i => RingSwitch.frobMap (RingSwitch.ringStages coefficients)
          (RingSwitch.sliceError layout statement q i)) k = 0
  | count + 1, used, coefficients =>
      ⟨fun q => ∀ k < 2 ^ (6 - used),
        RingSwitch.frobPair Finset.univ (fun i : Fin 64 => ofK (g ^ i.val))
          (fun i => RingSwitch.frobMap (RingSwitch.ringStages coefficients)
            (RingSwitch.sliceError layout statement q i)) k = 0,
        fun challenge => ringCoreLabels layout statement count (used + 1) (coefficients.push challenge)⟩

/-- Every ring label exposes the same stage equation family at its root. -/
theorem ringCore_input {n M : ℕ} (layout : RingSwitch.Layout n M)
    (statement : RingSwitch.Statement n) (count used : ℕ) (coefficients : Vector E used) :
    Retained.input (ringCoreLabels layout statement count used coefficients) = fun q =>
      ∀ k < 2 ^ (6 - used), RingSwitch.frobPair Finset.univ
        (fun i : Fin 64 => ofK (g ^ i.val))
        (fun i => RingSwitch.frobMap (RingSwitch.ringStages coefficients)
          (RingSwitch.sliceError layout statement q i)) k = 0 := by
  cases count <;> rfl

/-- Ring switching has no prover-authored moves at which knowledge could be lost. -/
theorem ringCore_preserving {n M : ℕ} (layout : RingSwitch.Layout n M) (fixed : Whir.Table K M)
    (statement : RingSwitch.Statement n) (count used : ℕ) (coefficients : Vector E used) :
    (Retained.extractor fixed (ringCoreLabels layout statement count used coefficients)).IsProverPreserving
      (RingSwitch.draws count).roles := by
  induction count generalizing used with
  | zero => trivial
  | succ count ih =>
      exact ⟨fun _ impossible => False.elim (by cases impossible),
        fun challenge => ih (used + 1) (coefficients.push challenge)⟩

/-- Common retained labels inherit each existing one-root ring-switch bound. -/
theorem ringCore_bounded {n M : ℕ} (layout : RingSwitch.Layout n M) (fixed : Whir.Table K M)
    (statement : RingSwitch.Statement n) (count used : ℕ) (coefficients : Vector E used)
    (within : count + used ≤ 6) :
    (Retained.extractor fixed (ringCoreLabels layout statement count used coefficients)).IsLocallyBounded
      (RingSwitch.draws count).roles (RingSwitch.challenges count) := by
  induction count generalizing used with
  | zero => trivial
  | succ count ih =>
      refine ⟨?_, fun challenge => ih (used + 1) (coefficients.push challenge) (by omega)⟩
      rw [_root_.RoundByRound.GameFamily.isBounded_iff]
      intro round context
      have source := RingSwitch.stageExtractor_bounded layout fixed statement (count + 1) used coefficients within
      refine (prEvent_mono _ _
        (RoundExtractor.badChallenge (RingSwitch.stageExtractor layout fixed statement (count + 1) used coefficients))
        ?_).trans ((_root_.RoundByRound.GameFamily.isBounded_iff _ _).mp source.1 round context)
      rintro challenge ⟨q, bad, good⟩
      change Whir.Table K M at q
      change q = fixed ∧ Retained.input
        (ringCoreLabels layout statement count (used + 1) (coefficients.push challenge)) q at good
      rw [ringCore_input] at good
      exact ⟨q, bad, good⟩

/-- The six stage predicates retain the earlier physical-claim frame. -/
def ringLabels {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (transcript : Keccak.Gkr.Transcript E p) (count used : ℕ) (coefficients : Vector E used) :
    ListLift.Labels (Whir.Table K M) (RingSwitch.draws count).tree :=
  pullLabels id (ringFrame stack input out r transcript)
    (ringCoreLabels stack.ring (sliceStatement transcript) count used coefficients)

/-- The six retained stage labels end at the existing weighted ring-switch claim. -/
theorem ringCore_terminal {n M : ℕ} (layout : RingSwitch.Layout n M) (fixed : Whir.Table K M)
    (statement : RingSwitch.Statement n) (path : (RingSwitch.draws 6).tree.ExecutionPath)
    (witness : ((Retained.extractor fixed (ringCoreLabels layout statement 6 0 #v[])).terminalState path).Witness) :
    ((Retained.extractor fixed (ringCoreLabels layout statement 6 0 #v[])).terminalState path).holds witness ↔
      Retained.terminalEquiv fixed (ringCoreLabels layout statement 6 0 #v[]) path witness = fixed ∧
        (RingSwitch.outputClaim layout statement (RingSwitch.coefficients 6 path)).Holds
          (fun u => ofK (Retained.terminalEquiv fixed (ringCoreLabels layout statement 6 0 #v[]) path witness u)) := by
  exact RingSwitch.terminal_iff layout fixed statement path witness

/-- The authored six-draw labels end at the exact weighted claim, on the retained carrier. -/
theorem ringCore_terminalPredicate {n M : ℕ} (layout : RingSwitch.Layout n M)
    (statement : RingSwitch.Statement n) (path : (RingSwitch.draws 6).tree.ExecutionPath)
    (q : Whir.Table K M) :
    viewedTerminalPredicate (ringCoreLabels layout statement 6 0 #v[]) path q ↔
      (RingSwitch.outputClaim layout statement (RingSwitch.coefficients 6 path)).Holds
        (fun u => ofK (q u)) := by
  let fs : Vector E 6 := #v[path.1, path.2.1, path.2.2.1, path.2.2.2.1,
    path.2.2.2.2.1, path.2.2.2.2.2.1]
  have hfs : fs = RingSwitch.coefficients 6 path := by
    apply Vector.ext
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases cases with h | h | h | h | h | h <;> subst i <;> rfl
  have endpoint := RingSwitch.stage_six_iff layout q q statement fs
  simp only [RingSwitch.stageState, RingSwitch.outputState, true_and] at endpoint
  rw [← hfs]
  exact endpoint

attribute [local irreducible] ringCoreLabels RingSwitch.frobPair RingSwitch.frobMap RingSwitch.ringStages
  RingSwitch.sliceError RingSwitch.outputClaim wordClaim physicalClaims

/-- The ring-switch terminal predicate retains the public checks and the complete opening pool. -/
theorem ring_endpoint {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (transcript : Keccak.Gkr.Transcript E p) :
    EndpointLaw (RingSwitch.draws 6) (ringLabels stack input out r transcript 6 0 #v[])
      (RingSwitch.coefficients 6) (openingEndpoint stack input out r transcript) :=
  endpoint_of_terminalPredicate (RingSwitch.draws 6)
    (ringLabels stack input out r transcript 6 0 #v[]) (RingSwitch.coefficients 6)
    (openingEndpoint stack input out r transcript) (by
      intro path q
      rw [ringLabels, terminalPredicate_pullLabels, ringCore_terminalPredicate]
      constructor
      · rintro ⟨switched, checks, word, physical⟩
        refine ⟨checks, ?_⟩
        intro claim member
        obtain equal | remaining := List.mem_cons.mp member
        · subst claim
          exact switched
        · obtain ordinary | singleton := List.mem_append.mp remaining
          · exact physical claim ordinary
          · obtain rfl := List.mem_singleton.mp singleton
            exact word
      · rintro ⟨checks, claims⟩
        refine ⟨claims _ (List.mem_cons_self), checks, ?_, ?_⟩
        · apply claims
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        · intro claim member
          apply claims
          exact List.mem_cons_of_mem _ (List.mem_append_left _ member))


/-- The ring-switch adapter uses the existing six stage maps and their errors, with all earlier physical claims framed through it. -/
def ringReduction {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput) (r : E)
    (transcript : Keccak.Gkr.Transcript E p) :
    Reduction (RingSwitch.draws 6) (Whir.Table K M) (Vector E 6) :=
  componentReduction (RingSwitch.draws 6) (ringLabels stack input out r transcript 6 0 #v[])
    (RingSwitch.coefficients 6) (openingEndpoint stack input out r transcript)
    (RingSwitch.challenges 6)
    (fun fixed => RingSwitch.certificate stack.ring fixed (sliceStatement transcript))
    (by
      intro fixed _ _
      apply And.intro
      · apply pull_preserving id (ringFrame stack input out r transcript) fixed
        exact ringCore_preserving _ _ _ _ _ _
      · apply pull_bounded id (ringFrame stack input out r transcript) fixed
        exact ringCore_bounded _ _ _ _ _ _ (by decide))
    (ring_endpoint stack input out r transcript)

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
  exact input_wirePullLabels stack.bits (pooled stack input out (some r)) (ofK g)
    (outputTable p out) steps history current

/-- GKR consumes the table's recycled-point obligation after the public-input test. -/
theorem public_gkr_seam {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput)
    (out : TableOutput) (r : E) (witness : Whir.Table K M) :
    (gkrReduction stack input out r).input witness ↔
      (publicReduction stack input out).relation r witness := by
  change ListLift.input (gkrLabels stack input out r _ _ _) witness ↔ _
  rw [input_gkrLabels]
  exact Iff.rfl

/-- GKR's word and 64 shared-point slice openings are precisely the ring-switch input and retained frame. -/
theorem gkr_ring_seam {prog : Program} {layout : Layout} {M p : ℕ}
    (stack : StackLayout prog layout M p) (input : PublicInput) (out : TableOutput)
    (r : E) (transcript : Keccak.Gkr.Transcript E p) (q : Whir.Table K M) :
    (ringReduction stack input out r transcript).input q ↔
      (gkrReduction stack input out r).relation transcript q := by
  have stages := RingSwitch.input_iff_stage_zero stack.ring q q (sliceStatement transcript)
  simp only [RingSwitch.inputState, RingSwitch.stageState, true_and] at stages
  change (ListLift.input (pullLabels id (ringFrame stack input out r transcript)
    (ringCoreLabels stack.ring (sliceStatement transcript) 6 0 #v[])) q) ↔ _
  rw [input_pullLabels, ringCore_input]
  change (∀ k < 2 ^ (6 - 0), RingSwitch.frobPair Finset.univ
    (fun i : Fin 64 => ofK (g ^ i.val))
    (fun i => RingSwitch.frobMap (RingSwitch.ringStages #v[])
      (RingSwitch.sliceError stack.ring (sliceStatement transcript) q i)) k = 0) ∧ _ ↔ _
  rw [← stages]
  change _ ↔ gkrEndpoint stack input out r transcript q
  simp only [gkrEndpoint, ringFrame, publicAccepted]
  rw [pooled_physical_iff stack input out (some r) q, wordClaim_iff]
  simp only [Keccak.Gkr.TerminalRelation]
  have slices : (∀ z, (sliceStatement transcript).values z =
      Whir.mle (stack.ring.slices q z) (sliceStatement transcript).point) ↔
      ∀ z : Fin 64, transcript.openings.slices z = Keccak.Gkr.mle
        (fun b : Fin (2 ^ (p + 10)) => ZMod.castHom (dvd_refl 2) E
          (stack.bits q ⟨b.val % 2 ^ (p + 4), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
            ⟨b.val / 2 ^ (p + 4), by
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              simpa only [show p + 10 = p + 4 + 6 by omega, pow_add,
                show (2 ^ 6 : ℕ) = 64 by decide, Nat.mul_comm] using b.isLt⟩ z))
        (sliceStatement transcript).point := by
    simp only [stack.slices_correct]
    exact Iff.rfl
  rw [slices]
  tauto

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
    ringReduction stack input endpoint.1.1.2 endpoint.1.2 endpoint.2)
    (fun endpoint => gkr_ring_seam stack input endpoint.1.1.2 endpoint.1.2 endpoint.2)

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
