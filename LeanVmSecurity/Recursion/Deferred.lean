/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Statement
public import LeanVmSecurity.Wire.Checks

/-! The compiled verifier with its one public bytecode share supplied as a hint. All
authentication, transcript, grinding, table, Keccak and WHIR checks remain explicit. -/

set_option Elab.async false
set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Recursion.Node

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security


/-- A compiled proof body together with the bytecode value used by deferred verification. -/
structure Proof (setup : NodeSetup) where
  /-- Full typed compiled messages and pruned Merkle openings. -/
  body : Compiled.ProofBody setup.base
  /-- The one scalar replacing native bytecode evaluation. -/
  bytecodeValue : E

/-- The underlying compiled proof; the auxiliary evaluation hint is not a transcript message. -/
def Proof.compiled {setup : NodeSetup} (proof : Proof setup) : Compiled.Proof setup.base :=
  ⟨PUnit.unit, proof.body⟩

set_option smartUnfolding true

/-- The emitted point consists of the low bus coordinates and the tuple fingerprint point. -/
def bytecodePoint (setup : NodeSetup) (point : List E) (alpha : Fin 4 → E) : Fin setup.variables → E :=
  fun i => if h : i.val < setup.program.logSize then point.getD i.val 0
    else alpha ⟨i.val - setup.program.logSize, by
      have bounded := i.isLt
      dsimp only [Setup.variables] at bounded
      omega⟩

/-- The Boolean interpolation basis factors into instruction and slot coordinates. -/
theorem bytecode_basis_split (setup : NodeSetup) (point : List E) (alpha : Fin 4 → E) (i : Fin (2 ^ setup.program.logSize)) (j : Fin (2 ^ 4)) :
    (∏ k : Fin setup.variables,
      eqFactor ((List.ofFn (bytecodePoint setup point alpha)).getD k.val 0)
        (bit (Algebra.cubeIndex i j).val k.val)) =
    (∏ k : Fin setup.program.logSize, eqFactor (point.getD k.val 0) (bit i.val k.val)) *
      ∏ k : Fin 4, eqFactor (alpha k) (bit j.val k.val) := by
  simp only [List.getD, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte, Option.getD_some]
  rw [Fin.prod_univ_add]
  apply congrArg₂ (fun a b : E => a * b)
  · apply Finset.prod_congr rfl
    intro k _
    simp only [bytecodePoint, Fin.val_castAdd, k.isLt, ↓reduceDIte,
      bit, Algebra.testBit_cubeIndex, ↓reduceIte]
    rfl
  · apply Finset.prod_congr rfl
    intro k _
    simp only [bytecodePoint, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right _ _),
      ↓reduceDIte, Nat.add_sub_cancel_left, bit, Algebra.testBit_cubeIndex, ↓reduceIte]

/-- Bytecode evaluation is the fingerprint of its sixteen column evaluations. -/
theorem bytecodeMle_split (setup : NodeSetup) (point : List E) (alpha : Fin 4 → E) : setup.bytecodeMle (bytecodePoint setup point alpha) =
    fingerprintE alpha (fun slot => mle setup.program.logSize
      (fun j => ofK ((Arithmetization.encodeSlots (setup.program.code
        ⟨j % 2 ^ setup.program.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).get slot)) point) := by
  unfold Setup.bytecodeMle Setup.variables mle
  rw [Algebra.sum_cube_split]
  unfold fingerprintE
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [bytecode_basis_split setup point alpha]
  simp only [Setup.bytecodeTable, Algebra.cubeIndex_mod, Algebra.cubeIndex_div,
    Nat.mod_eq_of_lt (show j.val < 16 from j.isLt), Nat.mod_eq_of_lt i.isLt]
  exact (mul_assoc _ _ _).symm

/-- Splitting the bytecode cube gives the fingerprint of its eleven public instruction columns. -/
theorem bytecodeMle_fingerprint (setup : NodeSetup) (point : List E) (alpha : Fin 4 → E) :
    setup.bytecodeMle (bytecodePoint setup point alpha) =
      fingerprintE alpha (fun i => if h : 3 ≤ i.val ∧ i.val < 14 then
        mle setup.program.logSize (fun j => ofK ((Arithmetization.entry (setup.program.code
          ⟨j % 2 ^ setup.program.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).get
            ⟨i.val - 3, by omega⟩)) point else 0) := by
  have slots (instruction : Instr) (slot : Fin 16) :
      (Arithmetization.encodeSlots instruction).get slot =
      if h : 3 ≤ slot.val ∧ slot.val < 14 then
        (Arithmetization.entry instruction).get ⟨slot.val - 3, by omega⟩ else 0 := by
    fin_cases slot <;> rfl
  refine (bytecodeMle_split setup point alpha).trans ?_
  apply congrArg (fingerprintE alpha)
  funext slot
  by_cases h : 3 ≤ slot.val ∧ slot.val < 14
  · simp only [slots, dite_eq_left h]
  · simp only [slots, dite_eq_right h, mle_const]
    exact map_zero (algebraMap K E)

/-- Bytecode boundary leaf: the public three-coordinate fingerprint plus the supplied share. -/
def deferredBoundary (setup : NodeSetup) (alpha : Fin 4 → E) (beta : E)
    (values : BoundaryValues) (source : Source) (point : List E) (bytecodeValue : E) : E :=
  match source with
  | .bytecode push => beta - (fingerprintE alpha (fun i =>
      if i.val = 0 then ofK (gpow 2)
      else if i.val = 1 then Bus.indexColumn setup.program.logSize point
      else if i.val = 2 then if push then 1 else values .bytecodeFinalize else 0) + bytecodeValue)
  | _ => Bus.boundaryLeaf setup.program setup.base.layout alpha beta values source point

/-- Truncating the bus point to its instruction coordinates preserves the emitted point. -/
theorem bytecodePoint_take (setup : NodeSetup) (point : List E) (alpha : Fin 4 → E) :
    bytecodePoint setup (point.take setup.program.logSize) alpha =
      bytecodePoint setup point alpha := by
  funext i
  unfold bytecodePoint
  split_ifs with h
  · simp only [List.getD, List.getElem?_take_of_lt h]
  · rfl

/-- A true bytecode share restores the original boundary fingerprint. -/
theorem deferredBoundary_eq (setup : NodeSetup) (alpha : Fin 4 → E) (beta : E)
    (values : BoundaryValues) (push : Bool) (point : List E) :
    deferredBoundary setup alpha beta values (.bytecode push) point
      (setup.bytecodeMle (bytecodePoint setup point alpha)) =
      Bus.boundaryLeaf setup.program setup.base.layout alpha beta values (.bytecode push) point := by
  rw [deferredBoundary, bytecodeMle_fingerprint, Bus.boundaryLeaf]
  apply congrArg (fun x : E => beta - x)
  unfold fingerprintE
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul]
  apply congrArg (fun x : E => x * ∏ k : Fin 4, eqFactor (alpha k) (bit i.val k.val))
  dsimp only
  split_ifs <;> first | omega | simp only [add_zero, zero_add]

/-- The public part of a bus side with the shared bytecode evaluation deferred. -/
def deferredPublicPart (setup : NodeSetup) (alpha : Fin 4 → E) (beta : E)
    (point : List E) (values : BoundaryValues) (side : Fin 3) (bytecodeValue : E) : E :=
  let blocks := sortedSources setup.base.layout setup.program side
  Bus.sumBlocks setup.program setup.base.layout point (fun source =>
    deferredBoundary setup alpha beta values source
      (point.take (source.height setup.base.layout setup.program)) bytecodeValue +
    Bus.paddingCorrection setup.base.layout alpha beta source
      (point.take (source.height setup.base.layout setup.program))) blocks 0 +
    (1 - Bus.sumBlocks setup.program setup.base.layout point (fun _ => 1) blocks 0)

/-- A true emitted share restores every selector-weighted public bus contribution. -/
theorem deferredPublicPart_eq (setup : NodeSetup) (alpha : Fin 4 → E) (beta : E)
    (point : List E) (values : BoundaryValues) (side : Fin 3) :
    deferredPublicPart setup alpha beta point values side
      (setup.bytecodeMle (bytecodePoint setup point alpha)) =
      Bus.publicPart setup.program setup.base.layout alpha beta point values side := by
  have boundary (source : Source) :
      deferredBoundary setup alpha beta values source
        (point.take (source.height setup.base.layout setup.program))
        (setup.bytecodeMle (bytecodePoint setup point alpha)) =
      Bus.boundaryLeaf setup.program setup.base.layout alpha beta values source
        (point.take (source.height setup.base.layout setup.program)) := by
    cases source with
    | bytecode push =>
        simpa only [Source.height, bytecodePoint_take] using
          deferredBoundary_eq setup alpha beta values push (point.take setup.program.logSize)
    | state _ | memory _ | table _ _ | count _ _ => rfl
  unfold deferredPublicPart Bus.publicPart
  simp only [boundary]

set_option smartUnfolding false

/-- Parse the grand-product portion once, independently of the deferred bytecode value. -/
def busResult (setup : NodeSetup)
    (path : (Bus.protocol setup.program setup.base.layout).tree.ExecutionPath) :
    Option (GrandProduct.Claim × Bool × Bus.terminalProtocol.tree.ExecutionPath) :=
  let roots := path.2.1
  GrandProduct.result Bus.terminalProtocol
    (GrandProduct.layers (setup.base.layout.busDepth setup.program)) 0
    ⟨[], ![roots.1, roots.1, roots.2]⟩ (decide (roots.2 ≠ 0)) path.2.2

/-- Bus endpoint parser using the emitted bytecode value, including every rejection branch. -/
def deferredBus (setup : NodeSetup) (bytecodeValue : E)
    (path : (Bus.protocol setup.program setup.base.layout).tree.ExecutionPath) : Option Bus.Output :=
  (busResult setup path).map fun (claim, active, terminal) =>
    ⟨path.1.1, path.1.2, claim.point, fun side => claim.values side -
      deferredPublicPart setup path.1.1 path.1.2 claim.point terminal.1 side bytecodeValue,
      terminal.1, active⟩

/-- The bus's exported bytecode point is independent of the supplied value. -/
theorem deferredBus_point (setup : NodeSetup) (value : E)
    (path : (Bus.protocol setup.program setup.base.layout).tree.ExecutionPath) :
    (deferredBus setup value path).map (fun bus => bytecodePoint setup bus.point bus.alpha) =
      (deferredBus setup 0 path).map (fun bus => bytecodePoint setup bus.point bus.alpha) := by
  simp only [deferredBus, Option.map_map, Function.comp_def]

/-- Replacing a true hint restores the entire original bus output, including rejection. -/
theorem deferredBus_eq (setup : NodeSetup) (value : E)
    (path : (Bus.protocol setup.program setup.base.layout).tree.ExecutionPath)
    (truth : ∀ point,
      (deferredBus setup 0 path).map (fun bus => bytecodePoint setup bus.point bus.alpha) =
        some point → setup.bytecodeMle point = value) :
    deferredBus setup value path = Bus.outputClaim setup.program setup.base.layout path := by
  change (busResult setup path).map _ = (busResult setup path).bind _
  cases parsed : busResult setup path with
  | none => rfl
  | some result =>
      rcases result with ⟨claim, active, terminal⟩
      have hint := truth (bytecodePoint setup claim.point path.1.1) (by
        simp only [deferredBus, parsed, Option.map_some])
      simp only [Option.map_some, Option.bind_some, ← hint, Bus.output, deferredPublicPart_eq]
      rfl

set_option smartUnfolding false

/-- Replay the complete outer parser with the deferred bus endpoint fed to the table parser. -/
def deferredOuter (setup : NodeSetup) (bytecodeValue : E)
    (path : (Compose.outerProtocol setup.program setup.base.layout setup.packs).tree.ExecutionPath) :
    Compose.OuterOutput setup.packs :=
  let busProtocol := Bus.protocol setup.program setup.base.layout
  let tableProtocol := TableSumcheck.protocol setup.base.layout
  let busTable := Compose.appendProtocol busProtocol tableProtocol
  let withPublic := Compose.appendProtocol busTable Compose.publicInputProtocol
  let withGkr := Compose.appendProtocol withPublic (Compose.gkrProtocol setup.packs)
  let ring := Compose.splitPath withGkr (RingSwitch.draws 6) path
  let gkr := Compose.splitPath withPublic (Compose.gkrProtocol setup.packs) ring.1
  let publicInput := Compose.splitPath busTable Compose.publicInputProtocol gkr.1
  let table := Compose.splitPath busProtocol tableProtocol publicInput.1
  let bus := deferredBus setup bytecodeValue table.1
  let output := bus.bind fun bus => TableSumcheck.outputClaim setup.program setup.base.layout bus table.2
  let r := publicInput.2.1
  let transcript := Compose.gkrTranscript setup.packs output gkr.2
  ((((bus, output), r), transcript), RingSwitch.coefficients 6 ring.2)

/-- The verifier's original path reconstructed from its own supplied opening rows. -/
def openedPath (setup : NodeSetup) (proof : Proof setup) :=
  (Compiled.presentation setup.base).openedPath Commit.hash proof.body.1 proof.body.2

/-- The bus path is read from the same outer path used by every later verifier check. -/
def outerBusPath (setup : NodeSetup)
    (path : (Compose.outerProtocol setup.program setup.base.layout setup.packs).tree.ExecutionPath) :=
  let busProtocol := Bus.protocol setup.program setup.base.layout
  let tableProtocol := TableSumcheck.protocol setup.base.layout
  let busTable := Compose.appendProtocol busProtocol tableProtocol
  let withPublic := Compose.appendProtocol busTable Compose.publicInputProtocol
  let withGkr := Compose.appendProtocol withPublic (Compose.gkrProtocol setup.packs)
  let ring := Compose.splitPath withGkr (RingSwitch.draws 6) path
  let gkr := Compose.splitPath withPublic (Compose.gkrProtocol setup.packs) ring.1
  let publicInput := Compose.splitPath busTable Compose.publicInputProtocol gkr.1
  (Compose.splitPath busProtocol tableProtocol publicInput.1).1

/-- The emitted point depends only on the wire body, independently of the evaluation hint. -/
def emittedPoint (setup : NodeSetup) (body : Compiled.ProofBody setup.base) :
    Option (Fin setup.variables → E) :=
  let path := (Compiled.presentation setup.base).openedPath Commit.hash body.1 body.2
  let parts := Compose.executionParts setup.base path
  (deferredBus setup 0 (outerBusPath setup parts.1)).map fun bus =>
    bytecodePoint setup bus.point bus.alpha

/-- The emitted claim uses the wire-determined point and the supplied scalar value. -/
def emittedClaim (setup : NodeSetup) (proof : Proof setup) : Option (Claim setup) :=
  (emittedPoint setup proof.body).map fun point => ⟨point, proof.bytecodeValue⟩

/-- A true emitted value restores every downstream outer endpoint and opening claim. -/
theorem deferredOuter_eq (setup : NodeSetup) (input : PublicInput) (value : E)
    (path : (Compose.outerProtocol setup.program setup.base.layout setup.packs).tree.ExecutionPath)
    (truth : ∀ point,
      (deferredBus setup 0 (outerBusPath setup path)).map
        (fun bus => bytecodePoint setup bus.point bus.alpha) = some point →
      setup.bytecodeMle point = value) :
    deferredOuter setup value path = (Compose.outerReduction setup.base.stack input).output path := by
  have bus := deferredBus_eq setup value (outerBusPath setup path) truth
  unfold deferredOuter
  dsimp only
  unfold outerBusPath at bus
  dsimp only at bus
  erw [bus]
  have tableOutput (endpoint : Option Bus.Output)
      (tablePath : (TableSumcheck.protocol setup.base.layout).tree.ExecutionPath) :
      (Compose.tableReduction setup.base.stack input endpoint).output tablePath =
        endpoint.bind (fun output => TableSumcheck.outputClaim setup.program setup.base.layout output tablePath) := by
    cases endpoint <;> rfl
  dsimp only [Compose.outerReduction, Compose.Reduction.then]
  simp only [tableOutput]
  rfl

/-- The duplex state seeded by the statement's own IV and public input. -/
def initialState (setup : NodeSetup) (statement : Statement setup) : Transcript.State :=
  Transcript.seedDigests statement.iv (Compiled.publicInputDigest statement.publicInput)

/-- At the deployment's IV, the statement's seed is the compiled verifier's seed. -/
theorem initialState_pinned (setup : NodeSetup) (statement : Statement setup)
    (pinned : statement.iv = Transcript.programIV setup.bytecode) :
    initialState setup statement = Compiled.initialState setup.bytecode statement.publicInput := by
  rw [initialState, pinned]
  rfl

/-- Every compiled public and authenticated opening check, using the substituted outer endpoint
and the transcript seeded by the statement's IV. -/
def deferredChecks (setup : NodeSetup) (statement : Statement setup) (proof : Proof setup) : Prop :=
  let parts := Compose.executionParts setup.base (openedPath setup proof)
  let out := deferredOuter setup proof.bytecodeValue parts.1
  let params := setup.params statement.publicInput
  CorrelationIntractable.Consistent
    (StandardBcs.compiledCoin Commit.Digest (Compiled.coin setup.base))
    (StateRestoration.Table.fibre
      (Compiled.challengeTableFrom params (initialState setup statement)) PUnit.unit)
    proof.body.1 ∧
  Compose.publicAccepted params.stack out.1.1.1.2 out.1.2 ∧
  Whir.accepts (algebraMap K E) params.schedule (Whir.mapMasked ofK (openedPath setup proof).1)
    (out.claims params.stack statement.publicInput) parts.2 = true ∧
  proof.body.2.map Compiled.OpeningBatch.queries = Compiled.whirQueries params.schedule parts.2 ∧
  proof.body.2.length = (Compiled.trees setup.base proof.compiled).length ∧
  (∀ tree ∈ Compiled.trees setup.base proof.compiled, tree.accepts Commit.hash) ∧
  (Compiled.presentation setup.base).grindingChecks proof.body.1 (initialState setup statement)

/-- Deferred verification decides only finite transcript, field, and authentication checks. -/
def deferredChecksDecidable (setup : NodeSetup) (statement : Statement setup) (proof : Proof setup) :
    Decidable (deferredChecks setup statement proof) := by
  let params := setup.params statement.publicInput
  let parts := Compose.executionParts setup.base (openedPath setup proof)
  let out := deferredOuter setup proof.bytecodeValue parts.1
  letI : Decidable (Compose.publicAccepted params.stack out.1.1.1.2 out.1.2) :=
    Wire.publicDecidable setup.program params.layout out.1.1.1.2 out.1.2
  letI : Decidable (CorrelationIntractable.Consistent
      (StandardBcs.compiledCoin Commit.Digest (Compiled.coin setup.base))
      (StateRestoration.Table.fibre
        (Compiled.challengeTableFrom params (initialState setup statement)) PUnit.unit)
      proof.body.1) :=
    Wire.consistentDecidable (Compiled.presentation setup.base)
      (StateRestoration.Table.fibre
        (Compiled.challengeTableFrom params (initialState setup statement)) PUnit.unit)
      proof.body.1
  letI : Decidable ((Compiled.presentation setup.base).grindingChecks proof.body.1
      (initialState setup statement)) :=
    decidable_of_iff (Wire.grindingCheck (Compiled.presentation setup.base)
      (Wire.readers (Wire.setupData setup.base)) proof.body.1
      (initialState setup statement) = true)
      (Wire.grindingCheck_iff _ _ _ _)
  unfold deferredChecks
  dsimp only
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
    (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_
      (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)))))
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  · unfold Compiled.TreeOpening.accepts
    infer_instance
  · infer_instance

/-- Deferred verification emits one exact claim and performs no evaluation of the bytecode MLE. -/
def verifyDeferred (setup : NodeSetup) (statement : Statement setup) (proof : Proof setup) :
    Option (Claim setup) :=
  @ite _ (deferredChecks setup statement proof) (deferredChecksDecidable setup statement proof)
    (emittedClaim setup proof) none

/-- Public acceptance requires successful bus parsing; its point is wire-determined. -/
theorem emittedPoint_exists (setup : NodeSetup) (statement : Statement setup) (proof : Proof setup)
    (checked : deferredChecks setup statement proof) : ∃ point, emittedPoint setup proof.body = some point := by
  have publicCheck := checked.2.1
  let parts := Compose.executionParts setup.base (openedPath setup proof)
  cases bus : deferredBus setup proof.bytecodeValue (outerBusPath setup parts.1) with
  | none =>
      have reject : (deferredOuter setup proof.bytecodeValue parts.1).1.1.1.2 = none := by
        change (deferredBus setup proof.bytecodeValue (outerBusPath setup parts.1)).bind _ = none
        rw [bus]
        rfl
      change Compose.publicAccepted _ (deferredOuter setup proof.bytecodeValue parts.1).1.1.1.2 _ at publicCheck
      unfold Compose.publicAccepted at publicCheck
      erw [reject] at publicCheck
      exact publicCheck.1.elim
  | some output =>
      refine ⟨bytecodePoint setup output.point output.alpha, ?_⟩
      change (deferredBus setup 0 (outerBusPath setup parts.1)).map _ = _
      rw [← deferredBus_point setup proof.bytecodeValue, bus]
      rfl

/-- With an honest emitted value, deferred checks are exactly full compiled verification. -/
theorem deferredChecks_iff (setup : NodeSetup) (statement : Statement setup) (proof : Proof setup)
    (pinned : statement.iv = Transcript.programIV setup.bytecode)
    (truth : ∀ point, emittedPoint setup proof.body = some point →
      setup.bytecodeMle point = proof.bytecodeValue) :
    deferredChecks setup statement proof ↔
      Compiled.verify (setup.params statement.publicInput) setup.bytecode proof.compiled := by
  have outer := deferredOuter_eq setup statement.publicInput proof.bytecodeValue
    (Compose.executionParts setup.base (openedPath setup proof)).1 truth
  unfold deferredChecks
  rw [initialState_pinned setup statement pinned]
  unfold Compiled.verify StandardBcs.verify Compiled.accept
    Compiled.openingAccept Compose.Accepts
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ (_ ∧ _ ∧ _ ∧ _) ∧ _ ∧ _)
  erw [outer]
  constructor
  · rintro ⟨consistent, publicOk, whir, queries, length, trees, grinding⟩
    exact ⟨consistent, ⟨⟨publicOk, whir⟩, queries, length, trees⟩, grinding, setup.bytecode_eq_programBytes⟩
  · rintro ⟨consistent, ⟨⟨publicOk, whir⟩, queries, length, trees⟩, grinding, _⟩
    exact ⟨consistent, publicOk, whir, queries, length, trees, grinding⟩

/-- For a hinted proof, full compiled acceptance is deferred acceptance plus truth of that hint.
An arbitrary auxiliary hint cannot be ignored on the right side of this equivalence. -/
theorem verifyDeferred_iff (setup : NodeSetup) (statement : Statement setup) (proof : Proof setup)
    (pinned : statement.iv = Transcript.programIV setup.bytecode) :
    (Compiled.verify (setup.params statement.publicInput) setup.bytecode proof.compiled ∧
      ∃ claim, emittedClaim setup proof = some claim ∧ claim.True) ↔
    ∃ claim, verifyDeferred setup statement proof = some claim ∧ claim.True := by
  classical
  constructor
  · rintro ⟨accepted, claim, emitted, truth⟩
    have pointTruth : ∀ point, emittedPoint setup proof.body = some point →
        setup.bytecodeMle point = proof.bytecodeValue := by
      intro point hp
      have eq := emitted
      simp only [emittedClaim, hp, Option.map_some, Option.some.injEq] at eq
      cases eq
      exact truth
    have checked := (deferredChecks_iff setup statement proof pinned pointTruth).mpr accepted
    exact ⟨claim, by simp only [verifyDeferred, ite_eq_left checked]; exact emitted, truth⟩
  · rintro ⟨claim, checked, truth⟩
    have checks : deferredChecks setup statement proof := by
      by_contra h
      simp only [verifyDeferred, ite_eq_right h] at checked
      cases checked
    have emitted : emittedClaim setup proof = some claim := by
      simpa only [verifyDeferred, ite_eq_left checks] using checked
    have pointTruth : ∀ point, emittedPoint setup proof.body = some point →
        setup.bytecodeMle point = proof.bytecodeValue := by
      intro point hp
      have eq := emitted
      simp only [emittedClaim, hp, Option.map_some, Option.some.injEq] at eq
      cases eq
      exact truth
    exact ⟨(deferredChecks_iff setup statement proof pinned pointTruth).mp checks, claim, emitted, truth⟩


/-- Every full compiled proof admits the honest bytecode hint; the hint is not part of its wire body. -/
theorem verify_iff_exists_hint (setup : NodeSetup) (statement : Statement setup)
    (pinned : statement.iv = Transcript.programIV setup.bytecode)
    (body : Compiled.ProofBody setup.base) :
    Compiled.verify (setup.params statement.publicInput) setup.bytecode ⟨PUnit.unit, body⟩ ↔
      ∃ value claim, verifyDeferred setup statement ⟨body, value⟩ = some claim ∧ claim.True := by
  classical
  constructor
  · intro accepted
    let value := match emittedPoint setup body with
      | none => 0
      | some point => setup.bytecodeMle point
    have truth : ∀ point, emittedPoint setup body = some point → setup.bytecodeMle point = value := by
      intro point hp
      simp only [value, hp]
    have checked := (deferredChecks_iff setup statement ⟨body, value⟩ pinned truth).mpr accepted
    obtain ⟨point, hp⟩ := emittedPoint_exists setup statement ⟨body, value⟩ checked
    refine ⟨value, ⟨point, value⟩, ?_, truth point hp⟩
    simp only [verifyDeferred, ite_eq_left checked, emittedClaim, hp, Option.map_some]
  · rintro ⟨value, claim, checked, truth⟩
    exact ((verifyDeferred_iff setup statement ⟨body, value⟩ pinned).mpr ⟨claim, checked, truth⟩).1


/-- Native verification supplies the actual evaluation at the root's emitted point. The proof
body is unchanged; malformed point parsing has no accepting execution. -/
def nativeProof (setup : NodeSetup) (proof : Proof setup) : Proof setup :=
  ⟨proof.body, match emittedPoint setup proof.body with
    | none => 0
    | some point => setup.bytecodeMle point⟩

/-- Final acceptance runs the original compiled verifier and discharges the separate carried
claim. The auxiliary hint is ignored here because the native verifier computes the bytecode value. -/
def rootAccepted (setup : NodeSetup) (statement : Statement setup) (proof : Proof setup) : Prop :=
  Compiled.verify (setup.params statement.publicInput) setup.bytecode proof.compiled ∧ statement.carried.True

end LeanVmSecurity.Recursion.Node

@[expose] public section
namespace LeanVmSecurity.Recursion
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A proof carries its own checked announcement and correspondingly typed transcript body. -/
structure Proof (setup : Setup) where
  /-- The production configuration parsed from this proof's setup scalars. -/
  announcement : Compiled.CheckedAnnouncement setup.program
  /-- Transcript and deferred hint at the announced dimensions. -/
  data : Node.Proof (setup.node announcement)

/-- The compiled path and authentication data at this proof's announced dimensions. -/
def Proof.body {setup : Setup} (proof : Proof setup) := proof.data.body

/-- The proof-local scalar replacing native bytecode evaluation. -/
def Proof.bytecodeValue {setup : Setup} (proof : Proof setup) : E := proof.data.bytecodeValue

/-- The configuration used to verify and extract this particular proof. -/
def Proof.node {setup : Setup} (proof : Proof setup) := setup.node proof.announcement

/-- The local deferred parser operates at this proof's own configuration. -/
def Proof.local {setup : Setup} (proof : Proof setup) : Node.Proof proof.node :=
  proof.data

/-- The underlying compiled proof has this proof's announced shape. -/
def Proof.compiled {setup : Setup} (proof : Proof setup) : Compiled.Proof proof.node.base :=
  ⟨PUnit.unit, proof.body⟩

/-- The emitted point is read using this proof's layout and folding dimensions. -/
def emittedPoint (setup : Setup) (proof : Proof setup) : Option (Fin setup.variables → E) :=
  Node.emittedPoint proof.node proof.body

/-- The emitted claim retains the proof-local bytecode hint. -/
def emittedClaim (setup : Setup) (proof : Proof setup) : Option (Claim setup) :=
  (emittedPoint setup proof).map fun point => ⟨point, proof.bytecodeValue⟩

/-- The statement announcement must agree with the setup used to parse the proof body. -/
def deferredChecks (setup : Setup) (statement : Statement setup) (proof : Proof setup) : Prop :=
  statement.announcement = proof.announcement.val ∧ Node.deferredChecks proof.node statement proof.local

/-- Check the child's own announcement and run its own deferred verifier at its own IV. -/
def verifyDeferred (setup : Setup) (statement : Statement setup) (proof : Proof setup) : Option (Claim setup) :=
  if statement.announcement = proof.announcement.val then
    Node.verifyDeferred proof.node statement proof.local
  else none

/-- At the deployment's IV, full verification with the correct announcement is deferred
verification with a true hint. -/
theorem verifyDeferred_iff (setup : Setup) (statement : Statement setup) (proof : Proof setup)
    (pinned : statement.iv = Transcript.programIV setup.bytecode) :
    (statement.announcement = proof.announcement.val ∧
      Compiled.verify (proof.node.params statement.publicInput) setup.bytecode proof.compiled ∧
      ∃ claim, emittedClaim setup proof = some claim ∧ claim.True) ↔
    ∃ claim, verifyDeferred setup statement proof = some claim ∧ claim.True := by
  constructor
  · rintro ⟨same, verified, claim, emitted, truth⟩
    obtain ⟨result, checked, resultTrue⟩ :=
      (Node.verifyDeferred_iff proof.node statement proof.local pinned).mp ⟨verified, claim, emitted, truth⟩
    refine ⟨result, ?_, resultTrue⟩
    unfold verifyDeferred
    rw [ite_eq_left same]
    exact checked
  · rintro ⟨claim, checked, truth⟩
    have same : statement.announcement = proof.announcement.val := by
      by_contra different
      simp only [verifyDeferred, different, ↓reduceIte] at checked
      cases checked
    have deferred := (Node.verifyDeferred_iff proof.node statement proof.local pinned).mpr
      ⟨claim, by simpa only [verifyDeferred, same, ↓reduceIte] using checked, truth⟩
    exact ⟨same, deferred⟩

/-- Native verification evaluates the emitted point while preserving the announced body. -/
def nativeProof (setup : Setup) (proof : Proof setup) : Proof setup :=
  ⟨proof.announcement, ⟨proof.body, match emittedPoint setup proof with
    | none => 0
    | some point => setup.bytecodeMle point⟩⟩

/-- Root acceptance binds the statement's announcement to this proof's production configuration. -/
def rootAccepted (setup : Setup) (statement : Statement setup) (proof : Proof setup) : Prop :=
  statement.announcement = proof.announcement.val ∧
    Compiled.verify (proof.node.params statement.publicInput) setup.bytecode proof.compiled ∧
      statement.carried.True ∧ statement.iv = Transcript.programIV setup.bytecode

end LeanVmSecurity.Recursion
