/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Statement

/-! The compiled verifier with its one public bytecode share supplied as a hint. All
authentication, transcript, grinding, table, Keccak and WHIR checks remain explicit. -/

set_option Elab.async false
set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Recursion

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security

noncomputable section

/-- A compiled proof body together with the bytecode value used by deferred verification. -/
structure Proof (setup : Setup) where
  /-- Full typed compiled messages and pruned Merkle openings. -/
  body : Compiled.ProofBody setup.base
  /-- The one scalar replacing native bytecode evaluation. -/
  bytecodeValue : E

/-- The underlying compiled proof; the auxiliary evaluation hint is not a transcript message. -/
def Proof.compiled {setup : Setup} (proof : Proof setup) : Compiled.Proof setup.base :=
  ⟨PUnit.unit, proof.body⟩

/-- Bytecode boundary leaf: the public three-coordinate fingerprint plus the supplied share. -/
def deferredBoundary (setup : Setup) (alpha : Fin 4 → E) (beta : E)
    (values : BoundaryValues) (source : Source) (point : List E) (bytecodeValue : E) : E :=
  match source with
  | .bytecode push => beta - (fingerprintE alpha (fun i =>
      if i.val = 0 then ofK (gpow 2)
      else if i.val = 1 then Bus.indexColumn setup.program.logSize point
      else if i.val = 2 then if push then 1 else values .bytecodeFinalize else 0) + bytecodeValue)
  | _ => Bus.boundaryLeaf setup.program setup.base.layout alpha beta values source point

/-- The public part of a bus side with the shared bytecode evaluation deferred. -/
def deferredPublicPart (setup : Setup) (alpha : Fin 4 → E) (beta : E)
    (point : List E) (values : BoundaryValues) (side : Fin 3) (bytecodeValue : E) : E :=
  let blocks := sortedSources setup.base.layout setup.program side
  Bus.sumBlocks setup.program setup.base.layout point (fun source =>
    deferredBoundary setup alpha beta values source
      (point.take (source.height setup.base.layout setup.program)) bytecodeValue +
    Bus.paddingCorrection setup.base.layout alpha beta source
      (point.take (source.height setup.base.layout setup.program))) blocks 0 +
    (1 - Bus.sumBlocks setup.program setup.base.layout point (fun _ => 1) blocks 0)

/-- Bus endpoint parser using the emitted bytecode value, including every rejection branch. -/
def deferredBus (setup : Setup) (bytecodeValue : E)
    (path : (Bus.protocol setup.program setup.base.layout).tree.ExecutionPath) : Option Bus.Output := do
  let alpha := path.1.1
  let beta := path.1.2
  let roots := path.2.1
  let (claim, active, terminal) ← GrandProduct.result Bus.terminalProtocol
    (GrandProduct.layers (setup.base.layout.busDepth setup.program)) 0
    ⟨[], ![roots.1, roots.1, roots.2]⟩ (decide (roots.2 ≠ 0)) path.2.2
  return ⟨alpha, beta, claim.point, fun side => claim.values side -
    deferredPublicPart setup alpha beta claim.point terminal.1 side bytecodeValue,
    terminal.1, active⟩

/-- Replay the complete outer parser with the deferred bus endpoint fed to the table parser. -/
def deferredOuter (setup : Setup) (bytecodeValue : E)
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
def openedPath (setup : Setup) (proof : Proof setup) :=
  (Compiled.presentation setup.base).openedPath proof.body.1 proof.body.2

/-- The bytecode point raised by verification: low bus coordinates followed by alpha. -/
def emittedClaim (setup : Setup) (proof : Proof setup) : Option (Claim setup) := do
  let parts := Compose.executionParts setup.base (openedPath setup proof)
  let out := deferredOuter setup proof.bytecodeValue parts.1
  let bus ← out.1.1.1.1
  if bus.point.length < setup.program.logSize then none else
    some ⟨fun i => if h : i.val < setup.program.logSize then bus.point.getD i.val 0
      else bus.alpha ⟨i.val - setup.program.logSize, by
        have bounded := i.isLt
        dsimp only [Setup.variables] at bounded
        omega⟩,
      proof.bytecodeValue⟩

/-- Every compiled public and authenticated opening check, using the substituted outer endpoint. -/
def deferredChecks (setup : Setup) (statement : Statement setup) (proof : Proof setup) : Prop :=
  let parts := Compose.executionParts setup.base (openedPath setup proof)
  let out := deferredOuter setup proof.bytecodeValue parts.1
  let params := setup.params statement.publicInput
  CorrelationIntractable.Consistent
    (StandardBcs.compiledCoin Commit.Digest (Compiled.coin setup.base))
    (StateRestoration.Table.fibre (Compiled.challengeTable params setup.bytecode) PUnit.unit)
    proof.body.1 ∧
  Compose.publicAccepted params.stack out.1.1.1.2 out.1.2 ∧
  Whir.accepts (algebraMap K E) params.schedule (fun x u => ofK ((openedPath setup proof).1 x u))
    (out.claims params.stack statement.publicInput) parts.2 = true ∧
  proof.body.2.map Compiled.OpeningBatch.queries = Compiled.whirQueries params.schedule parts.2 ∧
  proof.body.2.length = (Compiled.trees setup.base proof.compiled).length ∧
  (∀ tree ∈ Compiled.trees setup.base proof.compiled, tree.accepts) ∧
  (Compiled.presentation setup.base).grindingChecks proof.body.1
    (Compiled.initialState setup.bytecode statement.publicInput)

/-- Deferred verification emits one exact claim and performs no evaluation of the bytecode MLE. -/
def verifyDeferred (setup : Setup) (statement : Statement setup) (proof : Proof setup) :
    Option (Claim setup) := by
  classical
  exact if deferredChecks setup statement proof then emittedClaim setup proof else none

/-- For a hinted proof, full compiled acceptance is deferred acceptance plus truth of that hint.
An arbitrary auxiliary hint cannot be ignored on the right side of this equivalence. -/
theorem verifyDeferred_iff (setup : Setup) (statement : Statement setup) (proof : Proof setup) :
    (Compiled.verify (setup.params statement.publicInput) setup.bytecode proof.compiled ∧
      ∃ claim, emittedClaim setup proof = some claim ∧ claim.True) ↔
    ∃ claim, verifyDeferred setup statement proof = some claim ∧ claim.True := by
  sorry

/-- Every full compiled proof admits the honest bytecode hint; the hint is not part of its wire body. -/
theorem verify_iff_exists_hint (setup : Setup) (statement : Statement setup)
    (body : Compiled.ProofBody setup.base) :
    Compiled.verify (setup.params statement.publicInput) setup.bytecode ⟨PUnit.unit, body⟩ ↔
      ∃ value claim, verifyDeferred setup statement ⟨body, value⟩ = some claim ∧ claim.True := by
  sorry

/-- Native verification supplies the actual evaluation at the root's emitted point. The proof
body is unchanged; malformed point parsing has no accepting execution. -/
def nativeProof (setup : Setup) (proof : Proof setup) : Proof setup :=
  ⟨proof.body, match emittedClaim setup proof with
    | none => 0
    | some claim => setup.bytecodeMle claim.point⟩

/-- Final acceptance runs the original compiled verifier and discharges the separate carried
claim. The auxiliary hint is ignored here because the native verifier computes the bytecode value. -/
def rootAccepted (setup : Setup) (statement : Statement setup) (proof : Proof setup) : Prop :=
  Compiled.verify (setup.params statement.publicInput) setup.bytecode proof.compiled ∧ statement.carried.True

end
end LeanVmSecurity.Recursion
