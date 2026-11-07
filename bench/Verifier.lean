/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.FastVerifier
meta import Mathlib.Tactic.DSimpPercent

set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Counter-marked native byte-verifier workload on the pinned production fixture. -/

open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Wire LeanVmSecurity.Compiled
open LeanVmSecurityTests LeanVmSecurityTests.Wire

/-- Acknowledged FIFO marks keep counters at exact phase boundaries. -/
structure Marks where
  /-- Control stream read by the measurement harness. -/
  ctl : IO.FS.Handle
  /-- Acknowledgements from the measurement harness. -/
  ack : IO.FS.Handle

/-- Connect to the measurement harness's FIFO pair. -/
def Marks.open (dir : System.FilePath) : IO Marks := do
  let ctl ← IO.FS.Handle.mk (dir / "ctl") .write
  let ack ← IO.FS.Handle.mk (dir / "ack") .read
  return ⟨ctl, ack⟩

/-- Wait until the harness has read both counters. -/
def Marks.send (m : Marks) (msg : String) : IO Unit := do
  m.ctl.putStrLn msg
  m.ctl.flush
  let _ ← m.ack.getLine

/-- Evaluate and retain a result between acknowledged counter marks. -/
def Marks.phase {α : Type} (m : Marks) (label : String) (f : Unit → α) : IO α := do
  m.send "begin"
  let result ← IO.lazyPure f
  m.send s!"end {label}"
  return result

/-- Fail a workload when the expected production decision changes. -/
def requireTrue (label : String) (result : Bool) : IO Unit := do
  unless result do throw (IO.userError s!"verifier: {label} failed")

/-- Partition honest verification into replay, public algebra, WHIR and authentication. -/
def profileSetup {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (directory : String) (m : Marks) : IO Unit := do
  let setup := fast.setup
  let bytes ← IO.FS.readBinFile s!"{directory}/proof.bin"
  let bytecode ← IO.FS.readBinFile s!"{directory}/bytecode.bin"
  let inputBytes ← IO.FS.readBinFile s!"{directory}/public_input.bin"
  let input := statementInput inputBytes
  let some body ← m.phase "parse" (fun _ => parse setup bytes) |
    throw (IO.userError "verifier: parse failed")
  let proof ← m.phase "replay" fun _ => compiled setup bytecode input body
  let grinding ← m.phase "grinding" fun _ =>
    grindingCheck setup.presentation (readers setup) proof.2.1 (initialState bytecode input)
  requireTrue "grinding" grinding
  let parts ← m.phase "opened-path" fun _ =>
    let path := setup.presentation.openedPath proof.2.1 proof.2.2
    Compose.splitPath (Compose.outerProtocol prog setup.layout p) (Whir.opening E setup.schedule) path.2
  let out ← m.phase "outer" fun _ => outerOutput prog setup.layout p parts.1
  let publicChecks ← m.phase "gkr" fun _ =>
    @decide (publicAccepted prog setup.layout out.1.1.1.2 out.1.2)
      (publicDecidable prog setup.layout out.1.1.1.2 out.1.2)
  unless publicChecks do
    IO.println s!"bus endpoint={out.1.1.1.1.isSome}; table flags={out.1.1.1.2.map (fun table => (table.active, table.bus.point.length))}; expected bus depth={setup.layout.busDepth prog}"
    IO.println s!"GKR equations={@decide _ (gkrDecidable (ofK g) out.1.1.1.2 out.1.2)}"
  requireTrue "GKR" publicChecks
  let transcript := out.1.2
  let statement := dsimp% only [Compose.sliceStatement, Keccak.Gkr.nextClaim]
    (Compose.sliceStatement transcript)
  let ringWeight ← m.phase "claim-ring-weight" fun _ => ringWeightEvaluated fast.packedLift statement out.2
  let ringValue ← m.phase "claim-ring-target" fun _ => Protocol.RingSwitch.ringTarget statement out.2
  let physical ← m.phase "claim-physical" fun _ =>
    ((Compose.columnPool prog fast.layout input out.1.1.1.2 (some out.1.1.2)).filter
      (fun claim => decide (¬ Compose.virtualOutput claim))).map fast.columnClaim
  let word ← m.phase "claim-word" fun _ =>
    let point := fast.packedLift
      (Keccak.Gkr.appendSlot transcript.instancePoint transcript.openings.outputPoint)
    (⟨.eq (fun i => point[i]),
      transcript.openings.outputValue⟩ : Pcs.EvaluatedClaim M)
  let claims := (⟨ringWeight, ringValue⟩ : Pcs.EvaluatedClaim M) :: (physical ++ [word])
  let whir ← m.phase "whir" fun _ =>
    let path := setup.presentation.openedPath proof.2.1 proof.2.2
    Pcs.acceptsEvaluated fast.schedule (fun x u => ofK (path.1 x u)) claims parts.2
  requireTrue "WHIR" whir
  let authentication ← m.phase "merkle" fun _ =>
    @decide (∀ tree ∈ setup.presentation.trees proof.2.1 proof.2.2 0, tree.accepts)
      (by unfold TreeOpening.accepts; infer_instance)
  requireTrue "Merkle" authentication
  IO.println "all verifier phases accepted"

/-- Check honest and corrupted bytes at a concrete certified evaluator setup. -/
def workloadSetup {prog : Semantics.Program} {M p : Nat} (fast : FastSetup prog M p)
    (directory : String) (m : Marks) : IO Unit := do
  let bytecode ← IO.FS.readBinFile s!"{directory}/bytecode.bin"
  let input ← IO.FS.readBinFile s!"{directory}/public_input.bin"
  for name in ["proof", "merkle-sibling", "zero-count-root"] do
    let bytes ← IO.FS.readBinFile s!"{directory}/{name}.bin"
    let accepted ← m.phase name fun _ => verifyBytesFast fast (setupBytes fast.setup) input bytecode bytes
    requireTrue name (accepted == (name == "proof"))
  IO.println "all verifier byte decisions matched"

/-- Decode the pinned Fibonacci bytecode and check its fixed physical stack dimension. -/
def fibonacciWorkload (m : Marks) : IO Unit := do
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/fibonacci/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "Fibonacci bytecode decode failed")
  if dimension : Instance.stackVars prog FastVerifier.fibonacciLayout = 19 then
    workloadSetup (FastVerifier.fibonacciConfig prog dimension) "tests/fixtures/wire/fibonacci" m
  else throw (IO.userError "Fibonacci stack dimension changed")

/-- Profile the pinned Fibonacci fixture at its checked physical dimension. -/
def fibonacciProfile (m : Marks) : IO Unit := do
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/fibonacci/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "Fibonacci bytecode decode failed")
  if dimension : Instance.stackVars prog FastVerifier.fibonacciLayout = 19 then
    profileSetup (FastVerifier.fibonacciConfig prog dimension) "tests/fixtures/wire/fibonacci" m
  else throw (IO.userError "Fibonacci stack dimension changed")

/-- Exercise production framing, byte identity, and every pinned malformed proof natively. -/
def regressionSetup {prog : Semantics.Program} {M p : Nat} (fast : FastSetup prog M p)
    (directory : String) : IO Unit := do
  let bytecode ← IO.FS.readBinFile s!"{directory}/bytecode.bin"
  let input ← IO.FS.readBinFile s!"{directory}/public_input.bin"
  let bytes ← IO.FS.readBinFile s!"{directory}/proof.bin"
  let some transport := parseTransport bytes | throw (IO.userError "transport parse failed")
  requireTrue "transport byte identity" (Transport.serialize transport == bytes)
  let some body := parse fast.setup bytes | throw (IO.userError "message parse failed")
  requireTrue "message byte identity" (serialize body == bytes)
  let some publicInput := parsePublicInput input | throw (IO.userError "input parse failed")
  requireTrue "statement byte identity" (publicInputBytes publicInput == input)
  let setup := setupBytes fast.setup
  requireTrue "honest" (verifyBytesFast fast setup input bytecode bytes)
  for name in ["announcement-high-limb", "inverse-rate", "digest-high-limb",
      "zero-count-root", "bus-child", "merkle-sibling"] do
    let malformed ← IO.FS.readBinFile s!"{directory}/{name}.bin"
    requireTrue name (!(verifyBytesFast fast setup input bytecode malformed))
  requireTrue "trailing proof" (!(verifyBytesFast fast setup input bytecode (bytes ++ ⟨#[0]⟩)))
  requireTrue "truncated proof" (!(verifyBytesFast fast setup input bytecode ⟨bytes.data.pop⟩))
  requireTrue "trailing statement" (!(verifyBytesFast fast setup (input ++ ⟨#[0]⟩) bytecode bytes))
  requireTrue "truncated statement" (!(verifyBytesFast fast setup ⟨input.data.pop⟩ bytecode bytes))
  requireTrue "wrong bytecode" (!(verifyBytesFast fast setup input (bytecode ++ ⟨#[0]⟩) bytes))
  requireTrue "wrong setup" (!(verifyBytesFast fast (setup ++ ⟨#[0]⟩) input bytecode bytes))
  IO.println s!"{directory}: byte identity and all verifier regressions passed"

/-- Run SET and Fibonacci regressions through their certified production setups. -/
def regressions : IO Unit := do
  regressionSetup FastVerifier.config "tests/fixtures/wire"
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/fibonacci/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "Fibonacci bytecode decode failed")
  if dimension : Instance.stackVars prog FastVerifier.fibonacciLayout = 19 then
    regressionSetup (FastVerifier.fibonacciConfig prog dimension) "tests/fixtures/wire/fibonacci"
  else throw (IO.userError "Fibonacci stack dimension changed")

/-- Repeat GKR checks for native sampling profiles after parsing and setup. -/
def sampleSetup {prog : Semantics.Program} {M p : Nat} (fast : FastSetup prog M p) : IO Unit := do
  let setup := fast.setup
  let bytes ← IO.FS.readBinFile "tests/fixtures/wire/proof.bin"
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/bytecode.bin"
  let input ← IO.FS.readBinFile "tests/fixtures/wire/public_input.bin"
  let some body := parse setup bytes | throw (IO.userError "SET parse failed")
  let proof := compiled setup bytecode (statementInput input) body
  let path := setup.presentation.openedPath proof.2.1 proof.2.2
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  for _ in [:32] do
    let accepted ← IO.lazyPure fun _ => @decide _ (gkrDecidable (ofK g) out.1.1.1.2 out.1.2)
    requireTrue "sampled GKR" accepted
  IO.println "32 GKR checks accepted"

/-- Repeat the SET GKR checks with its certified production setup. -/
def sampleGkr : IO Unit := sampleSetup FastVerifier.config

/-- Repeat complete SET WHIR checks after transcript and claim preparation. -/
def sampleWhirSetup {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) : IO Unit := do
  let setup := fast.setup
  let bytes ← IO.FS.readBinFile "tests/fixtures/wire/proof.bin"
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/bytecode.bin"
  let input ← IO.FS.readBinFile "tests/fixtures/wire/public_input.bin"
  let some body := parse setup bytes | throw (IO.userError "SET parse failed")
  let proof := compiled setup bytecode (statementInput input) body
  let path := setup.presentation.openedPath proof.2.1 proof.2.2
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  let claims := openingClaimsEvaluated fast (statementInput input) out
  for _ in [:32] do
    let accepted ← IO.lazyPure fun _ => Pcs.acceptsEvaluated fast.schedule
      (fun x u => ofK (path.1 x u)) claims parts.2
    requireTrue "sampled WHIR" accepted
  IO.println "32 WHIR checks accepted"

/-- Counter workload interface used by scripts/perf-gate. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["test"] => regressions
  | ["sample-gkr"] => sampleGkr
  | ["sample-whir"] => sampleWhirSetup FastVerifier.config
  | ["gate", "verifier", dir] => workloadSetup FastVerifier.config "tests/fixtures/wire" (← Marks.open dir)
  | ["gate", "verifier-fibonacci", dir] => fibonacciWorkload (← Marks.open dir)
  | ["gate", "profile", dir] => profileSetup FastVerifier.config "tests/fixtures/wire" (← Marks.open dir)
  | ["gate", "profile-fibonacci", dir] => fibonacciProfile (← Marks.open dir)
  | _ => throw (IO.userError "usage: verifierBench test | sample-gkr | sample-whir | gate {verifier|verifier-fibonacci|profile|profile-fibonacci} DIR")
