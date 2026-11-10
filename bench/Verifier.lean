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
  let fast := fast.cacheLayout
  let setup := fast.setup
  let bytes ← IO.FS.readBinFile s!"{directory}/proof.bin"
  let bytecode ← IO.FS.readBinFile s!"{directory}/bytecode.bin"
  let inputBytes ← IO.FS.readBinFile s!"{directory}/public_input.bin"
  let input := statementInput inputBytes
  let some body ← m.phase "parse" (fun _ => parse setup bytes) |
    throw (IO.userError "verifier: parse failed")
  let checked ← m.phase "replay-and-grinding" fun _ => deployedChecked setup bytecode input body
  let proof := checked.1
  requireTrue "grinding" checked.2
  let prepared ← m.phase "opened-path" fun _ => preparePath setup.presentation proof.2.1 proof.2.2 0
  let authentication ← m.phase "merkle" fun _ => prepared.authenticated.get
  requireTrue "Merkle" authentication
  let path := prepared.path
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p) (Whir.opening E setup.schedule) path.2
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
    Pcs.acceptsBaseEvaluated fast.schedule path.1 claims parts.2
  requireTrue "WHIR" whir
  IO.println "all verifier phases accepted"

/-- Separate bus rounds, public debts and table algebra without repeating public interpolation. -/
def profileOuterSetup {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (directory : String) (m : Marks) : IO Unit := do
  let fast := fast.cacheLayout
  let setup := fast.setup
  let bytes ← IO.FS.readBinFile s!"{directory}/proof.bin"
  let bytecode ← IO.FS.readBinFile s!"{directory}/bytecode.bin"
  let inputBytes ← IO.FS.readBinFile s!"{directory}/public_input.bin"
  let some body := parse setup bytes | throw (IO.userError "outer profile: parse failed")
  let proof := compiled setup bytecode (statementInput inputBytes) body
  let prepared := preparePath setup.presentation proof.2.1 proof.2.2 0
  let path := (Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) prepared.path.2).1
  let busProtocol := Protocol.Bus.protocol prog setup.layout
  let tableProtocol := Protocol.TableSumcheck.protocol setup.layout
  let busTable := Compose.appendProtocol busProtocol tableProtocol
  let publicStage := Compose.appendProtocol busTable Compose.publicInputProtocol
  let gkrStage := Compose.appendProtocol publicStage (Compose.gkrProtocol p)
  let ringParts := Compose.splitPath gkrStage (Protocol.RingSwitch.draws 6) path
  let gkrParts := Compose.splitPath publicStage (Compose.gkrProtocol p) ringParts.1
  let publicParts := Compose.splitPath busTable Compose.publicInputProtocol gkrParts.1
  let tableParts := Compose.splitPath busProtocol tableProtocol publicParts.1
  let bus ← m.phase "bus-rounds" fun _ => busOutput prog setup.layout tableParts.1
  let bus ← m.phase "bus-public" fun _ => bus.map fun out =>
    let values := Vector.ofFn out.remainders
    { out with remainders := fun i => values[i] }
  let table ← m.phase "table" fun _ => tableOutput (prog := prog) bus tableParts.2
  let transcript ← m.phase "gkr-transcript" fun _ => Compose.gkrTranscript p table gkrParts.2
  requireTrue "outer profile table" (table.any (fun out => out.active))
  IO.println s!"outer checks accepted; GKR middle value {transcript.middleValue}"

/-- Partition Fibonacci's outer algebra using its decoded public program. -/
def fibonacciOuterProfile (m : Marks) : IO Unit := do
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/fibonacci/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "Fibonacci bytecode decode failed")
  if dimension : Instance.stackVars prog FastVerifier.fibonacciLayout = 19 then
    profileOuterSetup (FastVerifier.fibonacciConfig prog dimension) "tests/fixtures/wire/fibonacci" m
  else throw (IO.userError "Fibonacci stack dimension changed")

/-- Partition WHIR arithmetic, sampled folds, query preparation and terminal evaluation. -/
def profileWhir : {n : Nat} → (schedule : Pcs.EvaluatedSchedule n) →
    Whir.oracleMessage E schedule.schedule → List (Pcs.EvaluatedClaim n) →
    (Whir.opening E schedule.schedule).tree.ExecutionPath → Marks → IO Bool
  | _, .last lanes tail enc queries, word, claims, path, m => do
    let batched ← m.phase "whir-batch" fun _ => Pcs.batchEvaluated claims path.1
    let round ← m.phase "whir-rounds" fun _ =>
      Whir.readRounds (Whir.transition E (.last lanes tail enc.encoding queries)) lanes batched.value path.2
    let residual : Pcs.EvaluatedClaim tail := ⟨batched.weight.restrict round.2.1, round.1⟩
    let xs := round.2.2.2.2.1
    let values ← m.phase "whir-fold" fun _ =>
      let folded := Pcs.foldWordEvaluated (Whir.zeroFill word) round.2.1
      Vector.ofFn fun q : Fin queries => folded (xs q)
    let weights ← m.phase "whir-query" fun _ => Vector.ofFn fun q : Fin queries => enc.query (xs q)
    let finalClaims := residual :: List.ofFn (fun q : Fin queries =>
      (⟨weights[q], values[q]⟩ : Pcs.EvaluatedClaim tail))
    let finalBatch ← m.phase "whir-batch" fun _ => Pcs.batchEvaluated finalClaims round.2.2.2.2.2.1
    let closing ← m.phase "whir-rounds" fun _ =>
      Whir.readRounds .done tail finalBatch.value round.2.2.2.2.2.2
    let weight ← m.phase "whir-weight" fun _ => BF64.WordExt3.toField
      (finalBatch.weight.evaluatePoint closing.2.1)
    let value ← m.phase "whir-plaintext" fun _ => Pcs.mleCached round.2.2.2.1 closing.2.1
    return round.2.2.1 && Whir.queriesKnown word xs && closing.2.2.1 && decide (Pcs.sparseMul weight value = closing.1)
  | _, .more lanes enc queries rest, word, claims, path, m => do
    let batched ← m.phase "whir-batch" fun _ => Pcs.batchEvaluated claims path.1
    let round ← m.phase "whir-rounds" fun _ =>
      Whir.readRounds (Whir.transition E (.more lanes enc.encoding queries rest.schedule)) lanes batched.value path.2
    let after := round.2.2.2
    let residual := (⟨batched.weight.restrict round.2.1, round.1⟩ : Pcs.EvaluatedClaim _)
    let values ← m.phase "whir-fold" fun _ =>
      let folded := Pcs.foldWordEvaluated (Whir.zeroFill word) round.2.1
      Vector.ofFn fun q : Fin queries => folded (after.2.2.2.1 q)
    let weights ← m.phase "whir-query" fun _ =>
      Vector.ofFn fun q : Fin queries => enc.query (after.2.2.2.1 q)
    let claims' := residual :: (⟨.eq after.2.1, after.2.2.1⟩ : Pcs.EvaluatedClaim _) ::
      List.ofFn (fun q : Fin queries => (⟨weights[q], values[q]⟩ : Pcs.EvaluatedClaim _))
    let accepted ← profileWhir rest after.1 claims' after.2.2.2.2 m
    return round.2.2.1 && Whir.queriesKnown word after.2.2.2.1 && accepted

/-- Partition the initial base-word WHIR fold and its extension-word continuation. -/
def profileBaseWhir : {n : Nat} → (schedule : Pcs.EvaluatedSchedule n) →
    Whir.oracleMessage K schedule.schedule → List (Pcs.EvaluatedClaim n) →
    (Whir.opening E schedule.schedule).tree.ExecutionPath → Marks → IO Bool
  | _, .last lanes tail enc queries, word, claims, path, m => do
    let batched ← m.phase "whir-batch" fun _ => Pcs.batchEvaluated claims path.1
    let round ← m.phase "whir-rounds" fun _ =>
      Whir.readRounds (Whir.transition E (.last lanes tail enc.encoding queries)) lanes batched.value path.2
    let residual : Pcs.EvaluatedClaim tail := ⟨batched.weight.restrict round.2.1, round.1⟩
    let xs := round.2.2.2.2.1
    let values ← m.phase "whir-fold" fun _ =>
      let folded := Pcs.foldBaseWordEvaluated (Whir.zeroFill word) round.2.1
      Vector.ofFn fun q : Fin queries => folded (xs q)
    let weights ← m.phase "whir-query" fun _ => Vector.ofFn fun q : Fin queries => enc.query (xs q)
    let finalClaims := residual :: List.ofFn (fun q : Fin queries =>
      (⟨weights[q], values[q]⟩ : Pcs.EvaluatedClaim tail))
    let finalBatch ← m.phase "whir-batch" fun _ => Pcs.batchEvaluated finalClaims round.2.2.2.2.2.1
    let closing ← m.phase "whir-rounds" fun _ =>
      Whir.readRounds .done tail finalBatch.value round.2.2.2.2.2.2
    let weight ← m.phase "whir-weight" fun _ => BF64.WordExt3.toField
      (finalBatch.weight.evaluatePoint closing.2.1)
    let value ← m.phase "whir-plaintext" fun _ => Pcs.mleCached round.2.2.2.1 closing.2.1
    return round.2.2.1 && Whir.queriesKnown word xs && closing.2.2.1 && decide (Pcs.sparseMul weight value = closing.1)
  | _, .more lanes enc queries rest, word, claims, path, m => do
    let batched ← m.phase "whir-batch" fun _ => Pcs.batchEvaluated claims path.1
    let round ← m.phase "whir-rounds" fun _ =>
      Whir.readRounds (Whir.transition E (.more lanes enc.encoding queries rest.schedule)) lanes batched.value path.2
    let after := round.2.2.2
    let residual := (⟨batched.weight.restrict round.2.1, round.1⟩ : Pcs.EvaluatedClaim _)
    let values ← m.phase "whir-fold" fun _ =>
      let folded := Pcs.foldBaseWordEvaluated (Whir.zeroFill word) round.2.1
      Vector.ofFn fun q : Fin queries => folded (after.2.2.2.1 q)
    let weights ← m.phase "whir-query" fun _ =>
      Vector.ofFn fun q : Fin queries => enc.query (after.2.2.2.1 q)
    let claims' := residual :: (⟨.eq after.2.1, after.2.2.1⟩ : Pcs.EvaluatedClaim _) ::
      List.ofFn (fun q : Fin queries => (⟨weights[q], values[q]⟩ : Pcs.EvaluatedClaim _))
    let accepted ← profileWhir rest after.1 claims' after.2.2.2.2 m
    return round.2.2.1 && Whir.queriesKnown word after.2.2.2.1 && accepted

/-- Prepare one exact opened transcript before measuring the WHIR subphases. -/
def profileWhirSetup {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) (m : Marks) : IO Unit := do
  let fast := fast.cacheLayout
  let setup := fast.setup
  let bytes ← IO.FS.readBinFile "tests/fixtures/wire/proof.bin"
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/bytecode.bin"
  let input ← IO.FS.readBinFile "tests/fixtures/wire/public_input.bin"
  let some body := parse setup bytes | throw (IO.userError "SET parse failed")
  let proof := compiled setup bytecode (statementInput input) body
  let prepared := preparePath setup.presentation proof.2.1 proof.2.2 0
  requireTrue "sample authentication" prepared.authenticated.get
  let path := prepared.path
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  let claims := openingClaimsEvaluated fast (statementInput input) out
  requireTrue "WHIR subphases" (← profileBaseWhir fast.schedule path.1 claims parts.2 m)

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
  let fast := fast.cacheLayout
  let setup := fast.setup
  let bytes ← IO.FS.readBinFile "tests/fixtures/wire/proof.bin"
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/bytecode.bin"
  let input ← IO.FS.readBinFile "tests/fixtures/wire/public_input.bin"
  let some body := parse setup bytes | throw (IO.userError "SET parse failed")
  let proof := compiled setup bytecode (statementInput input) body
  let prepared := preparePath setup.presentation proof.2.1 proof.2.2 0
  requireTrue "sample authentication" prepared.authenticated.get
  let path := prepared.path
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  for _ in [:32] do
    let accepted ← IO.lazyPure fun _ => @decide _ (gkrDecidable (ofK g) out.1.1.1.2 out.1.2)
    requireTrue "sampled GKR" accepted
  IO.println "32 GKR checks accepted"

/-- Repeat complete outer endpoint construction for native allocation sampling. -/
def sampleOuterSetup {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) : IO Unit := do
  let fast := fast.cacheLayout
  let setup := fast.setup
  let bytes ← IO.FS.readBinFile "tests/fixtures/wire/proof.bin"
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/bytecode.bin"
  let input ← IO.FS.readBinFile "tests/fixtures/wire/public_input.bin"
  let some body := parse setup bytes | throw (IO.userError "SET parse failed")
  let proof := compiled setup bytecode (statementInput input) body
  let prepared := preparePath setup.presentation proof.2.1 proof.2.2 0
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) prepared.path.2
  for _ in [:128] do
    let out ← IO.lazyPure fun _ => outerOutput prog setup.layout p parts.1
    requireTrue "sampled outer" (out.1.1.1.2.any (fun table => table.active))
  IO.println "128 outer checks accepted"

/-- Repeat the SET GKR checks with its certified production setup. -/
def sampleGkr : IO Unit := sampleSetup FastVerifier.config

/-- Repeat complete SET WHIR checks after transcript and claim preparation. -/
def sampleWhirSetup {prog : Semantics.Program} {M p : Nat}
    (fast : FastSetup prog M p) : IO Unit := do
  let fast := fast.cacheLayout
  let setup := fast.setup
  let bytes ← IO.FS.readBinFile "tests/fixtures/wire/proof.bin"
  let bytecode ← IO.FS.readBinFile "tests/fixtures/wire/bytecode.bin"
  let input ← IO.FS.readBinFile "tests/fixtures/wire/public_input.bin"
  let some body := parse setup bytes | throw (IO.userError "SET parse failed")
  let proof := compiled setup bytecode (statementInput input) body
  let prepared := preparePath setup.presentation proof.2.1 proof.2.2 0
  requireTrue "sample authentication" prepared.authenticated.get
  let path := prepared.path
  let parts := Compose.splitPath (Compose.outerProtocol prog setup.layout p)
    (Whir.opening E setup.schedule) path.2
  let out := outerOutput prog setup.layout p parts.1
  let claims := openingClaimsEvaluated fast (statementInput input) out
  for _ in [:32] do
    let accepted ← IO.lazyPure fun _ => Pcs.acceptsBaseEvaluated fast.schedule
      path.1 claims parts.2
    requireTrue "sampled WHIR" accepted
  IO.println "32 WHIR checks accepted"

/-- Counter workload interface used by scripts/perf-gate. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["test"] => regressions
  | ["sample-gkr"] => sampleGkr
  | ["sample-outer"] => sampleOuterSetup FastVerifier.config
  | ["sample-whir"] => sampleWhirSetup FastVerifier.config
  | ["gate", "verifier", dir] => workloadSetup FastVerifier.config "tests/fixtures/wire" (← Marks.open dir)
  | ["gate", "verifier-fibonacci", dir] => fibonacciWorkload (← Marks.open dir)
  | ["gate", "profile-outer", dir] => profileOuterSetup FastVerifier.config "tests/fixtures/wire" (← Marks.open dir)
  | ["gate", "profile-outer-fibonacci", dir] => fibonacciOuterProfile (← Marks.open dir)
  | ["gate", "profile-whir", dir] => profileWhirSetup FastVerifier.config (← Marks.open dir)
  | ["gate", "profile", dir] => profileSetup FastVerifier.config "tests/fixtures/wire" (← Marks.open dir)
  | ["gate", "profile-fibonacci", dir] => fibonacciProfile (← Marks.open dir)
  | _ => throw (IO.userError "usage: verifierBench test | sample-gkr | sample-outer | sample-whir | gate {verifier|verifier-fibonacci|profile|profile-fibonacci|profile-whir|profile-outer|profile-outer-fibonacci} DIR")
