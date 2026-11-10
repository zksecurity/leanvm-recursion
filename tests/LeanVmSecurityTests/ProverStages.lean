/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Commitment
public import LeanVmSecurity.Prover.Retained
public import LeanVmSecurityTests.ProverBus
public import LeanVmSecurity.Prover.Keccak.SharedTable
public import LeanVmSecurity.Prover.PcsNativeRefinement
public import LeanVmSecurity.Prover.PcsNativeDispatch
public import LeanVmSecurity.Prover.PcsBasisOpen
public import LeanVmSecurityTests.FastVerifier

/-! Assemble production prover stages from the native witness and compare each stream boundary. -/
@[expose] public section
namespace LeanVmSecurityTests.ProverStages
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Prover
open Bus

/-- Compare deferred lane contractions with repeated exact folds for base and extension inputs. -/
def checkLaneMaterialization : IO Unit := do
  for vars in [0, 1, 3] do
    for count in [0, 1, 6] do
      let challenges : Vector Scalar count := Vector.ofFn fun i =>
        ⟨⟨(i.val+7).toUInt64⟩, ⟨(i.val+11).toUInt64⟩, ⟨(i.val+17).toUInt64⟩⟩
      for extension in [false, true] do
        let table := Array.ofFn fun i : Fin (2^count*2^vars) =>
          if extension then (⟨⟨(i.val+1).toUInt64⟩, ⟨(i.val+3).toUInt64⟩, ⟨(i.val+5).toUInt64⟩⟩ : Scalar)
          else base ⟨((i.val+1)*0x9e3779b97f4a7c15).toUInt64⟩
        let reference := challenges.toArray.foldl (fun acc r => PcsNative.foldMatrix (2^vars) acc r) table
        unless PcsNative.materializeLanes vars count table challenges == reference do
          throw (IO.userError "deferred lane materialization differs from repeated folds")

/-- Generate the commitment prefix and bus/table proof from one native witness and writer. -/
def checkM (name : String) (mark : String → Bool → IO Unit) : IO Unit := do
  checkLaneMaterialization
  let workers := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 1
  let directory := s!"tests/fixtures/witness/{name}"
  let bytecode ← IO.FS.readBinFile s!"{directory}/bytecode.bin"
  let some loaded := Commit.LoadedProgram.decode bytecode | throw (IO.userError "invalid fixture bytecode")
  let prog := loaded.program
  let publicInput ← ProverBus.fixtureInput directory
  let code ← ProverBus.fixtureExecutable directory prog
  let machine ← IO.ofExcept ((Fast.Native.execute code publicInput 16 (2 ^ 32)).mapError (fun e => s!"{repr e}"))
  let input := inputOfMachine prog 16 machine
  let stack ← IO.ofExcept ((Fast.Native.stack 16 prog machine).mapError (fun e => s!"{repr e}"))
  let log := Fast.stackLog prog input.layout
  let warm ← (List.range workers).mapM fun _ => IO.asTask (IO.sleep 50)
  for task in warm do IO.ofExcept task.get
  mark "initial-commit" true
  let start ← IO.monoNanosNow
  let initial ← IO.ofExcept (Commitment.fromBytes workers (log - 6) 1 stack)
  let committed ← IO.monoNanosNow
  mark "initial-commit" false
  let digest : Commit.Digest :=
    ⟨initial.tree.2.root.val.data, by simpa only [ByteArray.size] using initial.tree.2.root.property⟩
  let seed := Transcript.seed loaded.bytes (Vector.ofFn fun i : Fin 32 =>
    (Commit.wordBytes (publicInput.lanes ⟨i.val / 8, by omega⟩))[i.val % 8]!)
  let announcements := #[base ⟨16⟩] ++
    (Array.ofFn fun i : Fin 6 => base ⟨(input.layout.executed i).toUInt64⟩) ++ #[one]
  let writer := (Writer.mk seed #[] #[]).writeAll announcements
  let writer := writer.writeAll ((Commit.digestScalars digest).map BF64.WordExt3.ofField).toArray
  ProverBus.compareScalars s!"tests/fixtures/bus/{name}/prefix.bin" writer.stream
  mark "bus" true
  let (bus, writer) ← IO.ofExcept (prove prog input writer)
  mark "bus" false
  mark "tables" true
  let (tables, writer) ← IO.ofExcept (proveTables prog input bus writer)
  mark "tables" false
  let expected ← ProverBus.readScalars s!"tests/fixtures/bus/{name}/stream.bin"
  unless decide (writer.stream.extract 10 writer.stream.size = expected) do
    throw (IO.userError "assembled bus/table stream mismatch")
  ProverBus.compareScalars s!"tests/fixtures/bus/{name}/table-values.bin" tables.values.toArray.flatten
  let (rPI, writer) := writer.sample
  let qpiece := Instance.Piece.keccak
  let preceding := (Instance.pieces prog input.layout).take
    ((Instance.pieces prog input.layout).idxOf qpiece)
  let offset := (preceding.map fun piece => 2 ^ piece.height prog input.layout).sum
  let nLog := input.layout.height 5
  let length := 2 ^ (nLog + 6)
  let qkeccak := Array.ofFn fun i : Fin length => (Commit.readWord stack (8 * (offset + i.val)))
  let sliced := Keccak.buildWitness nLog qkeccak
  let gkrWriter : Keccak.Writer :=
    ⟨PcsTransport.duplexState writer.state, writer.stream, writer.challenges⟩
  mark "keccak" true
  let reduction := Keccak.prove gkrWriter sliced qkeccak
    (tables.point.extract 0 nLog) ((tables.values[5]).extract 39 64)
  mark "keccak" false
  let full ← ProverBus.readScalars s!"tests/fixtures/prover/{name}/stream.bin"
  unless decide (reduction.writer.stream = full.extract 0 reduction.writer.stream.size) do
    for i in [:reduction.writer.stream.size] do
      unless equal reduction.writer.stream[i]! full[i]! do
        throw (IO.userError s!"assembled Keccak prefix differs at scalar {i}")
    throw (IO.userError "assembled Keccak prefix length differs")
  let points ← IO.ofExcept (PcsNative.claims prog input bus tables rPI reduction offset)
  let ringPoint := reduction.openings.inputPoint.extract 0 4 ++
    reduction.finalClaim.point.extract 0 (reduction.finalClaim.point.size-1) ++
    reduction.openings.inputPoint.extract 4 10
  let (prepared, laneWriter) := PcsNative.setup points.size reduction.writer
  let basis ← IO.ofExcept (PcsNative.prepareOpeningBasis log stack points ringPoint offset prepared)
  let projected := PcsNative.factoredLaneRounds basis laneWriter
  let dense := PcsNative.laneRounds log stack
    (PcsNative.buildWeight log points ringPoint offset prepared) laneWriter
  unless decide (projected.1 = dense.1 ∧ projected.2.1 = dense.2.1 ∧
      projected.2.2.stream = dense.2.2.stream ∧
      projected.2.2.challenges = dense.2.2.challenges ∧
      projected.2.2.state.lanes = dense.2.2.state.lanes ∧
      projected.2.2.state.pending = dense.2.2.state.pending) do
    throw (IO.userError "projected production Basis differs from dense lane rounds")
  IO.println s!"{name}: factored Basis and all six lane rounds match dense production; terms={basis.terms} shared_point_windows={(CompStark.Pcs.projectionWindows basis.columns).length}"
  mark "pcs" true
  let result ← IO.ofExcept (← (PcsNative.openM mark workers log initial stack points ringPoint offset reduction.writer).run)
  mark "pcs" false
  for i in [:result.writer.stream.size] do
    unless equal result.writer.stream[i]! full[i]! do
      let boundary := result.boundaries.find? fun x => i < x.2
      throw (IO.userError s!"WHIR scalar {i} differs before {repr boundary}")
  unless result.writer.stream.size == full.size do throw (IO.userError "complete scalar length mismatch")
  for level in List.finRange result.openings.size do
    let opening := result.openings[level.val]
    let rows := (PcsTransport.openingRows opening.zeroPrefix opening.authenticated).foldl ByteArray.append ByteArray.empty
    let expected ← IO.FS.readBinFile s!"tests/fixtures/prover/{name}/merkle-{level.val}-rows.bin"
    unless rows == expected do throw (IO.userError s!"Merkle {level} row mismatch")
    let hashes := PcsTransport.openingHashes opening.authenticated
    let expected ← IO.FS.readBinFile s!"tests/fixtures/prover/{name}/merkle-{level.val}-hashes.bin"
    unless hashes == expected do throw (IO.userError s!"Merkle {level} hash mismatch")
  let expected ← IO.FS.readBinFile s!"tests/fixtures/prover/{name}/proof.bin"
  let proofBytes := PcsNative.serialize result
  unless proofBytes == expected do throw (IO.userError "complete proof bytes mismatch")
  let statement := Wire.publicInputBytes publicInput
  let accepted ← match name with
    | "set" => pure (Wire.verifyBytesFast FastVerifier.config
        (Wire.setupBytes FastVerifier.config.setup) statement bytecode proofBytes)
    | "fibonacci" =>
      if dimension : Instance.stackVars prog FastVerifier.fibonacciLayout = 19 then
        let config := FastVerifier.fibonacciConfig prog dimension
        pure (Wire.verifyBytesFast config (Wire.setupBytes config.setup) statement bytecode proofBytes)
      else throw (IO.userError "Fibonacci verifier dimension changed")
    | _ => throw (IO.userError "unsupported complete-proof fixture")
  unless accepted do throw (IO.userError "native proof rejected by certified byte verifier")
  IO.println s!"{name}: native proof accepted by certified byte verifier"
  IO.println s!"{name}: complete proof bytes identical to Rust ({expected.size} bytes)"
  let stop ← IO.monoNanosNow
  IO.println s!"{name}: native witness → commitment → bus → tables → Keccak GKR → PCS match Rust; commit_ns={committed-start} downstream_ns={stop-committed}"

/-- Execute both complete native proofs with every Rust byte checked. -/
def check (name : String) : IO Unit := do
  checkM name (fun _ _ => pure ())
  let directory := s!"tests/fixtures/witness/{name}"
  let some loaded := Commit.LoadedProgram.decode (← IO.FS.readBinFile s!"{directory}/bytecode.bin") |
    throw (IO.userError "invalid retained-prover bytecode")
  let publicInput ← ProverBus.fixtureInput directory
  let code ← ProverBus.fixtureExecutable directory loaded.program
  let machine ← IO.ofExcept ((Fast.Native.execute code publicInput 16 (2 ^ 32)).mapError (fun e => s!"{repr e}"))
  let stack ← IO.ofExcept ((Fast.Native.stack 16 loaded.program machine).mapError (fun e => s!"{repr e}"))
  let workers := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 1
  let retained ← IO.ofExcept (proveRetained workers 16 loaded publicInput machine stack)
  unless retained.bytes == (← IO.FS.readBinFile s!"tests/fixtures/prover/{name}/proof.bin") do
    throw (IO.userError "retained loaded-program proof differs from Rust")
  IO.println s!"{name}: retained prover reuses loaded image; complete proof bytes identical to Rust"

end LeanVmSecurityTests.ProverStages

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "LeanVmSecurity.Prover.PcsNative." ||
        name.toString.startsWith "LeanVmSecurity.Prover.PcsTransport." ||
        name == ``LeanVmSecurity.Commit.readWord_code then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"

