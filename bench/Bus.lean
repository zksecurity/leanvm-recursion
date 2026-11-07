/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurityTests.ProverBus

/-! Native bus, GKR and constraint spans with transcript checks outside the measured regions. -/
@[expose] public section
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Prover
open LeanVmSecurity.Prover.Bus LeanVmSecurityTests.ProverBus

/-- Synchronize one actual phase boundary with perf. -/
def mark (controlPath acknowledgmentPath command : String) : IO Unit := do
  let control ← IO.FS.Handle.mk controlPath .write
  let acknowledgment ← IO.FS.Handle.mk acknowledgmentPath .read
  control.putStr (command ++ "\n")
  control.flush
  let response ← acknowledgment.getLine
  unless response.trimAscii.toString == "ack" do throw (IO.userError "invalid perf acknowledgment")

/-- Measure and byte-check a native phase on an independently executed witness. -/
def main (args : List String) : IO Unit := do
  let [name, phase, controlPath, acknowledgmentPath] := args
    | throw (IO.userError "expected FIXTURE PHASE CONTROL_FIFO ACK_FIFO")
  unless ["bus", "gkr", "constraints"].contains phase do throw (IO.userError "unknown phase")
  let witness := if name == "fibonacci-50000" then s!".lake/witness-workloads/{name}"
    else s!"tests/fixtures/witness/{name}"
  let directory := if name == "fibonacci-50000" then s!".lake/bus-workloads/{name}"
    else s!"tests/fixtures/bus/{name}"
  let bytecode ← IO.FS.readBinFile s!"{witness}/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "invalid bytecode")
  let publicInput ← fixtureInput witness
  let code ← fixtureExecutable witness prog
  let machine ← IO.ofExcept ((Fast.Native.execute code publicInput 16 (2 ^ 32)).mapError (fun e => s!"{repr e}"))
  let input := inputOfMachine prog 16 machine
  let initial := Transcript.seed bytecode (Vector.ofFn fun i : Fin 32 =>
    (Commit.wordBytes (publicInput.lanes ⟨i.val / 8, by omega⟩))[i.val % 8]!)
  let prelude ← readScalars s!"{directory}/prefix.bin"
  let writer := (Writer.mk initial #[] #[]).writeAll prelude
  if phase == "gkr" then
    let mut current := writer
    let mut alpha := #[]
    for _ in [:4] do
      let (r, next) := current.sample
      alpha := alpha.push r
      current := next
    let (beta, sampled) := current.sample
    let weights := equalityTable alpha
    let leaves := Vector.ofFn fun side : Fin 3 => buildLeaves prog input
      (if side.val == 2 then #[one] ++ Array.replicate 15 zero else weights)
      (if side.val == 2 then zero else beta) side
    let depth := Nat.clog 2 (leaves.toArray.foldl (fun n row => max n row.size) 1)
    mark controlPath acknowledgmentPath "enable"
    let start ← IO.monoNanosNow
    let (result, finalWriter) ← IO.ofExcept (proveGkr depth leaves sampled)
    let endTime ← IO.monoNanosNow
    mark controlPath acknowledgmentPath "disable"
    compareScalars s!"{directory}/gkr-stream.bin" (finalWriter.stream.extract prelude.size finalWriter.stream.size)
    compareScalars s!"{directory}/bus-point.bin" result.point
    IO.println s!"{name}: gkr_ns={endTime - start} depth={depth}"
  else
    if phase == "bus" then mark controlPath acknowledgmentPath "enable"
    let start ← IO.monoNanosNow
    let (bus, next) ← IO.ofExcept (prove prog input writer)
    let busEnd ← IO.monoNanosNow
    if phase == "bus" then mark controlPath acknowledgmentPath "disable"
    if phase == "constraints" then mark controlPath acknowledgmentPath "enable"
    let constraintsStart ← IO.monoNanosNow
    let (tables, finalWriter) ← IO.ofExcept (proveTables prog input bus next)
    let retained ← IO.mkRef (tables, finalWriter)
    let endTime ← IO.monoNanosNow
    if phase == "constraints" then mark controlPath acknowledgmentPath "disable"
    let (_, finalWriter) ← retained.get
    compareScalars s!"{directory}/stream.bin" (finalWriter.stream.extract prelude.size finalWriter.stream.size)
    IO.println s!"{name}: bus_ns={busEnd - start} constraints_ns={endTime - constraintsStart}"
