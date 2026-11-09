/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.KeccakProver

@[expose] public section

/-- Synchronize a measured Keccak reduction with perf's control channel. -/
def gkrMark (controlPath acknowledgmentPath command : String) : IO Unit := do
  let control ← IO.FS.Handle.mk controlPath .write
  let acknowledgment ← IO.FS.Handle.mk acknowledgmentPath .read
  control.putStr (command ++ "\n")
  control.flush
  let response ← acknowledgment.getLine
  unless response.trimAscii.toString == "ack" do throw (IO.userError "perf acknowledgment failed")

/-- Run complete native conformance checks or measure one reduction after witness construction. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    LeanVmSecurityTests.KeccakProver.sharedRowsRegression
    for name in ["active", "heavy"] do
      LeanVmSecurityTests.KeccakProver.fixture name (fun _ _ => pure ())
  | [name, phase, control, acknowledgment] =>
    let began ← IO.mkRef (0 : Nat)
    let elapsed ← IO.mkRef (0 : Nat)
    LeanVmSecurityTests.KeccakProver.fixture name fun current start => do
      if current.label == phase then
        if start then
          gkrMark control acknowledgment "enable"
          began.set (← IO.monoNanosNow)
        else
          let stop ← IO.monoNanosNow
          gkrMark control acknowledgment "disable"
          let begin ← began.get
          elapsed.modify (· + (stop - begin))
    IO.println s!"phase={phase} phase_ns={← elapsed.get}"
  | _ => throw (IO.userError "expected no arguments or FIXTURE PHASE CONTROL_FIFO ACK_FIFO")
