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
    for name in ["active", "heavy"] do
      LeanVmSecurityTests.KeccakProver.fixture name (fun _ => pure ())
  | [name, control, acknowledgment] =>
    LeanVmSecurityTests.KeccakProver.fixture name (gkrMark control acknowledgment)
  | _ => throw (IO.userError "expected no arguments or FIXTURE CONTROL_FIFO ACK_FIFO")
