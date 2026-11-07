/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurityTests.ProverStages

/-! Production prover assembly conformance. -/
@[expose] public section

/-- Acknowledged hardware-counter boundary for a production PCS phase. -/
def pcsMark (controlPath acknowledgmentPath command : String) : IO Unit := do
  let control ← IO.FS.Handle.mk controlPath .write
  let acknowledgment ← IO.FS.Handle.mk acknowledgmentPath .read
  control.putStr (command ++ "\n")
  control.flush
  unless (← acknowledgment.getLine).trimAscii.toString == "ack" do
    throw (IO.userError "PCS perf acknowledgment failed")

/-- Build complete proofs or profile one exact production opening phase. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => for name in ["set", "fibonacci"] do LeanVmSecurityTests.ProverStages.check name
  | [name, phase, control, acknowledgment] =>
    let began ← IO.mkRef (0 : Nat)
    let elapsed ← IO.mkRef (0 : Nat)
    LeanVmSecurityTests.ProverStages.checkM name fun current start => do
      if current == phase then
        if start then
          pcsMark control acknowledgment "enable"
          began.set (← IO.monoNanosNow)
        else
          let stop ← IO.monoNanosNow
          pcsMark control acknowledgment "disable"
          let begin ← began.get
          elapsed.modify (· + (stop - begin))
    IO.println s!"phase={phase} phase_ns={← elapsed.get}"
  | _ => throw (IO.userError "expected FIXTURE PHASE CONTROL_FIFO ACK_FIFO")
