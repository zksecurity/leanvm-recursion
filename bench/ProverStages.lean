/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurityTests.ProverStages

/-! Production prover assembly conformance. -/
@[expose] public section

/-- Acknowledged hardware-counter boundary for a production prover phase. -/
def pcsMark (controlPath acknowledgmentPath expected command : String) : IO Unit := do
  let control ← IO.FS.Handle.mk controlPath .write
  let acknowledgment ← IO.FS.Handle.mk acknowledgmentPath .read
  control.putStr (command ++ "\n")
  control.flush
  unless (← acknowledgment.getLine).trimAscii.toString == expected do
    throw (IO.userError "PCS perf acknowledgment failed")

/-- Check complete proofs and expose acknowledged production phase counters. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => for name in ["set", "fibonacci"] do LeanVmSecurityTests.ProverStages.check name
  | ["gate", workload, directory] =>
    let name ← match workload with
      | "pcs-set" => pure "set"
      | "pcs-fibonacci" => pure "fibonacci"
      | _ => throw (IO.userError "expected pcs-set or pcs-fibonacci")
    LeanVmSecurityTests.ProverStages.checkM name fun current start => do
      if ["initial-commit", "bus", "tables", "keccak", "ring", "basis", "lanes", "commit",
          "ood", "grind", "open", "induce",
          "introduce", "folds", "final"].contains current then
        pcsMark (directory ++ "/ctl") (directory ++ "/ack") "ok"
          (if start then "begin" else "end " ++ current)
  | [name, phase, control, acknowledgment] =>
    let starts ← IO.mkRef ([] : List (String × Nat))
    let began ← IO.mkRef (0 : Nat)
    let elapsed ← IO.mkRef (0 : Nat)
    LeanVmSecurityTests.ProverStages.checkM name fun current start => do
      if phase == "all" then
        if start then
          pcsMark control acknowledgment "ack" ("begin " ++ current)
          starts.modify ((current, ← IO.monoNanosNow) :: ·)
        else
          let stop ← IO.monoNanosNow
          let active ← starts.get
          let some (_, begin) := active.find? (fun entry => entry.1 == current)
            | throw (IO.userError "unmatched phase timer")
          let rest := active.eraseP (fun entry => entry.1 == current)
          starts.set rest
          pcsMark control acknowledgment "ack" ("end " ++ current)
          unless rest.any (fun entry => entry.1 == current) do
            IO.println s!"phase_wall_ns {current} {stop - begin}"
      else if current == phase then
        if start then
          pcsMark control acknowledgment "ack" "enable"
          began.set (← IO.monoNanosNow)
        else
          let stop ← IO.monoNanosNow
          pcsMark control acknowledgment "ack" "disable"
          let begin ← began.get
          elapsed.modify (· + (stop - begin))
    IO.println s!"phase={phase} phase_ns={← elapsed.get}"
  | _ => throw (IO.userError "expected gate WORKLOAD DIR or FIXTURE PHASE CONTROL_FIFO ACK_FIFO")
