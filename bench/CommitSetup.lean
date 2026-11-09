/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Commit.Program

/-! Counter-marked program loading, retained-image reads and transcript hashing. -/
@[expose] public section
namespace LeanVmSecurity.CommitSetupBench
open LeanVmSecurity LeanVmSecurity.Semantics

/-- Acknowledged boundary for the shared instruction-counter runner. -/
def mark (directory command : String) : IO Unit := do
  let control ← IO.FS.Handle.mk (directory ++ "/ctl") .write
  let acknowledgment ← IO.FS.Handle.mk (directory ++ "/ack") .read
  control.putStr (command ++ "\n")
  control.flush
  unless (← acknowledgment.getLine).trimAscii.toString == "ok" do
    throw (IO.userError "commit setup counter acknowledgment failed")

/-- Load a full-size program once, batch one million retained-image reads, and hash its image. -/
def run (mark : String → IO Unit) : IO Unit := do
  let prog : Program := ⟨19, by decide, fun _ => .setConstant 1 0⟩
  mark "begin"
  let loaded ← IO.lazyPure fun _ => Commit.LoadedProgram.load prog
  unless loaded.bytes.size == 67108864 do throw (IO.userError "program image size")
  mark "end load"
  mark "begin"
  for _ in [:1000000] do
    let bytes ← IO.lazyPure fun _ => loaded.bytes
    unless bytes.size == 67108864 do throw (IO.userError "loaded image size")
  let bytes := loaded.bytes
  mark "end program"
  mark "begin"
  let hash := Commit.hash ("leanvm-v1".toUTF8 ++ bytes)
  unless hash.toArray == #[151, 136, 114, 111, 153, 52, 224, 255, 56, 56, 46, 11, 192, 131, 186, 124, 216, 144, 59, 176, 98, 116, 1, 70, 87, 222, 200, 102, 35, 253, 157, 205] do
    throw (IO.userError "program digest differs from native Rust")
  IO.println s!"digest={hash.toArray}"
  mark "end hash"

end LeanVmSecurity.CommitSetupBench

/-- Run the program-image benchmark through the shared FIFO counter protocol. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["gate", "commit-setup", directory] => LeanVmSecurity.CommitSetupBench.run (LeanVmSecurity.CommitSetupBench.mark directory)
  | ["test"] => LeanVmSecurity.CommitSetupBench.run (fun _ => pure ())
  | _ => throw (IO.userError "expected test or gate commit-setup DIRECTORY")
