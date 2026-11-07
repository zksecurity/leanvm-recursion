/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.Witness
public import LeanVmSecurity.Prover.Fast.NativeStack
public import LeanVmSecurity.Prover.Fast.NativeExecute

@[expose] public section

open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Prover
open LeanVmSecurityTests.Witness

/-- Send one synchronized phase boundary to perf's control FIFO. -/
def mark (controlPath acknowledgmentPath : String) (command : String) : IO Unit := do
  let control ← IO.FS.Handle.mk controlPath .write
  let acknowledgment ← IO.FS.Handle.mk acknowledgmentPath .read
  control.putStr (command ++ "\n")
  control.flush
  let response ← acknowledgment.getLine
  unless response.trimAscii.toString == "ack" do throw (IO.userError s!"perf acknowledgment failed: {repr response}")

/-- Count one setup component while retaining the exact native executor's intermediate values. -/
def profileSetup (code : Executable) (input : PublicInput) (directory phase controlPath acknowledgmentPath : String) : IO Unit := do
  let fits : 24 * 2 ^ 16 < USize.size := by have := USize.le_size; omega
  if phase == "book" then mark controlPath acknowledgmentPath "enable"
  let start ← IO.monoNanosNow
  let book ← IO.ofExcept ((Fast.WordBook.build (2 ^ 16) fits).mapError (fun e => s!"{repr e}"))
  let bookEnd ← IO.monoNanosNow
  if phase == "book" then mark controlPath acknowledgmentPath "disable"
  if phase == "decode" then mark controlPath acknowledgmentPath "enable"
  let decodeStart ← IO.monoNanosNow
  let retainedCode ← IO.mkRef (Fast.WordCode.decode code book)
  let decodeEnd ← IO.monoNanosNow
  if phase == "decode" then mark controlPath acknowledgmentPath "disable"
  let decoded ← retainedCode.get
  if phase == "memory" then mark controlPath acknowledgmentPath "enable"
  let memoryStart ← IO.monoNanosNow
  let memory := Fast.WordMemory.empty ⟨16, {}⟩ (2 ^ 16) (by omega)
  let memory ← IO.ofExcept ((do
    let memory ← memory.write 0 (.ofField input.word0)
    memory.write 1 (.ofField input.word1)).mapError (fun e => s!"{repr e}"))
  let memoryEnd ← IO.monoNanosNow
  if phase == "memory" then mark controlPath acknowledgmentPath "disable"
  if phase == "loop" then mark controlPath acknowledgmentPath "enable"
  let loopStart ← IO.monoNanosNow
  let target : Fast.Native.Registers := ⟨book.power (2 ^ code.program.logSize - 1), ⟨1⟩⟩
  let machine ← IO.ofExcept ((Fast.Native.runTo book decoded target (2 ^ 32)
    ⟨book, memory, ⟨1⟩, ⟨1⟩, Array.replicate decoded.instructions.size 0, #[], code.mainFrame⟩).mapError
      (fun e => s!"{repr e}"))
  let loopEnd ← IO.monoNanosNow
  if phase == "loop" then mark controlPath acknowledgmentPath "disable"
  compareBytes s!"{directory}/memory.bin" machine.memory.values.val.bytes
  IO.println s!"{phase}: book_ns={bookEnd - start} decode_ns={decodeEnd - decodeStart} memory_ns={memoryEnd - memoryStart} loop_ns={loopEnd - loopStart} steps={machine.steps.size}"

/-- Measure one actual witness phase after loading its fixed compiled program and public input. -/
def main (args : List String) : IO Unit := do
  let [name, phase, controlPath, acknowledgmentPath] := args
    | throw (IO.userError "expected FIXTURE PHASE CONTROL_FIFO ACK_FIFO")
  unless ["execute", "build", "book", "decode", "memory", "loop"].contains phase do
    throw (IO.userError "unknown phase")
  let directory := if name == "fibonacci-50000" then s!".lake/witness-workloads/{name}"
    else s!"tests/fixtures/witness/{name}"
  let bytecode ← IO.FS.readBinFile s!"{directory}/bytecode.bin"
  let some prog := Commit.decodeProgram bytecode | throw (IO.userError "invalid bytecode")
  let input ← fixtureInput directory
  let code ← fixtureExecutable directory prog
  if ["book", "decode", "memory", "loop"].contains phase then
    return ← profileSetup code input directory phase controlPath acknowledgmentPath
  if phase == "execute" then mark controlPath acknowledgmentPath "enable"
  let start ← IO.monoNanosNow
  let machine ← IO.ofExcept ((Fast.Native.execute code input 16 (2 ^ 32)).mapError (fun e => s!"{repr e}"))
  let executed ← IO.monoNanosNow
  if phase == "execute" then mark controlPath acknowledgmentPath "disable"
  if phase == "build" then mark controlPath acknowledgmentPath "enable"
  let buildStart ← IO.monoNanosNow
  let words ← IO.ofExcept ((Fast.Native.stack 16 prog machine).mapError (fun e => s!"{repr e}"))
  let retained ← IO.mkRef words
  let built ← IO.monoNanosNow
  if phase == "build" then mark controlPath acknowledgmentPath "disable"
  let words ← retained.get
  compareBytes s!"{directory}/memory.bin" machine.memory.values.val.bytes
  compareBytes s!"{directory}/stack.bin" words
  IO.println s!"{name}: execute_ns={executed - start} build_ns={built - buildStart} steps={machine.steps.size} words={words.size / 8}"
