/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Retained
public import LeanVmSecurity.Wire.Production
public import LeanVmSecurity.Instance.EvaluatedClaims
public import LeanVmSecurity.Instance.Ring
public import LeanVmSecurity.Signatures.Verify

/-! Real aggregation proof differentials at each node's announced production parameters. -/
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.AggregationBench
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Prover BF64

/-- Fail the executable at the first labelled mismatch. -/
def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"aggregation: {label}")

/-- Time a forced phase, including its success checks. -/
def timed (label : String) (action : Unit → IO α) : IO α := do
  IO.println s!"{label}: start"
  let start ← IO.monoMsNow
  let result ← action ()
  IO.println s!"{label}: {(← IO.monoMsNow) - start} ms"
  return result

/-- Read compressed fixture bytes without retaining expanded copies on disk. -/
def compressed (path : String) : IO ByteArray := do
  let child ← IO.Process.spawn { cmd := "gzip", args := #["-dc", path], stdout := .piped }
  let bytes ← child.stdout.readBinToEnd
  let code ← child.wait
  check s!"gzip {path}" (code == 0)
  return bytes

/-- Replay the public ISA over a supplied final memory witness, checking every write and transition.
The image is private prover advice; instruction counts and all commitment trees are built in Lean. -/
def replay (prog : Program) (memoryLog fuel : Nat) (input : PublicInput)
    (image : ByteArray) : Except String (Fast.Native.Machine (2 ^ memoryLog)) := do
  let n := 2 ^ memoryLog
  if hs : image.size = 24 * n then
    if hf : 8 * (3 * n) < USize.size then
      let book ← (Fast.WordBook.build n (by omega)).mapError (fun e => s!"{repr e}")
      let code := Fast.WordCode.decode ⟨prog, 2, fun _ => []⟩ book
      let memory : Fast.WordMemory n :=
        ⟨⟨memoryLog, {}⟩, hf, ⟨⟨3 * n, image, by omega⟩, rfl⟩,
          ⟨Array.replicate n 1⟩, by simp only [ByteArray.size, Array.size_replicate],
          Vector.replicate n 0, Vector.replicate n [], 0⟩
      unless (← memory.read 0 |>.mapError (fun e => s!"{repr e}")) == WordExt3.ofField input.word0 &&
          (← memory.read 1 |>.mapError (fun e => s!"{repr e}")) == WordExt3.ofField input.word1 do
        throw "public input differs from memory advice"
      let target : Fast.Native.Registers := ⟨book.power (2 ^ prog.logSize - 1), ⟨1⟩⟩
      (Fast.Native.runTo book code target fuel
        ⟨book, memory, ⟨1⟩, ⟨1⟩, Array.replicate code.instructions.size 0, #[], 2⟩).mapError
          (fun e => s!"source replay: {repr e}")
    else throw "memory exceeds machine index size"
  else throw "memory image length"

/-- Verify every published raw signature with the actual ported leanMultisig function. -/
def signatures (directory : String) (count : Nat) : IO Unit := do
  for i in [:count] do
    let bytes ← IO.FS.readBinFile s!"{directory}/xmss-{i}.bin"
    check "raw XMSS width" (bytes.size == 64 + 2404)
    let pk := Vector.ofFn fun j : Fin 32 => bytes[j.val]!
    let message := Vector.ofFn fun j : Fin 32 => bytes[32 + j.val]!
    check "ported XMSS verification" (Signatures.verifyXmss pk message (bytes.extract 64 bytes.size))

/-- Generate a complete native proof using only the guest and its private memory advice. -/
def node (root : String) (prog : Program) (bytecode : ByteArray) (name : String) (rawCount : Nat) : IO Compiled.Announcement := do
  let directory := s!"{root}/{name}"
  IO.println s!"node: {name}"
  timed "raw signatures" fun _ => signatures directory rawCount
  let image ← compressed s!"{directory}/memory.bin.gz"
  let published ← IO.FS.readBinFile s!"{directory}/public_input.bin"
  check "public input width" (published.size == 32)
  let input := Wire.statementInput published
  let announced ← IO.FS.readBinFile s!"{directory}/layout.bin"
  check "layout width" (announced.size == 64)
  let memoryLog := (Commit.readWord announced 0).toNat
  let machine ← timed "Lean source replay" fun _ => IO.ofExcept
    (replay prog memoryLog (2 ^ 32) input image)
  let layout ← timed "Lean layout" fun _ => pure (Bus.inputOfMachine prog memoryLog machine).layout
  for i in [:6] do
    check "executed row count" (layout.executed ⟨i % 6, Nat.mod_lt _ (by decide)⟩ ==
      (Commit.readWord announced (8 * (i + 1))).toNat)
  let stack ← timed "Lean witness" fun _ => IO.ofExcept
    ((Fast.Native.stack memoryLog prog machine).mapError (fun e => s!"{repr e}"))
  IO.println s!"layout: memoryLog={memoryLog} stackLog={Fast.stackLog prog layout} rows={List.ofFn layout.executed}"
  let starts ← IO.mkRef ({} : Std.HashMap String Nat)
  let mark := fun label entering => do
    if entering then
      let now ← IO.monoMsNow
      starts.modify (·.insert label now)
      IO.println s!"Lean {label}: start"
    else
      let elapsed := (← IO.monoMsNow) - ((← starts.get)[label]?).getD 0
      IO.println s!"Lean {label}: {elapsed} ms"
  let proof ← timed "Lean retained prover" fun _ => do
    IO.ofExcept (← (proveRetainedM mark memoryLog prog input machine stack).run)
  let expected ← IO.FS.readBinFile s!"{directory}/proof.bin"
  check "byte-identical Rust/Lean proof" (proof.bytes == expected)
  IO.println s!"proof: {proof.bytes.size} bytes; retained trees: {proof.trees.size}"
  IO.FS.writeBinFile s!".lake/aggregation-{name}-lean.bin" proof.bytes
  let some announcement := Wire.parseAnnouncement proof.bytes |
    throw (IO.userError "aggregation: invalid proof announcement")
  check "announcement matches replayed layout"
    (announcement.layout.memoryLog == layout.memoryLog &&
      List.ofFn announcement.layout.executed == List.ofFn layout.executed &&
      announcement.rate == (Commit.readWord announced 56).toNat)
  let some params := Compiled.paramsOf prog Instance.standardChoices input announcement |
    throw (IO.userError "aggregation: paramsOf rejected the proof's announcement")
  check "paramsOf physical dimension" (params.1 == Instance.stackVars prog layout)
  IO.println s!"paramsOf: stackLog={params.1} packs={params.2.1} rate={announcement.rate}"
  timed "production verifier (paramsOf)" fun _ => check "Lean-generated proof accepted at its own paramsOf"
    (Wire.verifyProductionBytes prog published bytecode proof.bytes)
  return announcement

/-- Run all three proof differentials and parameter-indexed verifications up to guest memory decoding. -/
def run : IO Unit := do
  let root := "tests/fixtures/aggregation"
  let bytecode ← compressed s!"{root}/bytecode.bin.gz"
  let some prog ← timed "guest decode" fun _ => pure (Commit.decodeProgram bytecode) |
    throw (IO.userError "aggregation: invalid guest bytecode")
  check "fixed-point kbc=19" (prog.logSize == 19)
  let left ← node root prog bytecode "left" 2
  let right ← node root prog bytecode "right" 2
  let parent ← node root prog bytecode "parent" 1
  check "fixture exercises heterogeneous announcements" (decide (left ≠ right ∧ parent ≠ left ∧ parent ≠ right))
  IO.println "All three nodes verified under their own paramsOf."
  IO.println "Guest reader required: decode children and signatures from the extracted physical stacks before Application.extract."

end LeanVmSecurity.AggregationBench

/-- Real aggregation integration checks; a proof, announcement or source mismatch exits nonzero. -/
def main : IO Unit := LeanVmSecurity.AggregationBench.run
