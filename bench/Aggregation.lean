/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Retained
public import LeanVmSecurity.Wire.FastVerifier
public import LeanVmSecurity.Instance.EvaluatedClaims
public import LeanVmSecurity.Instance.Ring
public import LeanVmSecurity.Signatures.Verify

/-! Real aggregation proof differentials and the fixed-layout recursion integration boundary. -/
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

/-- The actual production folding ladder with certified query evaluators at every boundary. -/
def ladder (n fold rate : Nat) (counts : List Nat) : Except String (Pcs.EvaluatedSchedule n) := do
  let count :: counts := counts | throw "missing WHIR query count"
  if hfold : fold ≤ n then
    let tail := n - fold
    if henc : tail + rate ≤ 64 then
      let enc := Pcs.evaluatedEncoding tail rate henc
      have hn : fold + tail = n := by dsimp only [tail]; omega
      if tail ≤ 5 then
        unless counts.isEmpty do throw "extra WHIR query counts"
        return hn ▸ .last fold tail enc count
      else
        if hdecrease : tail < n then
          let rest ← ladder tail 4 (rate + 3) counts
          return hn ▸ .more fold enc count rest
        else throw "nondecreasing WHIR ladder"
    else throw "WHIR domain exceeds base field"
  else throw "WHIR folding dimension"
termination_by n

/-- Prepare the fast verifier for one node's announced physical layout. -/
def fastSetup (prog : Program) (layout : Protocol.Layout) :
    Except String (Wire.FastSetup prog (Instance.stackVars prog layout) (Instance.packs layout)) := do
  let n := Instance.stackVars prog layout
  if hn : 15 ≤ n ∧ n ≤ 28 then
    let counts := Instance.productionQueries ⟨0, by decide⟩ ⟨n - 15, by omega⟩
    let schedule ← ladder n 6 1 counts
    let columns := Instance.columnEvaluatedShared prog layout
    let lift := Instance.pieceLiftEvaluator prog layout .keccak
    let permutation := Compose.initialPermutation schedule.schedule
    return {
      programImage := Commit.programBytes prog
      programImage_eq := rfl
      layout := layout
      columnClaim := fun claim => Instance.permuteEvaluated
        permutation (columns claim)
      packedLift := fun point =>
        let lifted := lift (Vector.cast (Instance.packed_height prog layout).symm (Vector.ofFn point))
        Vector.ofFn fun i => lifted[permutation i]
      schedule := schedule
      initialRowWords := ((Instance.blocks prog layout).total + 2 ^ (n - 6) - 1) / 2 ^ (n - 6) }
  else throw "stack dimension outside production query table"

/-- Verify every published raw signature with the actual ported leanMultisig function. -/
def signatures (directory : String) (count : Nat) : IO Unit := do
  for i in [:count] do
    let bytes ← IO.FS.readBinFile s!"{directory}/xmss-{i}.bin"
    check "raw XMSS width" (bytes.size == 64 + 2404)
    let pk := Vector.ofFn fun j : Fin 32 => bytes[j.val]!
    let message := Vector.ofFn fun j : Fin 32 => bytes[32 + j.val]!
    check "ported XMSS verification" (Signatures.verifyXmss pk message (bytes.extract 64 bytes.size))

/-- Generate a complete native proof using only the guest and its private memory advice. -/
def node (root : String) (prog : Program) (name : String) (rawCount : Nat) : IO Protocol.Layout := do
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
  let fast ← timed "fast setup" fun _ => IO.ofExcept (fastSetup prog layout)
  timed "fast verifier" fun _ => check "Lean-generated proof accepted"
    (Wire.verifyBytesFast fast (Wire.setupBytes fast.setup) published fast.programImage proof.bytes)
  return layout

/-- The current recursion type requires identical announcements at every node. -/
def sameLayout (a b : Protocol.Layout) : Bool :=
  a.memoryLog == b.memoryLog && (List.ofFn a.executed == List.ofFn b.executed)

/-- Run proof differentials and reject an unrepresentable fixed-layout recursive tree explicitly. -/
def run : IO Unit := do
  let root := "tests/fixtures/aggregation"
  let bytecode ← compressed s!"{root}/bytecode.bin.gz"
  let some prog ← timed "guest decode" fun _ => pure (Commit.decodeProgram bytecode) |
    throw (IO.userError "aggregation: invalid guest bytecode")
  check "fixed-point kbc=19" (prog.logSize == 19)
  let left ← node root prog "left" 2
  let right ← node root prog "right" 2
  let parent ← node root prog "parent" 1
  check "Recursion.Setup fixes one layout; the real child announcements require a layout-indexed recursion model"
    (sameLayout parent left && sameLayout parent right)

end LeanVmSecurity.AggregationBench

/-- Real aggregation integration checks; any mismatch or unsupported model boundary exits nonzero. -/
def main : IO Unit := LeanVmSecurity.AggregationBench.run
