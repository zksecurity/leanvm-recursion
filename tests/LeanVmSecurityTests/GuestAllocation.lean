/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.AggregationReader

/-! Fixed-image replay checks for the guest reader's treatment of empty heap allocations. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurityTests.GuestAllocation
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion
open LeanVmSecurity.Prover

/-- Retain exact accessed-cell records from a checked replay with every image cell initialized. -/
def replay (prog : Program) (memoryLog fuel : Nat) (image : ByteArray) :
    Except String (Σ n, Fast.Native.Machine n) := do
  let originalSize := 2 ^ memoryLog
  let addressLog := max memoryLog prog.logSize
  let n := 2 ^ addressLog
  if hs : image.size = 24 * originalSize then
    let padded := image ++ ⟨Array.replicate (24 * n - image.size) 0⟩
    have hn : originalSize ≤ n := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hp : padded.size = 24 * n := by
      dsimp only [padded]
      rw [ByteArray.size_append]
      simp only [ByteArray.size, Array.size_replicate]
      have hi : image.data.size = 24 * originalSize := hs
      omega
    if hf : 24 * n < USize.size then
      let book ← (Fast.WordBook.build n hf).mapError (fun e => s!"{repr e}")
      let code := Fast.WordCode.decode ⟨prog, 2, fun _ => []⟩ book
      let memory : Fast.WordMemory n :=
        ⟨⟨addressLog, {}⟩, by omega, ⟨⟨3 * n, padded, by omega⟩, rfl⟩,
          ⟨Array.replicate n 1⟩, by simp only [ByteArray.size, Array.size_replicate],
          Vector.replicate n 0, Vector.replicate n [], 0⟩
      let machine ← (Fast.Native.runTo book code ⟨book.power (2 ^ prog.logSize - 1), ⟨1⟩⟩ fuel
        ⟨book, memory, ⟨1⟩, ⟨1⟩, Array.replicate code.instructions.size 0, #[], 2⟩).mapError
          (fun e => s!"replay: {repr e}")
      return ⟨n, machine⟩
    else throw "memory exceeds machine indices"
  else throw "memory image width"

/-- Build undirected equality edges only from actual copy constraints in the checked run. -/
def copyGraph {n : Nat} (machine : Fast.Native.Machine n) : Array (Array Nat) := Id.run do
  let mut graph := Array.replicate n #[]
  let zero := Fast.Native.base ⟨0⟩
  let one := Fast.Native.base ⟨1⟩
  for step in machine.steps do
    let edge := match step.instruction with
      | .deref _ _ _ .cell => some (step.cells[1]!, step.cells[2]!)
      | .xor .. =>
        let a := step.cells[0]!
        let b := step.cells[1]!
        let c := step.cells[2]!
        if machine.memory.peek a == some zero then some (b, c)
        else if machine.memory.peek b == some zero then some (a, c) else none
      | .mulNative .. =>
        let a := step.cells[0]!
        let b := step.cells[1]!
        let c := step.cells[2]!
        if machine.memory.peek a == some one then some (b, c)
        else if machine.memory.peek b == some one then some (a, c) else none
      | _ => none
    if let some (left, right) := edge then
      graph := graph.modify left (·.push right)
      graph := graph.modify right (·.push left)
  return graph

/-- Collect the entire copy-equivalence component of one reader-visible pointer cell. -/
def copyComponent (graph : Array (Array Nat)) (start : Nat) : Array Nat := Id.run do
  let mut visited := (Array.replicate graph.size false).set! start true
  let mut queue := #[start]
  let mut head := 0
  for _ in [:graph.size] do
    if head == queue.size then break
    let current := queue[head]!
    head := head + 1
    for next in graph[current]! do
      if !visited[next]! then
        visited := visited.set! next true
        queue := queue.push next
  return queue

/-- Replace an equality component by the extension-field word with limbs zero, one, zero. -/
def replaceComponent (image : ByteArray) (cells : Array Nat) : ByteArray := Id.run do
  let mut changed := image
  for cell in cells do
    for i in [:24] do
      changed := changed.set! (24 * cell + i) (if i == 8 then 1 else 0)
  return changed

/-- Replay and decode arbitrary pointer advice in every empty reader-visible fixture region. -/
def run : IO Unit := do
  let root := "tests/fixtures/aggregation"
  let bytecode ← AggregationReaderBench.compressed s!"{root}/bytecode.bin.gz"
  let setup ← AggregationReaderBench.setup bytecode
  let image ← AggregationReaderBench.compressed s!"{root}/left/memory.bin.gz"
  let layout ← IO.FS.readBinFile s!"{root}/left/layout.bin"
  let memoryLog := (Commit.readWord layout 0).toNat
  let input := GuestReader.imageInput image
  let decoded ← AggregationReaderBench.timed "original reader" fun _ => IO.ofExcept
    (GuestReader.decodeImage setup bytecode memoryLog (2 ^ 32) input image)
  AggregationReaderBench.check "empty SPHINCS region in accepted baseline" decoded.sphincs.isEmpty
  AggregationReaderBench.check "nonempty XMSS region in accepted baseline" (!decoded.xmss.isEmpty)
  AggregationReaderBench.check "empty child regions in accepted baseline" decoded.data.children.isEmpty
  let original ← AggregationReaderBench.timed "original replay" fun _ => IO.ofExcept
    (replay setup.program memoryLog (2 ^ 32) image)
  IO.println s!"original cycles: {original.2.steps.size}"
  let graph := copyGraph original.2
  for offset in [GuestLayout.sphincsTableOffset, GuestLayout.childPiOffset,
      GuestLayout.childFreshOffset, GuestLayout.childCarriedOffset] do
    let component := copyComponent graph offset
    IO.println s!"empty pointer at {offset}, copy component: {component.toList}"
    AggregationReaderBench.check "public cells outside component" (!component.contains 0 && !component.contains 1)
    let changed := replaceComponent image component
    AggregationReaderBench.check "public input unchanged" (GuestReader.imageInput changed == input)
    let (memory, executed) ← IO.ofExcept
      (GuestReader.events setup.program memoryLog (2 ^ 32) input changed)
    let result ← IO.ofExcept
      ((GuestReader.decodeMemory setup bytecode input memory).run' (GuestReader.channels executed))
    AggregationReaderBench.check "decoded published claims unchanged"
      (result.xmss == decoded.xmss && result.sphincs == decoded.sphincs)
    AggregationReaderBench.check "decoded signatures unchanged"
      (result.data.xmss.map (·.bytes) == decoded.data.xmss.map (·.bytes))
    AggregationReaderBench.check "decoded child regions empty" result.data.children.isEmpty
    AggregationReaderBench.check "empty extension-pointer region"
      (memory.cellsAt (E.ofLimbs 0 1 0) 0 0 == .ok #[])
    AggregationReaderBench.check "resolve actual product instead of unused allocation origin"
      (memory.cellAt (ofK g⁻¹) 1 == memory.cell 0)
    IO.println s!"changed replay and reader accepted; advice events: {executed.size}"

end LeanVmSecurityTests.GuestAllocation
