/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Layout
public import LeanVmSecurity.Prover.Fast.NativeExecute
public import LeanVmSecurity.Protocol.Model
public import LeanVmSecurity.Commit.Bytes

/-! Bounded generator-power addressing and witness-site recovery from an extracted memory image. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Prover

/-- One compiler-resolved zero-cycle witness site. -/
structure Site where
  /-- Named advice channel. -/
  name : String
  /-- Heap destinations use a pointer stored in the frame. -/
  heap : Bool
  /-- Frame offset of the data or heap pointer. -/
  offset : Nat
  /-- Offset within the pointed-to heap allocation. -/
  start : Nat
  /-- Number of extension cells. -/
  size : Nat

/-- Parse the generated compiler table, rejecting malformed metadata. -/
def sites : Except String (Std.HashMap Nat (List Site)) := do
  let mut result := {}
  for (name, encoded) in GuestLayout.witnessSites do
    for record in encoded.splitOn ";" do
      match (record.splitOn ",").mapM String.toNat? with
      | some [pc, heap, offset, start, size] =>
        let site := Site.mk name (heap == 1) offset start size
        result := result.insert pc ((result[pc]?).getD [] ++ [site])
      | _ => throw "invalid compiled witness metadata"
  return result

/-- A bounded advice view reads cells only when a consumer demands them. -/
structure Span where
  /-- The source destination's advertised width. -/
  size : Nat
  /-- Resolve one destination cell in the fixed execution memory. -/
  read : Nat → Except String E

/-- Read a demanded cell, checking its position within the source destination. -/
def Span.cell (span : Span) (index : Nat) : Except String E :=
  if index < span.size then span.read index else .error "advice index outside destination"

/-- Materialize only the demanded subregion of an advice view. -/
def Span.cells (span : Span) (start count : Nat) : Except String (Array E) :=
  (Array.range count).mapM fun i => span.cell (start + i)

/-- A subregion preserves lazy address resolution, including for its unused cells. -/
def Span.slice (span : Span) (start count : Nat) : Span :=
  ⟨count, fun i => span.cell (start + i)⟩

/-- Empty advice reads never demand a cell from their backing memory. -/
theorem Span.cells_empty (span : Span) (start : Nat) : span.cells start 0 = .ok #[] := by
  simp only [Span.cells, Array.range_eq_range', Array.range'_zero, Array.mapM_empty]
  rfl

/-- A named expanded-advice destination in execution order, without eager memory reads. -/
structure Event where
  /-- Advice channel, or `da_result` for the direct DA function's return cells. -/
  name : String
  /-- Exact source destination, interpreted only by its consumer. -/
  destination : Span

/-- Packed extracted memory with a complete bounded generator-power inverse. -/
structure Memory where
  /-- Three little-endian 64-bit limbs per cell. -/
  bytes : ByteArray
  /-- The addressable cell count. -/
  size : Nat
  /-- Address capacity includes every pinned bytecode PC as well as memory addresses. -/
  capacity : Nat
  /-- Exact bounded inverse, checked against the stored forward power. -/
  book : Fast.WordBook capacity

/-- Read one extension cell, rejecting every out-of-bounds address. -/
def Memory.cell (memory : Memory) (index : Nat) : Except String E := do
  unless index < memory.size do throw s!"cell outside memory: {index}"
  return E.ofLimbs (wordLane (Commit.readWord memory.bytes (GuestLayout.cellBytes * index)))
    (wordLane (Commit.readWord memory.bytes (GuestLayout.cellBytes * index + GuestLayout.limbBytes)))
    (wordLane (Commit.readWord memory.bytes (GuestLayout.cellBytes * index + 2 * GuestLayout.limbBytes)))

/-- Invert only bounded base-field generator powers; extension pointers are rejected. -/
def Memory.log (memory : Memory) (value : E) : Except String Nat := do
  unless value.limb 1 == 0 && value.limb 2 == 0 do throw "non-base-field generator power"
  match memory.book.lookup (BF64.Word.ofField (value.limb 0)) with
  | some index =>
      unless index < memory.size do throw "generator power outside memory"
      return index
  | none => throw "not a bounded generator power"

/-- Read a consecutive run of extension cells. -/
def Memory.cells (memory : Memory) (start count : Nat) : Except String (Array E) :=
  (Array.range count).mapM fun i => memory.cell (start + i)

/-- Resolve only the field-valued address of an actual heap access. -/
def Memory.cellAt (memory : Memory) (pointer : E) (offset : Nat) : Except String E := do
  memory.cell (← memory.log (pointer * ofK (gpow offset)))

/-- Read an exponent-addressed region without interpreting pointers for empty regions. -/
def Memory.cellsAt (memory : Memory) (pointer : E) (start count : Nat) : Except String (Array E) :=
  (Array.range count).mapM fun i => memory.cellAt pointer (start + i)

/-- An empty region imposes no pointer or addressability condition. -/
theorem Memory.cellsAt_empty (memory : Memory) (pointer : E) (start : Nat) :
    memory.cellsAt pointer start 0 = .ok #[] := by
  simp only [Memory.cellsAt, Array.range_eq_range', Array.range'_zero, Array.mapM_empty]
  rfl

/-- Read a bounded exponent-encoded count. -/
def Memory.count (memory : Memory) (value : E) (bound : Nat) : Except String Nat := do
  let count ← memory.log value
  unless count < bound do throw s!"count exceeds bound: {count} >= {bound}"
  return count

/-- Locate executed advice destinations after checked replay, without materializing their unused cells. -/
def events (prog : Program) (memoryLog fuel : Nat) (input : PublicInput)
    (image : ByteArray) : Except String (Memory × Array Event) := do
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
      let snapshot : Memory := ⟨image, originalSize, n, book⟩
      unless (← snapshot.cell 0) == input.word0 && (← snapshot.cell 1) == input.word1 do
        throw "public input differs from memory"
      let machine ← (Fast.Native.runTo book code ⟨book.power (2 ^ prog.logSize - 1), ⟨1⟩⟩ fuel
        ⟨book, memory, ⟨1⟩, ⟨1⟩, Array.replicate code.instructions.size 0, #[], 2⟩).mapError
          (fun e => s!"source replay: {repr e}")
      let metadata ← sites
      let mut result := #[]
      for step in machine.steps do
        let some pc := book.lookup step.pc | throw "unresolved source pc"
        let some frame := book.lookup step.fp | throw "unresolved source frame"
        for site in (metadata[pc]?).getD [] do
          let destination : Span := ⟨site.size, fun i => do
            if site.heap then
              let pointer ← snapshot.cell (frame + site.offset)
              snapshot.cellAt pointer (site.start + i)
            else
              snapshot.cellAt (ofK (gpow frame)) (site.offset + site.start + i)⟩
          result := result.push ⟨site.name, destination⟩
        if pc == GuestLayout.daVerifyEntry then
          result := result.push ⟨"da_result", ⟨GuestLayout.daReturnCells, fun i =>
            snapshot.cellAt (ofK (gpow frame)) (GuestLayout.daReturnOffset + i)⟩⟩
      return (snapshot, result)
    else throw "memory exceeds machine indices"
  else throw "memory image width"

/-- Serialize exactly one logical memory image, including all three limbs of every cell. -/
def imageBytes {κ : Nat} (image : MemImage κ) : ByteArray :=
  Commit.leafBytes (Commit.extensionLeaf (List.ofFn image))

/-- Normalize supplied memory rows by the same capped image and zero restoration as arithmetization. -/
def memoryBytes (rows : Array (Vector K 3)) : ByteArray :=
  imageBytes (κ := min (Nat.log 2 rows.size) maxLogMem)
    (fun i => ((rows[i.val]?).map fun row => E.ofLimbs row[0] row[1] row[2]).getD 0)

/-- Materialize the logical committed image fixed by assignment representation. -/
def stackImage {prog : Program} (stack : LeanVmSecurity.Protocol.Stack prog) : ByteArray :=
  memoryBytes (Arithmetization.memRows stack.execution.data)

end LeanVmSecurity.Recursion.GuestReader
