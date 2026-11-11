/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Layout
public import LeanVmSecurity.Recursion.Guest.Replay
public import LeanVmSecurity.Protocol.Model
public import LeanVmSecurity.Commit.Bytes

/-! Bounded generator-power addressing and witness-site recovery from an extracted memory image. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics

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

/-- Index typed compiler records without a runtime parser or metadata rejection branch. -/
def sites : Std.HashMap Nat (List Site) := Id.run do
  let mut result := {}
  for (name, entries) in GuestLayout.witnessSites do
    for entry in entries do
      let site := Site.mk name entry.heap entry.offset entry.start entry.size
      result := result.insert entry.pc ((result[entry.pc]?).getD [] ++ [site])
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

/-- Serialized logical memory with a host-width-independent address domain. -/
structure Memory where
  /-- Three little-endian 64-bit limbs per cell. -/
  bytes : ByteArray
  /-- The exact semantic address-space logarithm. -/
  logSize : Nat

/-- The semantic number of addressable cells. -/
def Memory.size (memory : Memory) : Nat := 2 ^ memory.logSize

/-- Interpret one serialized extension cell at its exact logical position. -/
def Memory.value (memory : Memory) (index : Nat) : E :=
  E.ofLimbs (wordLane (Commit.readWord memory.bytes (GuestLayout.cellBytes * index)))
    (wordLane (Commit.readWord memory.bytes (GuestLayout.cellBytes * index + GuestLayout.limbBytes)))
    (wordLane (Commit.readWord memory.bytes (GuestLayout.cellBytes * index + 2 * GuestLayout.limbBytes)))

/-- Read one extension cell, rejecting every out-of-bounds address. -/
def Memory.cell (memory : Memory) (index : Nat) : Except String E := do
  unless index < memory.size do throw s!"cell outside memory: {index}"
  return memory.value index

/-- The exact fixed image consumed by semantic replay. -/
def Memory.image (memory : Memory) : MemImage memory.logSize := fun i => memory.value i.val

/-- Invert only bounded base-field generator powers; extension pointers are rejected. -/
def Memory.log (memory : Memory) (value : E) : Except String Nat := do
  unless value.limb 1 == 0 && value.limb 2 == 0 do throw "non-base-field generator power"
  match (addressTable memory.logSize)[addressKey (value.limb 0)]? with
  | some index => return index.val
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

/-- Interpret one compiler-resolved destination at its exact field-valued frame. -/
def siteEvent (memory : Memory) (fp : K) (site : Site) : Event :=
  ⟨site.name, ⟨site.size, fun i => do
    if site.heap then
      let pointer ← memory.cellAt (ofK fp) site.offset
      memory.cellAt pointer (site.start + i)
    else
      memory.cellAt (ofK fp) (site.offset + site.start + i)⟩⟩

/-- Recover one instruction's lazy advice views in compiler order. -/
def instructionEvents (memory : Memory) (metadata : Std.HashMap Nat (List Site))
    (pc : Nat) (fp : K) : List Event :=
  ((metadata[pc]?).getD []).map (siteEvent memory fp) ++
    if pc == GuestLayout.daVerifyEntry then
      [⟨"da_result", ⟨GuestLayout.daReturnCells, fun i =>
        memory.cellAt (ofK fp) (GuestLayout.daReturnOffset + i)⟩⟩]
    else []

/-- Recover chronological destinations without demanding any of their backing cells. -/
def eventList (memory : Memory) (metadata : Std.HashMap Nat (List Site)) (codeLog : Nat) :
    List (Regs K) → Except String (List Event)
  | [] => .ok []
  | regs :: rest => do
    let some pc := (addressTable codeLog)[addressKey regs.pc]? | throw "unresolved source pc"
    return instructionEvents memory metadata pc.val regs.fp ++ (← eventList memory metadata codeLog rest)

/-- Recover demanded destinations from exact semantic pre-states; unused pointers remain uninterpreted. -/
def eventsAt (memory : Memory) (metadata : Std.HashMap Nat (List Site))
    (codeLog : Nat) (executed : List (Regs K)) : Except String (Array Event) :=
  (eventList memory metadata codeLog executed).map List.toArray

/-- Locate executed advice destinations using the host-width-independent fixed-image semantics. -/
def events (prog : Program) (memoryLog fuel : Nat) (input : PublicInput)
    (image : ByteArray) : Except String (Memory × Array Event) := do
  unless image.size = 24 * 2 ^ memoryLog do throw "memory image width"
  let snapshot : Memory := ⟨image, memoryLog⟩
  unless (← snapshot.cell 0) == input.word0 && (← snapshot.cell 1) == input.word1 do
    throw "public input differs from memory"
  let executed ← (replay prog snapshot.image fuel Regs.initial).mapError
    (fun error => s!"source replay: {repr error}")
  return (snapshot, ← eventsAt snapshot sites prog.logSize executed)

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
