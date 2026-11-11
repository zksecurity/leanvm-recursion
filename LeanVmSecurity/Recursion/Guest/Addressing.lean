/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Execution

/-! Reader addressability follows from the exact demanded address, independently of unused allocation origins. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The semantic reader resolves each bounded memory address to its exact exponent. -/
theorem Memory.log_of_power (memory : Memory) (small : memory.logSize < 64)
    (i : Fin memory.size) : memory.log (ofK (gpow i.val)) = .ok i.val := by
  have lookup := addressTable_gpow small i
  simp [Memory.log, lookup]

/-- Each demanded heap access decodes its exact logical image cell without resolving the allocation origin. -/
theorem memory_cellAt_of_address {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : E) (offset : Nat) (i : Fin (2 ^ κ))
    (address : pointer * ofK (gpow offset) = ofK (gpow i.val)) :
    (Memory.mk (imageBytes image) κ).cellAt pointer offset = .ok (image i) := by
  rw [Memory.cellAt, address, Memory.log_of_power (Memory.mk (imageBytes image) κ) small i]
  exact memory_cell_imageBytes image i

/-- A successful source memory read supplies addressability for that exact access. -/
theorem memory_cellAt_of_read {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : K) (offset : Nat) (value : E)
    (access : image.read (pointer * gpow offset) = some value) :
    (Memory.mk (imageBytes image) κ).cellAt (ofK pointer) offset = .ok value := by
  obtain ⟨i, address, cell⟩ := (MemImage.read_eq_some_iff small image).mp access
  rw [← cell]
  apply memory_cellAt_of_address image small
  rw [← ofK_mul, address]

/-- A demanded stack advice cell uses the identical frame and offset as its source read. -/
theorem siteEvent_stack_cell {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (fp : K) (site : Site) (stack : site.heap = false) (index : Nat) (bound : index < site.size)
    (value : E) (access : image.read (fp * gpow (site.offset + site.start + index)) = some value) :
    (siteEvent (Memory.mk (imageBytes image) κ) fp site).destination.cell index = .ok value := by
  simp only [siteEvent, Span.cell, bound, ↓reduceIte, stack, Bool.false_eq_true]
  exact memory_cellAt_of_read image small fp _ value access

/-- A demanded heap advice cell reads its actual frame-stored pointer before the exact leaf access. -/
theorem siteEvent_heap_cell {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (fp pointer : K) (site : Site) (heap : site.heap = true) (index : Nat) (bound : index < site.size)
    (pointerRead : image.read (fp * gpow site.offset) = some (ofK pointer))
    (value : E) (access : image.read (pointer * gpow (site.start + index)) = some value) :
    (siteEvent (Memory.mk (imageBytes image) κ) fp site).destination.cell index = .ok value := by
  simp only [siteEvent, Span.cell, bound, ↓reduceIte, heap]
  rw [memory_cellAt_of_read image small fp site.offset (ofK pointer) pointerRead]
  exact memory_cellAt_of_read image small pointer _ value access

end LeanVmSecurity.Recursion.GuestReader
