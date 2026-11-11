/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildRegion
public import LeanVmSecurity.Recursion.Guest.MetaPrefix

/-! Concrete first child marks are consequences of the pinned VM instruction windows. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ChildRegionPinned
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Every retained window is the exact original compiler slice in the imported program. -/
theorem raw_window (start : Nat) (code : Array Pinned.RawInstruction)
    (member : (start, code) ∈ Pinned.childMarkWindows) :
    MetaPrefix.raw.extract start (start + code.size) = code := by
  have checked := MetaPrefix.imported
    (fun raw => Pinned.childMarkWindows.all (fun (start, code) =>
      raw.extract start (start + code.size) == code)) true Pinned.parsed_checked.2.2.2.2.1
  exact eq_of_beq (List.all_eq_true.mp checked (start, code) member)

/-- All finite window positions precede the sentinel and contain only nonjump instructions. -/
theorem window_shape (start : Nat) (code : Array Pinned.RawInstruction)
    (member : (start, code) ∈ Pinned.childMarkWindows) :
    start + code.size < 488806 ∧ code.all (fun instruction => !instruction.isJump) = true := by
  have checked : Pinned.childMarkWindows.all (fun (start, code) =>
      decide (start + code.size < 488806) && code.all (fun instruction => !instruction.isJump)) = true := by
    simp only [← Array.all_toList]
    decide +kernel
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp checked (start, code) member

/-- A bound exact imported slice fetches its original nonjump instructions at their physical PCs. -/
theorem slice_fetched (start : Nat) (code : Array Pinned.RawInstruction)
    (slice : MetaPrefix.raw.extract start (start + code.size) = code)
    (shape : start + code.size < 488806 ∧ code.all (fun instruction => !instruction.isJump) = true)
    (index : Nat) (instruction : Instr)
    (found : (code.toList.map (·.instruction))[index]? = some instruction) :
    Pinned.program.fetch (gpow (start + index)) = some instruction ∧ instruction.opcode ≠ .jump := by
  have bound : index < code.size := by
    have := (List.getElem?_eq_some_iff.mp found).1
    simpa only [List.length_map, Array.length_toList] using this
  have codeBound : start + index < 2 ^ 19 := by omega
  have selected : code[index].instruction = instruction := by
    simpa only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem bound,
      Option.map_some, Option.some.injEq] using found
  have rawBound : start + index < MetaPrefix.raw.size := by rw [MetaPrefix.raw_size]; omega
  have actual : MetaPrefix.raw[start + index] = code[index] := by
    have copied := congrArg (fun array : Array Pinned.RawInstruction => array[index]?) slice
    have inside : index < (MetaPrefix.raw.extract start (start + code.size)).size := by
      simp only [Array.size_extract, MetaPrefix.raw_size]
      omega
    simpa only [Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem bound,
      Array.getElem_extract, Option.some.injEq] using copied
  refine ⟨?_, ?_⟩
  · rw [Program.fetch_gpow Pinned.program ⟨start + index, codeBound⟩,
      MetaPrefix.code_raw _ rawBound codeBound, actual, selected]
  · rw [← selected]
    apply MetaPrefix.nonjump
    have allowed := Array.all_eq_true.mp shape.2 index bound
    simpa only [Bool.not_eq_true'] using allowed

/-- Each concrete window fetches its exact instructions at the stated pinned PCs. -/
theorem window_fetched (start : Nat) (code : Array Pinned.RawInstruction)
    (member : (start, code) ∈ Pinned.childMarkWindows) (index : Nat) (instruction : Instr)
    (found : (code.toList.map (·.instruction))[index]? = some instruction) :
    Pinned.program.fetch (gpow (start + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  slice_fetched start code (raw_window start code member) (window_shape start code member) index instruction found

/-- An actual successful run through a retained window establishes its original pointer, without source execution. -/
theorem mark_of_run {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (start steps : Nat) (fp : K) (code : Array Pinned.RawInstruction)
    (member : (start, code) ∈ Pinned.childMarkWindows)
    (factor original product factorWord mark : Nat)
    (factorDemand : Instr.deref (gpow factor) 1 (gpow factorWord) .cell ∈ code.toList.map (·.instruction))
    (multiplied : Instr.mulNative (gpow original) (gpow factor) (gpow product) ∈ code.toList.map (·.instruction))
    (markDemand : Instr.deref (gpow product) 1 (gpow mark) .cell ∈ code.toList.map (·.instruction))
    (execution : run Pinned.program image steps ⟨gpow start, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow original) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  have shape := window_shape start code member
  apply ChildRegion.mark_window Pinned.program image small (code.toList.map (·.instruction)) start steps fp
    (gpow factor) (gpow original) (gpow product) (gpow factorWord) (gpow mark)
  · change start + (code.toList.map (·.instruction)).length < 2 ^ 19 - 1
    simp only [List.length_map, Array.length_toList]
    omega
  · exact window_fetched start code member
  · exact factorDemand
  · exact multiplied
  · exact markDemand
  · exact execution

/-- The exact nonjump prefix ending at the first any bigs coverage mark. -/
def any_bigs_code : Array Pinned.RawInstruction := #[.deref 568 0 570 .cell, .mul 568 569 8, .deref 569 0 571 .cell, .mul 6 568 572, .deref 572 0 567 .cell]

/-- The concrete any bigs prefix is retained by the imported-data check. -/
theorem any_bigs_member : (294676, any_bigs_code) ∈ Pinned.childMarkWindows := by decide +kernel

/-- Actual pinned execution through the any bigs first mark certifies its original pointer. -/
theorem any_bigs_group {κ : Nat} (image : MemImage κ) (small : κ < 64) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow 294676, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 6) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  apply mark_of_run image small 294676 steps fp any_bigs_code any_bigs_member
    568 6 572 570 567 ?_ ?_ ?_ execution
  all_goals decide +kernel

/-- The exact nonjump prefix ending at the first any groups coverage mark. -/
def any_groups_code : Array Pinned.RawInstruction := #[.deref 89 0 91 .cell, .mul 89 90 8, .deref 90 0 92 .cell, .mul 6 89 93, .deref 93 0 88 .cell]

/-- The concrete any groups prefix is retained by the imported-data check. -/
theorem any_groups_member : (297139, any_groups_code) ∈ Pinned.childMarkWindows := by decide +kernel

/-- Actual pinned execution through the any groups first mark certifies its original pointer. -/
theorem any_groups_group {κ : Nat} (image : MemImage κ) (small : κ < 64) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow 297139, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 6) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  apply mark_of_run image small 297139 steps fp any_groups_code any_groups_member
    89 6 93 91 88 ?_ ?_ ?_ execution
  all_goals decide +kernel

/-- The exact nonjump prefix ending at the first mono bigs coverage mark. -/
def mono_bigs_code : Array Pinned.RawInstruction := #[.mul 2 2 7, .mul 7 2 8, .mul 8 8 9, .mul 9 2 10, .mul 10 10 11, .mul 11 2 12, .mul 4 12 13, .deref 13 13 560 .cell, .deref 13 14 561 .cell, .deref 562 0 563 .cell, .mul 560 562 564, .mul 562 562 565, .mul 565 565 566, .mul 561 566 567, .deref 564 0 5 .cell]

/-- The concrete mono bigs prefix is retained by the imported-data check. -/
theorem mono_bigs_member : (300310, mono_bigs_code) ∈ Pinned.childMarkWindows := by decide +kernel

/-- Actual pinned execution through the mono bigs first mark certifies its original pointer. -/
theorem mono_bigs_group {κ : Nat} (image : MemImage κ) (small : κ < 64) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow 300310, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 560) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  apply mark_of_run image small 300310 steps fp mono_bigs_code mono_bigs_member
    562 560 564 563 5 ?_ ?_ ?_ execution
  all_goals decide +kernel

/-- The exact nonjump prefix ending at the first mono groups coverage mark. -/
def mono_groups_code : Array Pinned.RawInstruction := #[.mul 2 2 7, .mul 7 2 8, .mul 8 8 9, .mul 9 2 10, .mul 10 10 11, .mul 11 2 12, .mul 4 12 13, .deref 13 13 84 .cell, .deref 13 14 85 .cell, .deref 86 0 87 .cell, .mul 84 86 88, .mul 86 86 89, .mul 89 89 90, .mul 85 90 91, .deref 88 0 5 .cell]

/-- The concrete mono groups prefix is retained by the imported-data check. -/
theorem mono_groups_member : (302367, mono_groups_code) ∈ Pinned.childMarkWindows := by decide +kernel

/-- Actual pinned execution through the mono groups first mark certifies its original pointer. -/
theorem mono_groups_group {κ : Nat} (image : MemImage κ) (small : κ < 64) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow 302367, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 84) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  apply mark_of_run image small 302367 steps fp mono_groups_code mono_groups_member
    86 84 88 87 5 ?_ ?_ ?_ execution
  all_goals decide +kernel

end LeanVmSecurity.Recursion.GuestReader.ChildRegionPinned
