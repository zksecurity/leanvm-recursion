/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildSplit
public import LeanVmSecurity.Recursion.Guest.BranchStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Segments

/-! Actual child-list control flow reaches the split with its original nonempty count. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ChildPath
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Each retained control slice equals its original imported bytecode. -/
theorem raw_control (start : Nat) (code : Array Pinned.RawInstruction)
    (member : (start, code) ∈ Pinned.childControlWindows) :
    MetaPrefix.raw.extract start (start + code.size) = code := by
  have checked := MetaPrefix.imported
    (fun raw => Pinned.childControlWindows.all (fun (start, code) =>
      raw.extract start (start + code.size) == code)) true Pinned.parsed_checked.2.2.2.2.2.2.1
  exact eq_of_beq (List.all_eq_true.mp checked (start, code) member)

/-- Control instructions, including jumps, fetch at their exact physical positions. -/
theorem control_fetch (start : Nat) (code : Array Pinned.RawInstruction)
    (member : (start, code) ∈ Pinned.childControlWindows) (index : Nat)
    (instruction : Pinned.RawInstruction) (selected : code[index]? = some instruction) :
    Pinned.program.fetch (gpow (start + index)) = some instruction.instruction := by
  have allBounds : Pinned.childControlWindows.all (fun (start, code) =>
      decide (start + code.size < 488806)) = true := by decide +kernel
  have bounds : start + code.size < 488806 :=
    of_decide_eq_true (List.all_eq_true.mp allBounds (start, code) member)
  have bound : index < code.size := (Array.getElem?_eq_some_iff.mp selected).1
  have codeBound : start + index < 2 ^ 19 := by omega
  have rawBound : start + index < MetaPrefix.raw.size := by rw [MetaPrefix.raw_size]; omega
  have copied := congrArg (fun array : Array Pinned.RawInstruction => array[index]?) (raw_control start code member)
  have inside : index < (MetaPrefix.raw.extract start (start + code.size)).size := by
    simp only [Array.size_extract, MetaPrefix.raw_size]
    omega
  have actual : MetaPrefix.raw[start + index] = instruction := by
    rw [selected] at copied
    simpa only [Array.getElem?_eq_getElem inside, Array.getElem_extract, Option.some.injEq] using copied
  rw [Program.fetch_gpow Pinned.program ⟨start + index, codeBound⟩,
    MetaPrefix.code_raw _ rawBound codeBound, actual]

/-- The nonempty branch tests the original count against one and retains the actual frame. -/
def entryRaw : Array Pinned.RawInstruction := #[
  .set 22 1 0 0, .xor 6 22 23, .deref 24 0 0 .fp,
  .deref 24 0 25 .cell, .set 26 13673339276329730340 0 0, .jump 23 26 25]

/-- The entry control slice is one of the exact imported slices. -/
theorem entry_member : (58481, entryRaw) ∈ Pinned.childControlWindows := by decide +kernel

/-- A retained control slice's nonjump prefix fetches at its exact physical positions. -/
theorem control_prefix_fetched (start : Nat) (code : Array Pinned.RawInstruction)
    (member : (start, code) ∈ Pinned.childControlWindows) (width : Nat)
    (widthBound : width ≤ code.size)
    (allowed : (code.extract 0 width).all (fun raw => !raw.isJump) = true)
    (index : Nat) (instruction : Instr)
    (found : ((code.toList.take width).map (·.instruction))[index]? = some instruction) :
    Pinned.program.fetch (gpow (start + index)) = some instruction ∧ instruction.opcode ≠ .jump := by
  have bound : index < width := by
    have := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_map, List.length_take, Array.length_toList,
      Nat.min_eq_left widthBound] at this
    exact this
  have boundRaw : index < code.size := by omega
  have selected : code[index].instruction = instruction := by
    simpa only [List.getElem?_map, List.getElem?_take, bound, ↓reduceIte,
      Array.getElem?_toList, Array.getElem?_eq_getElem boundRaw, Option.map_some,
      Option.some.injEq] using found
  refine ⟨?_, ?_⟩
  · rw [← selected]
    exact control_fetch _ _ member _ _ (Array.getElem?_eq_getElem boundRaw)
  · rw [← selected]
    apply MetaPrefix.nonjump
    have inside : index < (code.extract 0 width).size := by
      simp only [Array.size_extract, Nat.min_eq_left widthBound, Nat.sub_zero]
      exact bound
    have h := Array.all_eq_true.mp allowed index inside
    simpa only [Array.getElem_extract, Nat.zero_add, Bool.not_eq_true'] using h

/-- The five instructions preceding the count branch have their exact nonjump fetches. -/
theorem entry_fetched (index : Nat) (instruction : Instr)
    (found : ((entryRaw.toList.take 5).map (·.instruction))[index]? = some instruction) :
    Pinned.program.fetch (gpow (58481 + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  control_prefix_fetched 58481 entryRaw entry_member 5 (by decide)
    (by simp only [← Array.all_toList]; decide +kernel) index instruction found

/-- The actual nonempty count branch reaches the split setup in the original frame after six transitions. -/
theorem nonempty_entry {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (count : E)
    (input : image.read (fp * gpow 6) = some count) (nonempty : count ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58481, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ remaining, steps = 6 + remaining ∧
      image.read (fp * gpow 22) = some 1 ∧
      image.read (fp * gpow 25) = some (ofK fp) ∧
      run Pinned.program image remaining ⟨gpow 58496, fp⟩ = some (Regs.final Pinned.program) := by
  have before : 58481 + ((entryRaw.toList.take 5).map (·.instruction)).length < 2 ^ 19 - 1 := by decide +kernel
  have equations := (prefixFacts_sound Pinned.program image _ 58481 steps fp before entry_fetched execution).1
  obtain ⟨literal, oneRead, oneValue⟩ := equations ⟨.local (gpow 22), .constant 1⟩ (List.mem_of_getElem? (show (prefixFacts 58481 ((entryRaw.toList.take 5).map (·.instruction))).1[0]? = some _ from rfl))
  have one : image.read (fp * gpow 22) = some 1 := oneRead.trans oneValue.symm
  obtain ⟨value, branchRead, sum⟩ := equations
    ⟨.local (gpow 23), .add (.local (gpow 6)) (.local (gpow 22))⟩ (List.mem_of_getElem? (show (prefixFacts 58481 ((entryRaw.toList.take 5).map (·.instruction))).1[1]? = some _ from rfl))
  change (image.read (fp * gpow 6) >>= fun a => image.read (fp * gpow 22) >>= fun b => some (a + b)) = some value at sum
  simp only [input, one] at sum
  have condition : image.read (fp * gpow 23) = some (count + 1) :=
    branchRead.trans (congrArg some (Option.some.inj sum).symm)
  obtain ⟨saved, savedRead, savedValue⟩ := equations
    ⟨.load (.local (gpow 24)) 1, .frame 1⟩ (List.mem_of_getElem? (show (prefixFacts 58481 ((entryRaw.toList.take 5).map (·.instruction))).1[2]? = some _ from rfl))
  have savedExact : (Term.load (.local (gpow 24)) 1).eval image.read fp = some (ofK fp) := by
    simpa only [Term.eval, mul_one] using savedRead.trans savedValue.symm
  obtain ⟨copied, copiedRead, frameRead⟩ := equations
    ⟨.load (.local (gpow 24)) 1, .local (gpow 25)⟩ (List.mem_of_getElem? (show (prefixFacts 58481 ((entryRaw.toList.take 5).map (·.instruction))).1[3]? = some _ from rfl))
  have frame : image.read (fp * gpow 25) = some (ofK fp) :=
    frameRead.trans (copiedRead.symm.trans savedExact)
  obtain ⟨destination, destinationRead, destinationValue⟩ := equations
    ⟨.local (gpow 26), .constant (ofK (gpow 58496))⟩ (by
      have literal : E.ofLimbs (K.ofBits 13673339276329730340) 0 0 = ofK (gpow 58496) := by decide +kernel
      exact List.mem_of_getElem? (show (prefixFacts 58481 ((entryRaw.toList.take 5).map (·.instruction))).1[4]? = some _ from by
        change some (Equation.mk (.local (gpow 26)) (.constant (E.ofLimbs (K.ofBits 13673339276329730340) 0 0))) = _
        rw [literal]))
  have target : image.read (fp * gpow 26) = some (ofK (gpow 58496)) := destinationRead.trans destinationValue.symm
  obtain ⟨afterPrefix, width, _, suffix⟩ := linearPrefix_split Pinned.program image _ 58481 steps fp before entry_fetched execution
  have branchFetch : Pinned.program.fetch (gpow 58486) = some (.jump (gpow 23) (gpow 26) (gpow 25)) :=
    control_fetch _ _ entry_member 5 (.jump 23 26 25) rfl
  have countBranch : count + 1 ≠ 0 := by
    intro zero
    have equal : count = 1 := by
      have h := congrArg (fun x : E => x + 1) zero
      simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using h
    exact nonempty equal
  obtain ⟨remaining, jumpWidth, reached⟩ := BranchStep.jump_split Pinned.program image (gpow 58486) fp afterPrefix
    (gpow 23) (gpow 26) (gpow 25) (gpow 58496) fp (count + 1)
    (beforeSentinel Pinned.program 58486 fp (by decide)) branchFetch condition countBranch target frame suffix
  exact ⟨remaining, by change steps = 5 + afterPrefix at width; omega, one, frame, reached⟩

end LeanVmSecurity.Recursion.GuestReader.ChildPath
