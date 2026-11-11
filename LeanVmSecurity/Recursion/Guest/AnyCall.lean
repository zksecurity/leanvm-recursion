/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildEncoding

/-! The any encoding's first actual coverage mark certifies the original region pointer. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.AnyCall
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation LeanVmSecurity.Recursion.Translation.Dsl

/-- The actual any initialization and big-block loop setup. -/
def bigsRaw : Array Pinned.RawInstruction := #[
  .set 11 2 0 0,
  .mul 12 11 5,
  .mul 6 7 13,
  .mul 13 11 14,
  .mul 14 14 15,
  .mul 15 14 16,
  .mul 16 16 17,
  .mul 17 17 18,
  .mul 18 14 19,
  .set 21 0 0 0,
  .deref 20 0 21 .cell,
  .deref 20 1 21 .cell,
  .deref 20 2 21 .cell,
  .deref 20 3 21 .cell,
  .deref 20 4 21 .cell,
  .deref 20 5 21 .cell,
  .deref 20 6 21 .cell,
  .deref 20 7 21 .cell,
  .deref 20 8 21 .cell,
  .deref 20 9 21 .cell,
  .deref 20 10 21 .cell,
  .deref 20 11 21 .cell,
  .deref 20 12 21 .cell,
  .set 22 1 0 0,
  .xor 22 6 23,
  .set 25 6935522097415311707 0 0,
  .deref 24 2 22 .cell,
  .deref 24 3 6 .cell,
  .deref 24 4 20 .cell,
  .deref 24 5 2 .cell,
  .deref 24 6 3 .cell,
  .deref 24 7 4 .cell,
  .deref 24 8 12 .cell,
  .deref 24 9 24 .cell,
  .deref 24 1 0 .fp,
  .deref 24 0 0 .pc,
  .jump 23 25 24]

/-- The actual any groups-loop setup after skipping empty big blocks. -/
def groupsRaw : Array Pinned.RawInstruction := #[
  .mul 6 6 26,
  .mul 26 6 27,
  .mul 27 27 28,
  .mul 28 28 29,
  .mul 29 6 30,
  .mul 20 30 31,
  .mul 26 26 32,
  .mul 32 32 33,
  .mul 33 33 34,
  .mul 34 6 35,
  .mul 35 35 36,
  .mul 36 36 37,
  .mul 37 37 38,
  .mul 4 38 39,
  .xor 22 7 40,
  .set 42 17383503484699140766 0 0,
  .deref 41 2 22 .cell,
  .deref 41 3 7 .cell,
  .deref 41 4 31 .cell,
  .deref 41 5 2 .cell,
  .deref 41 6 3 .cell,
  .deref 41 7 39 .cell,
  .deref 41 8 12 .cell,
  .deref 41 9 41 .cell,
  .deref 41 1 0 .fp,
  .deref 41 0 0 .pc,
  .jump 40 42 41]

/-- The actual any big-loop prefix through its first coverage mark. -/
def bigsLoopRaw : Array Pinned.RawInstruction := #[
  .mul 2 2 10,
  .mul 10 2 11,
  .mul 11 11 12,
  .mul 12 12 13,
  .mul 13 2 14,
  .mul 4 14 15,
  .mul 10 10 560,
  .mul 560 560 561,
  .mul 561 561 562,
  .mul 562 2 563,
  .mul 563 563 564,
  .mul 564 564 565,
  .mul 565 565 566,
  .mul 7 566 567,
  .deref 568 0 570 .cell,
  .mul 568 569 8,
  .deref 569 0 571 .cell,
  .mul 6 568 572,
  .deref 572 0 567 .cell]

/-- The actual any groups-loop prefix through its first coverage mark. -/
def groupsLoopRaw : Array Pinned.RawInstruction := #[
  .mul 2 2 10,
  .mul 10 2 11,
  .mul 11 11 12,
  .mul 12 12 13,
  .mul 13 2 14,
  .mul 4 14 15,
  .mul 10 10 84,
  .mul 84 84 85,
  .mul 85 85 86,
  .mul 86 2 87,
  .mul 7 87 88,
  .deref 89 0 91 .cell,
  .mul 89 90 8,
  .deref 90 0 92 .cell,
  .mul 6 89 93,
  .deref 93 0 88 .cell]

/-- Each first-mark loop prefix belongs to the exact imported control windows. -/
theorem loop_member (groups : Bool) :
    ((if groups then 297128 else 294662), (if groups then groupsLoopRaw else bigsLoopRaw)) ∈ Pinned.childControlWindows := by
  cases groups <;> decide +kernel

/-- A successful any loop reaches its actual first coverage mark without changing its frame. -/
theorem loop_region {κ : Nat} (image : MemImage κ) (small : κ < 64) (groups : Bool)
    (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow (if groups then 297128 else 294662), fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 6) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  let start := if groups then 297128 else 294662
  let raw := if groups then groupsLoopRaw else bigsLoopRaw
  let width := if groups then 11 else 14
  let code := (raw.toList.take width).map (·.instruction)
  have before : start + code.length < 2 ^ 19 - 1 := by cases groups <;> decide +kernel
  have fetched := ChildPath.control_prefix_fetched start raw (loop_member groups) width
    (by cases groups <;> decide)
    (by cases groups <;> simp only [← Array.all_toList] <;> decide +kernel)
  obtain ⟨remaining, _, _, suffix⟩ := linearPrefix_split Pinned.program image code start steps fp before fetched execution
  cases groups with
  | false => exact ChildRegionPinned.any_bigs_group image small remaining fp suffix
  | true => exact ChildRegionPinned.any_groups_group image small remaining fp suffix

/-- The two actual any full-block calls use these physical setup positions. -/
def start (groups : Bool) : Nat := if groups then 58580 else 58543

/-- The two actual any full-block calls use these exact loop entry positions. -/
def target (groups : Bool) : Nat := if groups then 297128 else 294662

/-- The two actual any full-block calls use these advised frame cells. -/
def frameOffset (groups : Bool) : Nat := if groups then 41 else 24

/-- The two actual any full-block calls use these condition cells. -/
def conditionOffset (groups : Bool) : Nat := if groups then 40 else 23

/-- The two actual any full-block calls use these count cells. -/
def countOffset (groups : Bool) : Nat := if groups then 7 else 6

/-- The two actual any full-block calls use these destination cells. -/
def targetOffset (groups : Bool) : Nat := if groups then 42 else 25

/-- The two actual any full-block calls have these nonjump setup widths. -/
def width (groups : Bool) : Nat := if groups then 26 else 36

/-- The two actual any full-block calls retain their original raw records. -/
def callRaw (groups : Bool) : Array Pinned.RawInstruction := if groups then groupsRaw else bigsRaw

/-- Both actual any full-block setup slices are bound to the imported program. -/
theorem call_member (groups : Bool) : (start groups, callRaw groups) ∈ Pinned.childControlWindows := by
  cases groups <;> decide +kernel

/-- The actual any setup instructions fetch at their exact physical positions and fall through. -/
theorem call_fetched (groups : Bool) (index : Nat) (instruction : Instr)
    (found : (((callRaw groups).toList.take (width groups)).map (·.instruction))[index]? = some instruction) :
    Pinned.program.fetch (gpow (start groups + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  ChildPath.control_prefix_fetched _ _ (call_member groups) (width groups) (by cases groups <;> decide)
    (by cases groups <;> simp only [← Array.all_toList] <;> decide +kernel) index instruction found

/-- Any setup reads the actual count-plus-one condition and preserves the identical region in the loop frame. -/
theorem setup_of_run {κ : Nat} (image : MemImage κ) (groups : Bool) (steps : Nat) (fp : K) (count : E)
    (one : image.read (fp * gpow 22) = some 1)
    (countAt : image.read (fp * gpow (countOffset groups)) = some count)
    (execution : run Pinned.program image steps ⟨gpow (start groups), fp⟩ = some (Regs.final Pinned.program)) :
    ∃ atJump callee region, steps = width groups + atJump ∧
      image.read (fp * gpow 3) = some region ∧
      image.read (callee * gpow 6) = some region ∧
      image.read (fp * gpow (frameOffset groups)) = some (ofK callee) ∧
      image.read (fp * gpow (conditionOffset groups)) = some (1 + count) ∧
      image.read (fp * gpow (targetOffset groups)) = some (ofK (gpow (target groups))) ∧
      run Pinned.program image atJump ⟨gpow (start groups + width groups), fp⟩ = some (Regs.final Pinned.program) := by
  let code := ((callRaw groups).toList.take (width groups)).map (·.instruction)
  have before : start groups + code.length < 2 ^ 19 - 1 := by cases groups <;> decide +kernel
  have equations := (prefixFacts_sound Pinned.program image code (start groups) steps fp before (call_fetched groups) execution).1
  obtain ⟨value, conditionRead, addition⟩ := equations
    ⟨.local (gpow (conditionOffset groups)), .add (.local (gpow 22)) (.local (gpow (countOffset groups)))⟩
    (List.mem_of_getElem? (show (prefixFacts (start groups) code).1[if groups then 14 else 24]? = some _ from by cases groups <;> rfl))
  change (image.read (fp * gpow 22) >>= fun a => image.read (fp * gpow (countOffset groups)) >>= fun b => some (a + b)) = some value at addition
  rw [one] at addition
  change (image.read (fp * gpow (countOffset groups)) >>= fun b => some (1 + b)) = some value at addition
  rw [countAt] at addition
  have condition : image.read (fp * gpow (conditionOffset groups)) = some (1 + count) :=
    conditionRead.trans (congrArg some (Option.some.inj addition).symm)
  obtain ⟨region, transferred, regionRead⟩ := equations
    ⟨.load (.local (gpow (frameOffset groups))) (gpow 6), .local (gpow 3)⟩
    (List.mem_of_getElem? (show (prefixFacts (start groups) code).1[if groups then 20 else 30]? = some _ from by cases groups <;> rfl))
  obtain ⟨callee, pointer, transferredAt⟩ := ChildSplitCall.load_address image.read fp _ _ _ transferred
  obtain ⟨destination, destinationRead, destinationValue⟩ := equations
    ⟨.local (gpow (targetOffset groups)), .constant (ofK (gpow (target groups)))⟩ (by
      have literal : E.ofLimbs (K.ofBits (if groups then 17383503484699140766 else 6935522097415311707)) 0 0 =
          ofK (gpow (target groups)) := by cases groups <;> decide +kernel
      have selected : (prefixFacts (start groups) code).1[if groups then 15 else 25]? =
          some (Equation.mk (.local (gpow (targetOffset groups)))
            (.constant (E.ofLimbs (K.ofBits (if groups then 17383503484699140766 else 6935522097415311707)) 0 0))) := by
        cases groups <;> rfl
      rw [literal] at selected
      exact List.mem_of_getElem? selected)
  have destination : image.read (fp * gpow (targetOffset groups)) = some (ofK (gpow (target groups))) :=
    destinationRead.trans destinationValue.symm
  obtain ⟨atJump, countWidth, _, suffix⟩ := linearPrefix_split Pinned.program image code (start groups) steps fp before (call_fetched groups) execution
  have codeLength : code.length = width groups := by cases groups <;> rfl
  rw [codeLength] at countWidth suffix
  exact ⟨atJump, callee, region, countWidth, regionRead, transferredAt, pointer, condition, destination, suffix⟩

/-- A nonempty any full-block count reaches its actual loop and certifies the original coverage pointer. -/
theorem call_region {κ : Nat} (image : MemImage κ) (small : κ < 64) (groups : Bool)
    (steps : Nat) (fp : K) (count : E)
    (one : image.read (fp * gpow 22) = some 1)
    (countAt : image.read (fp * gpow (countOffset groups)) = some count) (nonempty : count ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow (start groups), fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨atJump, callee, region, _, regionAt, calleeRegion, pointer, condition, destination, suffix⟩ :=
    setup_of_run image groups steps fp count one countAt execution
  have nonzero : 1 + count ≠ 0 := by
    intro zero
    have equal : count = 1 := by
      have h := congrArg (fun x : E => 1 + x) zero
      simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] using h
    exact nonempty equal
  have notFinal := beforeSentinel Pinned.program (start groups + width groups) fp (by cases groups <;> decide)
  have fetched : Pinned.program.fetch (gpow (start groups + width groups)) =
      some (.jump (gpow (conditionOffset groups)) (gpow (targetOffset groups)) (gpow (frameOffset groups))) :=
    ChildPath.control_fetch _ _ (call_member groups) (width groups)
      (.jump (conditionOffset groups) (targetOffset groups) (frameOffset groups)) (by cases groups <;> rfl)
  obtain ⟨remaining, _, reached⟩ := BranchStep.jump_split Pinned.program image (gpow (start groups + width groups)) fp atJump
    (gpow (conditionOffset groups)) (gpow (targetOffset groups)) (gpow (frameOffset groups)) (gpow (target groups)) callee (1 + count)
    notFinal fetched condition nonzero destination pointer suffix
  obtain ⟨actual, actualAt, group⟩ := loop_region image small groups remaining callee reached
  have same : actual = region := Option.some.inj (actualAt.symm.trans calleeRegion)
  exact ⟨region, regionAt, same ▸ group⟩

/-- Actual any initialization establishes its literal one before testing the big-block count. -/
theorem one_of_run {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow 58543, fp⟩ = some (Regs.final Pinned.program)) :
    image.read (fp * gpow 22) = some 1 := by
  have equations := (prefixFacts_sound Pinned.program image ((bigsRaw.toList.take 36).map (·.instruction)) 58543 steps fp
    (by change 58543 + 36 < 2 ^ 19 - 1; decide) (call_fetched false) execution).1
  obtain ⟨value, stored, literal⟩ := equations ⟨.local (gpow 22), .constant 1⟩
    (List.mem_of_getElem? (show (prefixFacts 58543 ((bigsRaw.toList.take 36).map (·.instruction))).1[23]? = some _ from rfl))
  exact stored.trans literal.symm

/-- A nonempty any big-block count proves the original region's group membership from actual execution. -/
theorem bigs_region {κ : Nat} (image : MemImage κ) (small : κ < 64) (steps : Nat) (fp : K) (bigs : E)
    (count : image.read (fp * gpow 6) = some bigs) (nonempty : bigs ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58543, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 :=
  call_region image small false steps fp bigs (one_of_run image steps fp execution) count nonempty execution

/-- Empty big blocks fall through to the actual any groups setup in the identical frame. -/
theorem empty_bigs {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (count : image.read (fp * gpow 6) = some 1)
    (execution : run Pinned.program image steps ⟨gpow 58543, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ remaining, steps = 37 + remaining ∧ image.read (fp * gpow 22) = some 1 ∧
      run Pinned.program image remaining ⟨gpow 58580, fp⟩ = some (Regs.final Pinned.program) := by
  have one := one_of_run image steps fp execution
  obtain ⟨atJump, _, _, prefixWidth, _, _, _, condition, _, suffix⟩ := setup_of_run image false steps fp 1 one count execution
  have zero : image.read (fp * gpow 23) = some 0 := by
    simpa only [conditionOffset, Bool.false_eq_true, ↓reduceIte, CharTwo.add_self_eq_zero] using condition
  obtain ⟨remaining, jumpWidth, reached⟩ := ChildEncoding.untaken_split Pinned.program image (gpow 58579) fp atJump
    (gpow 23) (gpow 25) (gpow 24) (beforeSentinel Pinned.program 58579 fp (by decide))
    (ChildPath.control_fetch _ _ (call_member false) 36 (.jump 23 25 24) rfl) zero suffix
  refine ⟨remaining, by change steps = 36 + atJump at prefixWidth; omega, one, ?_⟩
  have next : Regs.next ⟨gpow 58579, fp⟩ = ⟨gpow 58580, fp⟩ := by simp only [Regs.next, ← gpow_succ]
  exact next ▸ reached

/-- Empty any big blocks and nonempty groups certify the original region from the actual groups mark. -/
theorem groups_region {κ : Nat} (image : MemImage κ) (small : κ < 64) (steps : Nat) (fp : K) (groups : E)
    (empty : image.read (fp * gpow 6) = some 1)
    (count : image.read (fp * gpow 7) = some groups) (nonempty : groups ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58543, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨remaining, _, one, suffix⟩ := empty_bigs image steps fp empty execution
  exact call_region image small true remaining fp groups one count nonempty suffix

end LeanVmSecurity.Recursion.GuestReader.AnyCall
