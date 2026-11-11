/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildPath
public import LeanVmSecurity.Recursion.Guest.MonoRegion

/-! The mono big-block call preserves its original coverage pointer in the actual execution image. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MonoCall
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation LeanVmSecurity.Recursion.Translation.Dsl

/-- The exact mono entry through its first conditional loop call. -/
def entryRaw : Array Pinned.RawInstruction := #[
    .mul 6 7 11,
    .set 12 2 0 0,
    .mul 11 12 13,
    .mul 13 13 14,
    .mul 14 13 15,
    .mul 15 15 16,
    .mul 16 13 17,
    .mul 17 17 18,
    .mul 18 13 19,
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
    .deref 20 13 3 .cell,
    .deref 20 14 2 .cell,
    .set 22 1 0 0,
    .xor 22 6 23,
    .set 25 3163934720813492799 0 0,
    .deref 24 2 22 .cell,
    .deref 24 3 6 .cell,
    .deref 24 4 20 .cell,
    .deref 24 5 4 .cell,
    .deref 24 6 24 .cell,
    .deref 24 1 0 .fp,
    .deref 24 0 0 .pc,
    .jump 23 25 24]

/-- The mono entry is retained by the existing concrete bytecode import check. -/
theorem entry_member : (58633, entryRaw) ∈ Pinned.childControlWindows := by decide +kernel

/-- The actual nonjump prefix initializes the record and prepares the first loop frame. -/
def code : List Instr := (entryRaw.toList.take 35).map (·.instruction)

/-- Every mono initialization instruction has its exact pinned fetch. -/
theorem fetched (index : Nat) (instruction : Instr) (found : code[index]? = some instruction) :
    Pinned.program.fetch (gpow (58633 + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  ChildPath.control_prefix_fetched 58633 entryRaw entry_member 35 (by decide)
    (by simp only [← Array.all_toList]; decide +kernel) index instruction found

/-- The mono entry's complete initialization facts come from its actual successful VM run. -/
theorem equations_of_run {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∀ equation ∈ (prefixFacts 58633 code).1, equation.Holds image.read fp :=
  (prefixFacts_sound Pinned.program image code 58633 steps fp (by change 58633 + 35 < 2 ^ 19 - 1; decide)
    fetched execution).1

/-- A successful frame-relative indirect read fixes the actual scalar frame pointer. -/
private theorem pointer_of_load (read : K → Option E) (fp localOffset offset : K) (word : E)
    (accessed : (Term.load (.local localOffset) offset).eval read fp = some word) :
    ∃ frame, read (fp * localOffset) = some (ofK frame) := by
  obtain ⟨pointer, pointerRead, tail⟩ := Option.bind_eq_some_iff.mp accessed
  have inside : IsInK pointer := by
    by_contra missing
    simp only [guard, missing, ↓reduceIte] at tail
    contradiction
  obtain ⟨frame, same⟩ := (isInK_iff _).mp inside
  exact ⟨frame, same ▸ pointerRead⟩

/-- A nonempty big-block count takes the actual mono loop call with counter one and the original record. -/
theorem bigs_call {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (bigs : E)
    (count : image.read (fp * gpow 6) = some bigs) (nonempty : bigs ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ (remaining : Nat) (callee : K) (chain region : E),
      steps = 36 + remaining ∧
      image.read (fp * gpow 3) = some region ∧
      image.read (fp * gpow 20) = some chain ∧
      image.read (callee * gpow 2) = some 1 ∧
      image.read (callee * gpow 4) = some chain ∧
      (Term.load (.local (gpow 20)) (gpow 13)).eval image.read fp = some region ∧
      run Pinned.program image remaining ⟨gpow 300310, callee⟩ = some (Regs.final Pinned.program) := by
  have equations := equations_of_run image steps fp execution
  obtain ⟨region, stored, regionRead⟩ := equations
    ⟨.load (.local (gpow 20)) (gpow 13), .local (gpow 3)⟩
    (List.mem_of_getElem? (show (prefixFacts 58633 code).1[23]? = some _ from rfl))
  obtain ⟨one, oneRead, oneValue⟩ := equations ⟨.local (gpow 22), .constant 1⟩
    (List.mem_of_getElem? (show (prefixFacts 58633 code).1[25]? = some _ from rfl))
  have oneAt : image.read (fp * gpow 22) = some 1 := oneRead.trans oneValue.symm
  obtain ⟨value, conditionRead, addition⟩ := equations
    ⟨.local (gpow 23), .add (.local (gpow 22)) (.local (gpow 6))⟩
    (List.mem_of_getElem? (show (prefixFacts 58633 code).1[26]? = some _ from rfl))
  change (image.read (fp * gpow 22) >>= fun a => image.read (fp * gpow 6) >>= fun b => some (a + b)) = some value at addition
  rw [oneAt] at addition
  change (image.read (fp * gpow 6) >>= fun b => some (1 + b)) = some value at addition
  rw [count] at addition
  have condition : image.read (fp * gpow 23) = some (1 + bigs) :=
    conditionRead.trans (congrArg some (Option.some.inj addition).symm)
  obtain ⟨target, targetRead, targetValue⟩ := equations
    ⟨.local (gpow 25), .constant (ofK (gpow 300310))⟩ (by
      have literal : E.ofLimbs (K.ofBits 3163934720813492799) 0 0 = ofK (gpow 300310) := by decide +kernel
      exact List.mem_of_getElem? (show (prefixFacts 58633 code).1[27]? = some _ from by
        change some (Equation.mk (.local (gpow 25)) (.constant (E.ofLimbs (K.ofBits 3163934720813492799) 0 0))) = _
        rw [literal]))
  have destination : image.read (fp * gpow 25) = some (ofK (gpow 300310)) := targetRead.trans targetValue.symm
  obtain ⟨counter, counterRead, counterValue⟩ := equations
    ⟨.load (.local (gpow 24)) (gpow 2), .local (gpow 22)⟩
    (List.mem_of_getElem? (show (prefixFacts 58633 code).1[28]? = some _ from rfl))
  have counterAt : (Term.load (.local (gpow 24)) (gpow 2)).eval image.read fp = some 1 :=
    counterRead.trans (counterValue.symm.trans oneAt)
  obtain ⟨callee, pointer⟩ := pointer_of_load image.read fp (gpow 24) (gpow 2) 1 counterAt
  have firstCounter : image.read (callee * gpow 2) = some 1 := by
    have converted := Term.cell_sound (.local (gpow 24)) (gpow 2) image.read fp callee pointer
    change (Term.load (.local (gpow 24)) (gpow 2)).eval image.read fp = _ at converted
    exact converted.symm.trans counterAt
  obtain ⟨chain, chainArgument, chainRead⟩ := equations
    ⟨.load (.local (gpow 24)) (gpow 4), .local (gpow 20)⟩
    (List.mem_of_getElem? (show (prefixFacts 58633 code).1[30]? = some _ from rfl))
  have firstChain : image.read (callee * gpow 4) = some chain := by
    have converted := Term.cell_sound (.local (gpow 24)) (gpow 4) image.read fp callee pointer
    change (Term.load (.local (gpow 24)) (gpow 4)).eval image.read fp = _ at converted
    exact converted.symm.trans chainArgument
  have conditionNonzero : 1 + bigs ≠ 0 := by
    intro zero
    have equal : bigs = 1 := by
      have h := congrArg (fun x : E => 1 + x) zero
      simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] using h
    exact nonempty equal
  obtain ⟨afterPrefix, width, _, suffix⟩ := linearPrefix_split Pinned.program image code 58633 steps fp
    (by change 58633 + 35 < 2 ^ 19 - 1; decide) fetched execution
  have branchFetch : Pinned.program.fetch (gpow 58668) = some (.jump (gpow 23) (gpow 25) (gpow 24)) :=
    ChildPath.control_fetch _ _ entry_member 35 (.jump 23 25 24) rfl
  obtain ⟨remaining, jumpWidth, reached⟩ := BranchStep.jump_split Pinned.program image (gpow 58668) fp afterPrefix
    (gpow 23) (gpow 25) (gpow 24) (gpow 300310) callee (1 + bigs)
    (beforeSentinel Pinned.program 58668 fp (by decide)) branchFetch condition conditionNonzero destination pointer suffix
  exact ⟨remaining, callee, chain, region, by change steps = 35 + afterPrefix at width; omega,
    regionRead, chainRead, firstCounter, firstChain, stored, reached⟩

/-- A nonempty mono big-block execution certifies the original region parameter without source premises. -/
theorem bigs_region {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (steps : Nat) (fp : K) (bigs : E)
    (count : image.read (fp * gpow 6) = some bigs) (nonempty : bigs ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨remaining, callee, chain, region, _, regionRead, chainRead, counter, calleeChain, stored, reached⟩ :=
    bigs_call image steps fp bigs count nonempty execution
  obtain ⟨actual, accessed, group⟩ := MonoRegion.bigs_first_group image small remaining callee counter reached
  have original : (Term.load (.local (gpow 4)) (gpow 13)).eval image.read callee = some region := by
    change (image.read (callee * gpow 4) >>= _) = some region
    change (image.read (fp * gpow 20) >>= _) = some region at stored
    rw [calleeChain]
    rw [show image.read (fp * gpow 20) = some chain from chainRead] at stored
    exact stored
  have same : actual = region := Option.some.inj (accessed.symm.trans original)
  exact ⟨region, regionRead, same ▸ group⟩

end LeanVmSecurity.Recursion.GuestReader.MonoCall
