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

/-- An empty big-block count falls through in the original frame with its initialized coverage record. -/
theorem empty_bigs {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (empty : image.read (fp * gpow 6) = some 1)
    (execution : run Pinned.program image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ (remaining : Nat) (chain region : E), steps = 36 + remaining ∧
      image.read (fp * gpow 3) = some region ∧ image.read (fp * gpow 20) = some chain ∧
      image.read (fp * gpow 22) = some 1 ∧
      (Term.load (.local (gpow 20)) (gpow 13)).eval image.read fp = some region ∧
      run Pinned.program image remaining ⟨gpow 58669, fp⟩ = some (Regs.final Pinned.program) := by
  have equations := equations_of_run image steps fp execution
  obtain ⟨region, stored, regionRead⟩ := equations
    ⟨.load (.local (gpow 20)) (gpow 13), .local (gpow 3)⟩
    (List.mem_of_getElem? (show (prefixFacts 58633 code).1[23]? = some _ from rfl))
  obtain ⟨chain, chainRead, _⟩ := Option.bind_eq_some_iff.mp stored
  obtain ⟨one, oneRead, oneValue⟩ := equations ⟨.local (gpow 22), .constant 1⟩
    (List.mem_of_getElem? (show (prefixFacts 58633 code).1[25]? = some _ from rfl))
  have oneAt : image.read (fp * gpow 22) = some 1 := oneRead.trans oneValue.symm
  obtain ⟨value, conditionRead, addition⟩ := equations
    ⟨.local (gpow 23), .add (.local (gpow 22)) (.local (gpow 6))⟩
    (List.mem_of_getElem? (show (prefixFacts 58633 code).1[26]? = some _ from rfl))
  change (image.read (fp * gpow 22) >>= fun a => image.read (fp * gpow 6) >>= fun b => some (a + b)) = some value at addition
  rw [oneAt] at addition
  change (image.read (fp * gpow 6) >>= fun b => some (1 + b)) = some value at addition
  rw [empty] at addition
  have zero : value = 0 := by simpa only [CharTwo.add_self_eq_zero] using (Option.some.inj addition).symm
  have condition : image.read (fp * gpow 23) = some 0 := zero ▸ conditionRead
  obtain ⟨afterPrefix, width, _, suffix⟩ := linearPrefix_split Pinned.program image code 58633 steps fp
    (by change 58633 + 35 < 2 ^ 19 - 1; decide) fetched execution
  have notFinal := beforeSentinel Pinned.program 58668 fp (by decide)
  have branchFetch : Pinned.program.fetch (gpow 58668) = some (.jump (gpow 23) (gpow 25) (gpow 24)) :=
    ChildPath.control_fetch _ _ entry_member 35 (.jump 23 25 24) rfl
  cases afterPrefix with
  | zero => exact False.elim (notFinal (Option.some.inj suffix))
  | succ remaining =>
    change run Pinned.program image (remaining + 1) ⟨gpow 58668, fp⟩ = _ at suffix
    rw [run_succ_of_ne notFinal] at suffix
    obtain ⟨next, head, tail⟩ := Option.bind_eq_some_iff.mp suffix
    have advance := executeJump_untaken image.read ⟨gpow 58668, fp⟩ next _ _ _ condition
      (execute_of_step branchFetch head)
    rw [advance] at tail
    have reached : run Pinned.program image remaining ⟨gpow 58669, fp⟩ = some (Regs.final Pinned.program) := by
      change run Pinned.program image remaining ⟨g * gpow 58668, fp⟩ = _ at tail
      rw [← gpow_succ] at tail
      exact tail
    exact ⟨remaining, chain, region, by change steps = 35 + (remaining + 1) at width; omega,
      regionRead, chainRead, oneAt, stored, reached⟩

/-- The exact mono entry between the big-block loop and small-block loop. -/
def groupsRaw : Array Pinned.RawInstruction := #[
    .mul 6 6 26,
    .mul 26 6 27,
    .mul 27 27 28,
    .mul 28 6 29,
    .mul 29 29 30,
    .mul 30 6 31,
    .mul 20 31 32,
    .xor 22 7 33,
    .set 35 4140930481751108894 0 0,
    .deref 34 2 22 .cell,
    .deref 34 3 7 .cell,
    .deref 34 4 32 .cell,
    .deref 34 5 4 .cell,
    .deref 34 6 34 .cell,
    .deref 34 1 0 .fp,
    .deref 34 0 0 .pc,
    .jump 33 35 34]

/-- The mono small-block setup is retained by the existing concrete bytecode import check. -/
theorem groups_member : (58669, groupsRaw) ∈ Pinned.childControlWindows := by decide +kernel

/-- The nonjump setup before the mono small-block call. -/
def groupsCode : List Instr := (groupsRaw.toList.take 16).map (·.instruction)

/-- The mono small-block setup fetches every retained nonjump instruction. -/
theorem groups_fetched (index : Nat) (instruction : Instr) (found : groupsCode[index]? = some instruction) :
    Pinned.program.fetch (gpow (58669 + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  ChildPath.control_prefix_fetched 58669 groupsRaw groups_member 16 (by decide)
    (by simp only [← Array.all_toList]; decide +kernel) index instruction found

/-- A native multiplication fixes its destination to the product of the actual operand cells. -/
private theorem multiply_read (read : K → Option E) (fp left right destination : K)
    (x y : E) (equation :
      (⟨.local destination, .mul (.local left) (.local right)⟩ : Equation).Holds read fp)
    (first : read (fp * left) = some x) (second : read (fp * right) = some y) :
    read (fp * destination) = some (x * y) := by
  obtain ⟨value, accessed, computed⟩ := equation
  change (read (fp * left) >>= fun a => read (fp * right) >>= fun b => some (a * b)) = some value at computed
  rw [first] at computed
  change (read (fp * right) >>= fun b => some (x * b)) = some value at computed
  rw [second] at computed
  have same : x * y = value := Option.some.inj computed
  exact same.symm ▸ accessed

/-- With no big blocks, a nonempty small-block execution certifies the original mono region parameter. -/
theorem groups_region {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (steps : Nat) (fp : K) (groups : E)
    (empty : image.read (fp * gpow 6) = some 1)
    (count : image.read (fp * gpow 7) = some groups) (nonempty : groups ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨remaining, chain, region, _, regionRead, chainRead, oneAt, stored, continuation⟩ :=
    empty_bigs image steps fp empty execution
  have before : 58669 + groupsCode.length < 2 ^ Pinned.program.logSize - 1 := by
    change 58669 + 16 < 2 ^ 19 - 1; decide
  have equations := (prefixFacts_sound Pinned.program image groupsCode 58669 remaining fp before groups_fetched continuation).1
  have multiply (i left right destination : Nat)
      (selected : (prefixFacts 58669 groupsCode).1[i]? =
        some ⟨.local (gpow destination), .mul (.local (gpow left)) (.local (gpow right))⟩)
      (x y : E) (first : image.read (fp * gpow left) = some x)
      (second : image.read (fp * gpow right) = some y) :
      image.read (fp * gpow destination) = some (x * y) :=
    multiply_read image.read fp _ _ _ x y (equations _ (List.mem_of_getElem? selected)) first second
  have r26 := multiply 0 6 6 26 rfl 1 1 empty empty
  rw [one_mul] at r26
  have r27 := multiply 1 26 6 27 rfl 1 1 r26 empty
  rw [one_mul] at r27
  have r28 := multiply 2 27 27 28 rfl 1 1 r27 r27
  rw [one_mul] at r28
  have r29 := multiply 3 28 6 29 rfl 1 1 r28 empty
  rw [one_mul] at r29
  have r30 := multiply 4 29 29 30 rfl 1 1 r29 r29
  rw [one_mul] at r30
  have r31 := multiply 5 30 6 31 rfl 1 1 r30 empty
  rw [one_mul] at r31
  have mid := multiply 6 20 31 32 rfl chain 1 chainRead r31
  rw [mul_one] at mid
  obtain ⟨value, conditionRead, addition⟩ := equations
    ⟨.local (gpow 33), .add (.local (gpow 22)) (.local (gpow 7))⟩
    (List.mem_of_getElem? (show (prefixFacts 58669 groupsCode).1[7]? = some _ from rfl))
  change (image.read (fp * gpow 22) >>= fun a => image.read (fp * gpow 7) >>= fun b => some (a + b)) = some value at addition
  rw [oneAt] at addition
  change (image.read (fp * gpow 7) >>= fun b => some (1 + b)) = some value at addition
  rw [count] at addition
  have condition : image.read (fp * gpow 33) = some (1 + groups) :=
    conditionRead.trans (congrArg some (Option.some.inj addition).symm)
  obtain ⟨target, targetRead, targetValue⟩ := equations
    ⟨.local (gpow 35), .constant (ofK (gpow 302367))⟩ (by
      have literal : E.ofLimbs (K.ofBits 4140930481751108894) 0 0 = ofK (gpow 302367) := by decide +kernel
      exact List.mem_of_getElem? (show (prefixFacts 58669 groupsCode).1[8]? = some _ from by
        change some (Equation.mk (.local (gpow 35)) (.constant (E.ofLimbs (K.ofBits 4140930481751108894) 0 0))) = _
        rw [literal]))
  have destination : image.read (fp * gpow 35) = some (ofK (gpow 302367)) := targetRead.trans targetValue.symm
  obtain ⟨counter, counterRead, counterValue⟩ := equations
    ⟨.load (.local (gpow 34)) (gpow 2), .local (gpow 22)⟩
    (List.mem_of_getElem? (show (prefixFacts 58669 groupsCode).1[9]? = some _ from rfl))
  have counterAt : (Term.load (.local (gpow 34)) (gpow 2)).eval image.read fp = some 1 :=
    counterRead.trans (counterValue.symm.trans oneAt)
  obtain ⟨callee, pointer⟩ := pointer_of_load image.read fp (gpow 34) (gpow 2) 1 counterAt
  have firstCounter : image.read (callee * gpow 2) = some 1 := by
    have converted := Term.cell_sound (.local (gpow 34)) (gpow 2) image.read fp callee pointer
    change (Term.load (.local (gpow 34)) (gpow 2)).eval image.read fp = _ at converted
    exact converted.symm.trans counterAt
  obtain ⟨base, baseArgument, baseValue⟩ := equations
    ⟨.load (.local (gpow 34)) (gpow 4), .local (gpow 32)⟩
    (List.mem_of_getElem? (show (prefixFacts 58669 groupsCode).1[11]? = some _ from rfl))
  have baseAt : (Term.load (.local (gpow 34)) (gpow 4)).eval image.read fp = some chain :=
    baseArgument.trans (baseValue.symm.trans mid)
  have firstChain : image.read (callee * gpow 4) = some chain := by
    have converted := Term.cell_sound (.local (gpow 34)) (gpow 4) image.read fp callee pointer
    change (Term.load (.local (gpow 34)) (gpow 4)).eval image.read fp = _ at converted
    exact converted.symm.trans baseAt
  have conditionNonzero : 1 + groups ≠ 0 := by
    intro zero
    have equal : groups = 1 := by
      have h := congrArg (fun x : E => 1 + x) zero
      simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] using h
    exact nonempty equal
  obtain ⟨afterPrefix, _, _, suffix⟩ := linearPrefix_split Pinned.program image groupsCode 58669 remaining fp before groups_fetched continuation
  have branchFetch : Pinned.program.fetch (gpow 58685) = some (.jump (gpow 33) (gpow 35) (gpow 34)) :=
    ChildPath.control_fetch _ _ groups_member 16 (.jump 33 35 34) rfl
  obtain ⟨rest, _, reached⟩ := BranchStep.jump_split Pinned.program image (gpow 58685) fp afterPrefix
    (gpow 33) (gpow 35) (gpow 34) (gpow 302367) callee (1 + groups)
    (beforeSentinel Pinned.program 58685 fp (by decide)) branchFetch condition conditionNonzero destination pointer suffix
  obtain ⟨actual, accessed, group⟩ := MonoRegion.groups_first_group image small rest callee firstCounter reached
  have original : (Term.load (.local (gpow 4)) (gpow 13)).eval image.read callee = some region := by
    change (image.read (callee * gpow 4) >>= _) = some region
    change (image.read (fp * gpow 20) >>= _) = some region at stored
    rw [firstChain]
    rw [show image.read (fp * gpow 20) = some chain from chainRead] at stored
    exact stored
  have same : actual = region := Option.some.inj (accessed.symm.trans original)
  exact ⟨region, regionRead, same ▸ group⟩

end LeanVmSecurity.Recursion.GuestReader.MonoCall
