/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildTables
public import LeanVmSecurity.Recursion.Guest.MonoCall

/-! Positive mono residual dispatch reaches a first coverage mark through the initialized target table. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MonoResidual
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation LeanVmSecurity.Recursion.Translation.Dsl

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

/-- Empty big and small block counts fall through to residual dispatch with the original chain and region. -/
theorem empty_groups {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (empty : image.read (fp * gpow 6) = some 1)
    (emptyGroups : image.read (fp * gpow 7) = some 1)
    (execution : run Pinned.program image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ (remaining : Nat) (chain region : E),
      image.read (fp * gpow 3) = some region ∧ image.read (fp * gpow 20) = some chain ∧
      image.read (fp * gpow 32) = some chain ∧ image.read (fp * gpow 22) = some 1 ∧
      (Term.load (.local (gpow 20)) (gpow 13)).eval image.read fp = some region ∧
      run Pinned.program image remaining ⟨gpow 58686, fp⟩ = some (Regs.final Pinned.program) := by
  obtain ⟨remaining, chain, region, _, regionRead, chainRead, oneAt, stored, continuation⟩ :=
    MonoCall.empty_bigs image steps fp empty execution
  have before : 58669 + MonoCall.groupsCode.length < 2 ^ Pinned.program.logSize - 1 := by
    change 58669 + 16 < 2 ^ 19 - 1; decide
  have equations := (prefixFacts_sound Pinned.program image MonoCall.groupsCode 58669 remaining fp before MonoCall.groups_fetched continuation).1
  have multiply (i left right destination : Nat)
      (selected : (prefixFacts 58669 MonoCall.groupsCode).1[i]? =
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
    (List.mem_of_getElem? (show (prefixFacts 58669 MonoCall.groupsCode).1[7]? = some _ from rfl))
  change (image.read (fp * gpow 22) >>= fun a => image.read (fp * gpow 7) >>= fun b => some (a + b)) = some value at addition
  rw [oneAt] at addition
  change (image.read (fp * gpow 7) >>= fun b => some (1 + b)) = some value at addition
  rw [emptyGroups] at addition
  have zero : value = 0 := by simpa only [CharTwo.add_self_eq_zero] using (Option.some.inj addition).symm
  have condition : image.read (fp * gpow 33) = some 0 := zero ▸ conditionRead
  obtain ⟨afterPrefix, _, _, suffix⟩ := linearPrefix_split Pinned.program image MonoCall.groupsCode 58669 remaining fp before MonoCall.groups_fetched continuation
  have notFinal := beforeSentinel Pinned.program 58685 fp (by decide)
  have branchFetch : Pinned.program.fetch (gpow 58685) = some (.jump (gpow 33) (gpow 35) (gpow 34)) :=
    ChildPath.control_fetch _ _ MonoCall.groups_member 16 (.jump 33 35 34) rfl
  cases afterPrefix with
  | zero => exact False.elim (notFinal (Option.some.inj suffix))
  | succ remaining =>
    change run Pinned.program image (remaining + 1) ⟨gpow 58685, fp⟩ = _ at suffix
    rw [run_succ_of_ne notFinal] at suffix
    obtain ⟨next, head, tail⟩ := Option.bind_eq_some_iff.mp suffix
    have advance := executeJump_untaken image.read ⟨gpow 58685, fp⟩ next _ _ _ condition
      (execute_of_step branchFetch head)
    rw [advance] at tail
    have reached : run Pinned.program image remaining ⟨gpow 58686, fp⟩ = some (Regs.final Pinned.program) := by
      change run Pinned.program image remaining ⟨g * gpow 58685, fp⟩ = _ at tail
      rw [← gpow_succ] at tail
      exact tail
    exact ⟨remaining, chain, region, regionRead, chainRead, mid, oneAt, stored, reached⟩

/-- Every positive mono residual helper starts with these two record loads and its first mark. -/
def markRaw : Array Pinned.RawInstruction := #[
  .deref 2 13 91 .cell, .deref 2 14 92 .cell,
  .deref 93 0 94 .cell, .mul 91 93 95, .mul 93 93 96,
  .mul 96 96 97, .mul 92 97 98, .deref 95 0 4 .cell]

/-- The positive residual helper entries all retain the complete first-mark window. -/
theorem mark_member (k : Fin 17) (positive : 0 < k.val) :
    (ChildTables.monoTarget k, markRaw) ∈ Pinned.childMarkWindows := by
  fin_cases k
  · exact False.elim (Nat.not_lt_zero _ positive)
  all_goals decide +kernel

/-- A positive residual helper certifies the coverage pointer in its actual input record. -/
theorem first_group {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (k : Fin 17) (positive : 0 < k.val) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow (ChildTables.monoTarget k), fp⟩ =
      some (Regs.final Pinned.program)) :
    ∃ region, (Term.load (.local (gpow 2)) (gpow 13)).eval image.read fp = some region ∧
      region ^ (2 ^ 64 - 1) = 1 := by
  have member := mark_member k positive
  obtain ⟨region, regionRead, group⟩ := ChildRegionPinned.mark_of_run image small
    (ChildTables.monoTarget k) steps fp markRaw member 93 91 95 94 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) execution
  have before : ChildTables.monoTarget k + (markRaw.toList.map (·.instruction)).length <
      2 ^ Pinned.program.logSize - 1 := by
    have shape := (ChildRegionPinned.window_shape _ _ member).1
    change ChildTables.monoTarget k + 8 < 2 ^ 19 - 1
    change ChildTables.monoTarget k + 8 < 488806 at shape
    omega
  have equations := prefixEquations_sound Pinned.program image (markRaw.toList.map (·.instruction))
    (ChildTables.monoTarget k) steps fp before (ChildRegionPinned.window_fetched _ _ member) execution
  obtain ⟨value, loaded, localRead⟩ := equations
    ⟨.load (.local (gpow 2)) (gpow 13), .local (gpow 91)⟩
    (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem?
      (show (markRaw.toList.map (·.instruction))[0]? = some (.deref (gpow 2) (gpow 13) (gpow 91) .cell) from rfl), rfl⟩)
  exact ⟨region, loaded.trans (localRead.symm.trans regionRead), group⟩

/-- The exact setup and table-selected call for mono residual claims. -/
def setupRaw : Array Pinned.RawInstruction := #[
  .mul 7 7 36, .mul 36 7 37, .mul 37 37 38, .mul 38 7 39,
  .mul 39 39 40, .mul 40 7 41, .mul 32 41 42,
  .deref 45 2 42 .cell, .deref 45 3 3 .cell, .deref 45 4 4 .cell,
  .deref 45 5 5 .cell, .deref 45 1 0 .fp,
  .set 46 6227055702906142924 0 0, .deref 45 0 46 .cell,
  .deref 8 2112 47 .cell, .jump 22 47 45]

/-- Residual setup is retained at its actual mono PC. -/
theorem setup_member : (58686, setupRaw) ∈ Pinned.childControlWindows := by decide +kernel

/-- The residual setup's nonjump instructions. -/
def setupCode : List Instr := (setupRaw.toList.take 15).map (·.instruction)

/-- Each residual setup instruction fetches from the retained pinned slice. -/
theorem setup_fetched (index : Nat) (instruction : Instr) (found : setupCode[index]? = some instruction) :
    Pinned.program.fetch (gpow (58686 + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  ChildPath.control_prefix_fetched 58686 setupRaw setup_member 15 (by decide)
    (by simp only [← Array.all_toList]; decide +kernel) index instruction found

/-- Actual residual dispatch preserves the original record and enters the initialized table target. -/
theorem residual_call {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (k : Fin 17)
    (empty : image.read (fp * gpow 6) = some 1)
    (emptyGroups : image.read (fp * gpow 7) = some 1)
    (count : image.read (fp * gpow 8) = some (ofK (gpow k.val)))
    (table : image.read (gpow (2112 + k.val)) = some (ofK (gpow (ChildTables.monoTarget k))))
    (execution : run Pinned.program image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ (remaining : Nat) (callee : K) (chain region : E),
      image.read (fp * gpow 3) = some region ∧ image.read (fp * gpow 20) = some chain ∧
      image.read (callee * gpow 2) = some chain ∧
      (Term.load (.local (gpow 20)) (gpow 13)).eval image.read fp = some region ∧
      run Pinned.program image remaining ⟨gpow (ChildTables.monoTarget k), callee⟩ =
        some (Regs.final Pinned.program) := by
  obtain ⟨remaining, chain, region, regionRead, chainRead, mid, oneAt, stored, continuation⟩ :=
    empty_groups image steps fp empty emptyGroups execution
  have before : 58686 + setupCode.length < 2 ^ Pinned.program.logSize - 1 := by
    change 58686 + 15 < 2 ^ 19 - 1; decide
  have equations := (prefixFacts_sound Pinned.program image setupCode 58686 remaining fp before setup_fetched continuation).1
  have multiply (i left right destination : Nat)
      (selected : (prefixFacts 58686 setupCode).1[i]? =
        some ⟨.local (gpow destination), .mul (.local (gpow left)) (.local (gpow right))⟩)
      (x y : E) (first : image.read (fp * gpow left) = some x)
      (second : image.read (fp * gpow right) = some y) :
      image.read (fp * gpow destination) = some (x * y) :=
    multiply_read image.read fp _ _ _ x y (equations _ (List.mem_of_getElem? selected)) first second
  have r36 := multiply 0 7 7 36 rfl 1 1 emptyGroups emptyGroups
  rw [one_mul] at r36
  have r37 := multiply 1 36 7 37 rfl 1 1 r36 emptyGroups
  rw [one_mul] at r37
  have r38 := multiply 2 37 37 38 rfl 1 1 r37 r37
  rw [one_mul] at r38
  have r39 := multiply 3 38 7 39 rfl 1 1 r38 emptyGroups
  rw [one_mul] at r39
  have r40 := multiply 4 39 39 40 rfl 1 1 r39 r39
  rw [one_mul] at r40
  have r41 := multiply 5 40 7 41 rfl 1 1 r40 emptyGroups
  rw [one_mul] at r41
  have tail := multiply 6 32 41 42 rfl chain 1 mid r41
  rw [mul_one] at tail
  obtain ⟨base, baseArgument, baseValue⟩ := equations
    ⟨.load (.local (gpow 45)) (gpow 2), .local (gpow 42)⟩
    (List.mem_of_getElem? (show (prefixFacts 58686 setupCode).1[7]? = some _ from rfl))
  have baseAt : (Term.load (.local (gpow 45)) (gpow 2)).eval image.read fp = some chain :=
    baseArgument.trans (baseValue.symm.trans tail)
  obtain ⟨callee, pointer⟩ := pointer_of_load image.read fp (gpow 45) (gpow 2) chain baseAt
  have firstChain : image.read (callee * gpow 2) = some chain := by
    have converted := Term.cell_sound (.local (gpow 45)) (gpow 2) image.read fp callee pointer
    change (Term.load (.local (gpow 45)) (gpow 2)).eval image.read fp = _ at converted
    exact converted.symm.trans baseAt
  obtain ⟨target, tableRead, targetRead⟩ := equations
    ⟨.load (.local (gpow 8)) (gpow 2112), .local (gpow 47)⟩
    (List.mem_of_getElem? (show (prefixFacts 58686 setupCode).1[14]? = some _ from rfl))
  have accessed : (Term.load (.local (gpow 8)) (gpow 2112)).eval image.read fp =
      some (ofK (gpow (ChildTables.monoTarget k))) := by
    have converted := Term.cell_sound (.local (gpow 8)) (gpow 2112) image.read fp (gpow k.val) count
    change (Term.load (.local (gpow 8)) (gpow 2112)).eval image.read fp = _ at converted
    have address : gpow k.val * gpow 2112 = gpow (2112 + k.val) := by
      simp only [gpow, pow_add, mul_comm]
    rw [converted, address]
    exact table
  have destination : image.read (fp * gpow 47) = some (ofK (gpow (ChildTables.monoTarget k))) :=
    targetRead.trans (tableRead.symm.trans accessed)
  obtain ⟨afterPrefix, _, _, suffix⟩ := linearPrefix_split Pinned.program image setupCode 58686 remaining fp before setup_fetched continuation
  have branchFetch : Pinned.program.fetch (gpow 58701) = some (.jump (gpow 22) (gpow 47) (gpow 45)) :=
    ChildPath.control_fetch _ _ setup_member 15 (.jump 22 47 45) rfl
  obtain ⟨rest, _, reached⟩ := BranchStep.jump_split Pinned.program image (gpow 58701) fp afterPrefix
    (gpow 22) (gpow 47) (gpow 45) (gpow (ChildTables.monoTarget k)) callee 1
    (beforeSentinel Pinned.program 58701 fp (by decide)) branchFetch oneAt one_ne_zero destination pointer suffix
  exact ⟨rest, callee, chain, region, regionRead, chainRead, firstChain, stored, reached⟩

/-- A positive residual run certifies the original region from its exact initialized table cell. -/
theorem rest_region_of_table {κ : Nat} (image : MemImage κ) (small : κ < 64) (steps : Nat) (fp : K)
    (k : Fin 17) (positive : 0 < k.val)
    (empty : image.read (fp * gpow 6) = some 1)
    (emptyGroups : image.read (fp * gpow 7) = some 1)
    (count : image.read (fp * gpow 8) = some (ofK (gpow k.val)))
    (table : image.read (gpow (2112 + k.val)) = some (ofK (gpow (ChildTables.monoTarget k))))
    (execution : run Pinned.program image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨remaining, callee, chain, region, regionRead, chainRead, calleeChain, stored, reached⟩ :=
    residual_call image steps fp k empty emptyGroups count table execution
  obtain ⟨actual, accessed, group⟩ := first_group image small k positive remaining callee reached
  have original : (Term.load (.local (gpow 2)) (gpow 13)).eval image.read callee = some region := by
    change (image.read (callee * gpow 2) >>= _) = some region
    change (image.read (fp * gpow 20) >>= _) = some region at stored
    rw [calleeChain]
    rw [show image.read (fp * gpow 20) = some chain from chainRead] at stored
    exact stored
  have same : actual = region := Option.some.inj (accessed.symm.trans original)
  exact ⟨region, regionRead, same ▸ group⟩

/-- A positive residual count certifies the original region using the actual initialized target table. -/
theorem rest_region (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (steps : Nat) (fp : K)
    (k : Fin 17) (positive : 0 < k.val)
    (empty : trace.image.read (fp * gpow 6) = some 1)
    (emptyGroups : trace.image.read (fp * gpow 7) = some 1)
    (count : trace.image.read (fp * gpow 8) = some (ofK (gpow k.val)))
    (execution : run Pinned.program trace.image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, trace.image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  exact rest_region_of_table trace.image (lt_of_le_of_lt valid.1.2.1 (by decide)) steps fp k positive
    empty emptyGroups count (ChildTables.mono_of_valid input trace valid k) execution

/-- Every nonempty mono run certifies its original region from memory bounds and the initialized residual table. -/
theorem region_of_tables {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (tables : ∀ k : Fin 17, image.read (gpow (2112 + k.val)) = some (ofK (gpow (ChildTables.monoTarget k))))
    (steps : Nat) (fp : K) (bigs groups rest : E)
    (bigsRead : image.read (fp * gpow 6) = some bigs)
    (groupsRead : image.read (fp * gpow 7) = some groups)
    (restRead : image.read (fp * gpow 8) = some rest)
    (nonempty : bigs ≠ 1 ∨ groups ≠ 1 ∨ rest ≠ 1)
    (bounded : ∃ r < 17, rest = ofK (gpow r))
    (execution : run Pinned.program image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  have small : κ < 64 := lt_of_le_of_lt memoryBound (by decide)
  by_cases bigsEmpty : bigs = 1
  · subst bigs
    by_cases groupsEmpty : groups = 1
    · subst groups
      have restNonempty : rest ≠ 1 := nonempty.resolve_left (not_not.mpr rfl) |>.resolve_left (not_not.mpr rfl)
      obtain ⟨r, bound, equal⟩ := bounded
      have positive : 0 < r := by
        by_contra missing
        have zero : r = 0 := by omega
        rw [zero] at equal
        exact restNonempty (equal.trans (by decide +kernel))
      exact rest_region_of_table image small steps fp ⟨r, bound⟩ positive bigsRead groupsRead
        (restRead.trans (congrArg some equal)) (tables ⟨r, bound⟩) execution
    · exact MonoCall.groups_region image small steps fp groups bigsRead groupsRead groupsEmpty execution
  · exact MonoCall.bigs_region image small steps fp bigs bigsRead bigsEmpty execution

/-- Every nonempty mono child-list run certifies its original coverage region from actual execution. -/
theorem region (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (steps : Nat) (fp : K) (bigs groups rest : E)
    (bigsRead : trace.image.read (fp * gpow 6) = some bigs)
    (groupsRead : trace.image.read (fp * gpow 7) = some groups)
    (restRead : trace.image.read (fp * gpow 8) = some rest)
    (nonempty : bigs ≠ 1 ∨ groups ≠ 1 ∨ rest ≠ 1)
    (bounded : ∃ r < 17, rest = ofK (gpow r))
    (execution : run Pinned.program trace.image steps ⟨gpow 58633, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, trace.image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  exact region_of_tables trace.image valid.1.2.1 (ChildTables.mono_of_valid input trace valid)
    steps fp bigs groups rest bigsRead groupsRead restRead nonempty bounded execution

end LeanVmSecurity.Recursion.GuestReader.MonoResidual
