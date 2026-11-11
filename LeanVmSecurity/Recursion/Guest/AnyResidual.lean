/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.AnyCall
public import LeanVmSecurity.Recursion.Guest.ChildTables

/-! The any residual path uses its actual initialized dispatch target and first coverage mark. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.AnyResidual
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation LeanVmSecurity.Recursion.Translation.Dsl

/-- Every positive any residual specialization begins with this exact first coverage mark. -/
def markRaw : Array Pinned.RawInstruction := #[
  .deref 90 0 92 .cell, .mul 90 91 6, .deref 91 0 93 .cell,
  .mul 4 90 94, .deref 94 0 5 .cell]

/-- All sixteen positive residual targets retain the identical first-mark instructions. -/
theorem mark_member (k : Fin 17) (positive : 0 < k.val) :
    (ChildTables.anyTarget k, markRaw) ∈ Pinned.childMarkWindows := by
  have nonzero : k.val ≠ 0 := by omega
  fin_cases k <;> first | exact False.elim (nonzero rfl) | decide +kernel

/-- Any actual positive residual specialization certifies its original region pointer. -/
theorem mark_region {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (k : Fin 17) (positive : 0 < k.val) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow (ChildTables.anyTarget k), fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 4) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  apply ChildRegionPinned.mark_of_run image small _ steps fp markRaw (mark_member k positive)
    90 4 94 92 5 ?_ ?_ ?_ execution
  all_goals decide +kernel

/-- Empty groups fall through to the actual residual setup in the identical caller frame. -/
theorem empty_groups {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (one : image.read (fp * gpow 22) = some 1)
    (count : image.read (fp * gpow 7) = some 1)
    (execution : run Pinned.program image steps ⟨gpow 58580, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ remaining, steps = 27 + remaining ∧
      run Pinned.program image remaining ⟨gpow 58607, fp⟩ = some (Regs.final Pinned.program) := by
  obtain ⟨atJump, _, _, prefixWidth, _, _, _, condition, _, suffix⟩ :=
    AnyCall.setup_of_run image true steps fp 1 one count execution
  have zero : image.read (fp * gpow 40) = some 0 := by
    simpa only [AnyCall.conditionOffset, Bool.true_eq, ↓reduceIte, CharTwo.add_self_eq_zero] using condition
  obtain ⟨remaining, jumpWidth, reached⟩ := ChildEncoding.untaken_split Pinned.program image (gpow 58606) fp atJump
    (gpow 40) (gpow 42) (gpow 41) (beforeSentinel Pinned.program 58606 fp (by decide))
    (ChildPath.control_fetch _ _ (AnyCall.call_member true) 26 (.jump 40 42 41) rfl) zero suffix
  refine ⟨remaining, by change steps = 26 + atJump at prefixWidth; omega, ?_⟩
  have next : Regs.next ⟨gpow 58606, fp⟩ = ⟨gpow 58607, fp⟩ := by simp only [Regs.next, ← gpow_succ]
  exact next ▸ reached

/-- The residual setup copies its original region and obtains its destination from the actual global table. -/
def dispatchRaw : Array Pinned.RawInstruction := #[
  .mul 7 7 43,
  .mul 43 7 44,
  .mul 44 44 45,
  .mul 45 45 46,
  .mul 46 7 47,
  .mul 31 47 48,
  .mul 43 43 51,
  .mul 51 51 52,
  .mul 52 52 53,
  .mul 53 7 54,
  .mul 39 54 55,
  .deref 56 2 48 .cell,
  .deref 56 3 2 .cell,
  .deref 56 4 3 .cell,
  .deref 56 5 55 .cell,
  .deref 56 6 12 .cell,
  .deref 56 1 0 .fp,
  .set 57 13746879366235310297 0 0,
  .deref 56 0 57 .cell,
  .deref 8 2095 58 .cell,
  .jump 22 58 56]

/-- The actual residual setup is bound to its exact physical instructions. -/
theorem dispatch_member : (58607, dispatchRaw) ∈ Pinned.childControlWindows := by decide +kernel

/-- The actual residual setup has twenty exact nonjump instructions before its dispatch. -/
theorem dispatch_fetched (index : Nat) (instruction : Instr)
    (found : ((dispatchRaw.toList.take 20).map (·.instruction))[index]? = some instruction) :
    Pinned.program.fetch (gpow (58607 + index)) = some instruction ∧ instruction.opcode ≠ .jump :=
  ChildPath.control_prefix_fetched _ _ dispatch_member 20 (by decide)
    (by simp only [← Array.all_toList]; decide +kernel) index instruction found

/-- Actual initialized dispatch and a positive bounded residual reach the first mark for the same region. -/
theorem dispatch_region_of_table {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (table : ∀ k : Fin 17, image.read (gpow (2095 + k.val)) = some (ofK (gpow (ChildTables.anyTarget k))))
    (steps : Nat) (fp : K)
    (k : Fin 17) (positive : 0 < k.val)
    (one : image.read (fp * gpow 22) = some 1)
    (rest : image.read (fp * gpow 8) = some (ofK (gpow k.val)))
    (execution : run Pinned.program image steps ⟨gpow 58607, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  let code := (dispatchRaw.toList.take 20).map (·.instruction)
  have before : 58607 + code.length < 2 ^ 19 - 1 := by decide +kernel
  have equations := (prefixFacts_sound Pinned.program image code 58607 steps fp before dispatch_fetched execution).1
  obtain ⟨region, transferred, regionRead⟩ := equations
    ⟨.load (.local (gpow 56)) (gpow 4), .local (gpow 3)⟩
    (List.mem_of_getElem? (show (prefixFacts 58607 code).1[13]? = some _ from rfl))
  obtain ⟨callee, frame, calleeRegion⟩ := ChildSplitCall.load_address image.read fp _ _ _ transferred
  obtain ⟨destination, tableRead, destinationRead⟩ := equations
    ⟨.load (.local (gpow 8)) (gpow 2095), .local (gpow 58)⟩
    (List.mem_of_getElem? (show (prefixFacts 58607 code).1[19]? = some _ from rfl))
  have loadAt : (Term.load (.local (gpow 8)) (gpow 2095)).eval image.read fp =
      image.read (gpow k.val * gpow 2095) :=
    Term.inFrame_sound (.local (gpow 8)) (.local (gpow 2095)) image.read fp (gpow k.val) rest
  rw [loadAt] at tableRead
  have initialized : image.read (gpow k.val * gpow 2095) = some (ofK (gpow (ChildTables.anyTarget k))) := by
    simpa only [gpow, pow_add, mul_comm] using table k
  have target : image.read (fp * gpow 58) = some (ofK (gpow (ChildTables.anyTarget k))) :=
    destinationRead.trans (tableRead.symm.trans initialized)
  obtain ⟨atJump, _, _, suffix⟩ := linearPrefix_split Pinned.program image code 58607 steps fp before dispatch_fetched execution
  obtain ⟨remaining, _, reached⟩ := Dsl.jump_split Pinned.program image (gpow 58627) fp atJump
    (gpow 22) (gpow 58) (gpow 56) (gpow (ChildTables.anyTarget k)) callee
    (beforeSentinel Pinned.program 58627 fp (by decide))
    (ChildPath.control_fetch _ _ dispatch_member 20 (.jump 22 58 56) rfl) one target frame suffix
  have small : κ < 64 := lt_of_le_of_lt memoryBound (by decide)
  obtain ⟨actual, actualRead, group⟩ := mark_region image small k positive remaining callee reached
  have same : actual = region := Option.some.inj (actualRead.symm.trans calleeRegion)
  exact ⟨region, regionRead, same ▸ group⟩

/-- With empty full blocks, a positive bounded residual certifies the original any region through actual dispatch. -/
theorem rest_region_of_table {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (table : ∀ k : Fin 17, image.read (gpow (2095 + k.val)) = some (ofK (gpow (ChildTables.anyTarget k))))
    (steps : Nat) (fp : K)
    (k : Fin 17) (positive : 0 < k.val)
    (bigs : image.read (fp * gpow 6) = some 1)
    (groups : image.read (fp * gpow 7) = some 1)
    (rest : image.read (fp * gpow 8) = some (ofK (gpow k.val)))
    (execution : run Pinned.program image steps ⟨gpow 58543, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨atGroups, _, one, groupSuffix⟩ := AnyCall.empty_bigs image steps fp bigs execution
  obtain ⟨atRest, _, restSuffix⟩ := empty_groups image atGroups fp one groups groupSuffix
  exact dispatch_region_of_table image memoryBound table atRest fp k positive one rest restSuffix

/-- Every nonempty actual any encoding certifies its original region using actual full-block or residual accesses. -/
theorem region_of_table {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (table : ∀ k : Fin 17, image.read (gpow (2095 + k.val)) = some (ofK (gpow (ChildTables.anyTarget k))))
    (steps : Nat) (fp : K) (bigs groups rest : E)
    (bigsAt : image.read (fp * gpow 6) = some bigs)
    (groupsAt : image.read (fp * gpow 7) = some groups)
    (restAt : image.read (fp * gpow 8) = some rest)
    (nonempty : bigs ≠ 1 ∨ groups ≠ 1 ∨ rest ≠ 1)
    (bounded : ∃ residual, residual < 17 ∧ rest = ofK (gpow residual))
    (execution : run Pinned.program image steps ⟨gpow 58543, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  have small : κ < 64 := lt_of_le_of_lt memoryBound (by decide)
  by_cases bigsEmpty : bigs = 1
  · by_cases groupsEmpty : groups = 1
    · obtain ⟨residual, bound, exactRest⟩ := bounded
      have restNonempty : rest ≠ 1 := by simpa only [bigsEmpty, groupsEmpty, ne_eq, not_true_eq_false, false_or] using nonempty
      have positive : 0 < residual := by
        by_contra absent
        have zero : residual = 0 := by omega
        apply restNonempty
        rw [exactRest, zero]
        rfl
      exact rest_region_of_table image memoryBound table steps fp ⟨residual, bound⟩ positive
        (bigsEmpty ▸ bigsAt) (groupsEmpty ▸ groupsAt) (exactRest ▸ restAt) execution
    · exact AnyCall.groups_region image small steps fp groups (bigsEmpty ▸ bigsAt) groupsAt groupsEmpty execution
  · exact AnyCall.bigs_region image small steps fp bigs bigsAt bigsEmpty execution

/-- Actual global initialization supplies every table premise of the nonempty any-region theorem. -/
theorem region (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (steps : Nat) (fp : K) (bigs groups rest : E)
    (bigsAt : trace.image.read (fp * gpow 6) = some bigs)
    (groupsAt : trace.image.read (fp * gpow 7) = some groups)
    (restAt : trace.image.read (fp * gpow 8) = some rest)
    (nonempty : bigs ≠ 1 ∨ groups ≠ 1 ∨ rest ≠ 1)
    (bounded : ∃ residual, residual < 17 ∧ rest = ofK (gpow residual))
    (execution : run Pinned.program trace.image steps ⟨gpow 58543, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, trace.image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 :=
  region_of_table trace.image valid.1.2.1 (ChildTables.any_of_valid input trace valid)
    steps fp bigs groups rest bigsAt groupsAt restAt nonempty bounded execution

end LeanVmSecurity.Recursion.GuestReader.AnyResidual
