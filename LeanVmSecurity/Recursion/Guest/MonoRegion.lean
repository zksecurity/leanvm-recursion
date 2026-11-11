/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildRegionPinned

/-! The first mono iteration reads the original coverage pointer from its base record. -/

set_option autoImplicit false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MonoRegion
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The actual multiplication chain and coverage load used by both mono loops. -/
def dependencies (cov : K) : List Instr := [
  .mulNative (gpow 2) (gpow 2) (gpow 7),
  .mulNative (gpow 7) (gpow 2) (gpow 8),
  .mulNative (gpow 8) (gpow 8) (gpow 9),
  .mulNative (gpow 9) (gpow 2) (gpow 10),
  .mulNative (gpow 10) (gpow 10) (gpow 11),
  .mulNative (gpow 11) (gpow 2) (gpow 12),
  .mulNative (gpow 4) (gpow 12) (gpow 13),
  .deref (gpow 13) (gpow 13) cov .cell]

/-- A native multiplication equation fixes its destination to the product of the actual local cells. -/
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

/-- At counter one, the actual mono prefix loads the base record's original coverage pointer. -/
theorem first_cov {κ : Nat} (prog : Program) (image : MemImage κ)
    (code : List Instr) (start steps : Nat) (fp cov : K)
    (before : start + code.length < 2 ^ prog.logSize - 1)
    (fetched : ∀ i ins, code[i]? = some ins →
      prog.fetch (gpow (start + i)) = some ins ∧ ins.opcode ≠ .jump)
    (included : ∀ ins ∈ dependencies cov, ins ∈ code)
    (counter : image.read (fp * gpow 2) = some 1)
    (execution : run prog image steps ⟨gpow start, fp⟩ = some (Regs.final prog)) :
    ∃ region, image.read (fp * cov) = some region ∧
      (Term.load (.local (gpow 4)) (gpow 13)).eval image.read fp = some region := by
  have equations := prefixEquations_sound prog image code start steps fp before fetched execution
  have multiply (left right destination : K)
      (member : Instr.mulNative left right destination ∈ dependencies cov) :
      (⟨.local destination, .mul (.local left) (.local right)⟩ : Equation).Holds image.read fp :=
    equations _ (List.mem_filterMap.mpr ⟨_, included _ member, rfl⟩)
  have r7 := multiply_read image.read fp _ _ _ 1 1 (multiply (gpow 2) (gpow 2) (gpow 7)
    (List.mem_of_getElem? (show (dependencies cov)[0]? = some _ from rfl))) counter counter
  rw [one_mul] at r7
  have r8 := multiply_read image.read fp _ _ _ 1 1 (multiply (gpow 7) (gpow 2) (gpow 8)
    (List.mem_of_getElem? (show (dependencies cov)[1]? = some _ from rfl))) r7 counter
  rw [one_mul] at r8
  have r9 := multiply_read image.read fp _ _ _ 1 1 (multiply (gpow 8) (gpow 8) (gpow 9)
    (List.mem_of_getElem? (show (dependencies cov)[2]? = some _ from rfl))) r8 r8
  rw [one_mul] at r9
  have r10 := multiply_read image.read fp _ _ _ 1 1 (multiply (gpow 9) (gpow 2) (gpow 10)
    (List.mem_of_getElem? (show (dependencies cov)[3]? = some _ from rfl))) r9 counter
  rw [one_mul] at r10
  have r11 := multiply_read image.read fp _ _ _ 1 1 (multiply (gpow 10) (gpow 10) (gpow 11)
    (List.mem_of_getElem? (show (dependencies cov)[4]? = some _ from rfl))) r10 r10
  rw [one_mul] at r11
  have r12 := multiply_read image.read fp _ _ _ 1 1 (multiply (gpow 11) (gpow 2) (gpow 12)
    (List.mem_of_getElem? (show (dependencies cov)[5]? = some _ from rfl))) r11 counter
  rw [one_mul] at r12
  obtain ⟨record, recordRead, productRead⟩ := multiply (gpow 4) (gpow 12) (gpow 13)
    (List.mem_of_getElem? (show (dependencies cov)[6]? = some _ from rfl))
  have baseRead : image.read (fp * gpow 4) = some record := by
    obtain ⟨base, baseAt, rest⟩ := Option.bind_eq_some_iff.mp productRead
    change (image.read (fp * gpow 12) >>= fun value => some (base * value)) = some record at rest
    rw [r12] at rest
    have same : base = record := by simpa only [mul_one] using Option.some.inj rest
    exact same ▸ baseAt
  have selected : Instr.deref (gpow 13) (gpow 13) cov .cell ∈ code :=
    included _ (List.mem_of_getElem? (show (dependencies cov)[7]? = some _ from rfl))
  obtain ⟨region, regionRead, covRead⟩ := equations
    ⟨.load (.local (gpow 13)) (gpow 13), .local cov⟩
    (List.mem_filterMap.mpr ⟨_, selected, rfl⟩)
  refine ⟨region, covRead, ?_⟩
  change (image.read (fp * gpow 13) >>= _) = some region at regionRead
  change (image.read (fp * gpow 4) >>= _) = some region
  rw [baseRead]
  rw [show image.read (fp * gpow 13) = some record from recordRead] at regionRead
  exact regionRead

/-- The first mono big-block mark certifies the coverage pointer stored in the original base record. -/
theorem bigs_first_group {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (steps : Nat) (fp : K) (counter : image.read (fp * gpow 2) = some 1)
    (execution : run Pinned.program image steps ⟨gpow 300310, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, (Term.load (.local (gpow 4)) (gpow 13)).eval image.read fp = some region ∧
      region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨region, readCov, readBase⟩ := first_cov Pinned.program image
    (ChildRegionPinned.mono_bigs_code.toList.map (·.instruction)) 300310 steps fp (gpow 560)
    (by change 300310 + 15 < 2 ^ 19 - 1; decide)
    (ChildRegionPinned.window_fetched _ _ ChildRegionPinned.mono_bigs_member)
    (by
      intro instruction member
      have initial : dependencies (gpow 560) =
          (ChildRegionPinned.mono_bigs_code.toList.map (·.instruction)).take 8 := rfl
      rw [initial] at member
      exact List.mem_of_mem_take member) counter execution
  obtain ⟨actual, readActual, group⟩ := ChildRegionPinned.mono_bigs_group image small steps fp execution
  have same : actual = region := Option.some.inj (readActual.symm.trans readCov)
  exact ⟨region, readBase, same ▸ group⟩

/-- The first mono small-block mark certifies the coverage pointer stored in the original base record. -/
theorem groups_first_group {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (steps : Nat) (fp : K) (counter : image.read (fp * gpow 2) = some 1)
    (execution : run Pinned.program image steps ⟨gpow 302367, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, (Term.load (.local (gpow 4)) (gpow 13)).eval image.read fp = some region ∧
      region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨region, readCov, readBase⟩ := first_cov Pinned.program image
    (ChildRegionPinned.mono_groups_code.toList.map (·.instruction)) 302367 steps fp (gpow 84)
    (by change 302367 + 15 < 2 ^ 19 - 1; decide)
    (ChildRegionPinned.window_fetched _ _ ChildRegionPinned.mono_groups_member)
    (by
      intro instruction member
      have initial : dependencies (gpow 84) =
          (ChildRegionPinned.mono_groups_code.toList.map (·.instruction)).take 8 := rfl
      rw [initial] at member
      exact List.mem_of_mem_take member) counter execution
  obtain ⟨actual, readActual, group⟩ := ChildRegionPinned.mono_groups_group image small steps fp execution
  have same : actual = region := Option.some.inj (readActual.symm.trans readCov)
  exact ⟨region, readBase, same ▸ group⟩

end LeanVmSecurity.Recursion.GuestReader.MonoRegion
