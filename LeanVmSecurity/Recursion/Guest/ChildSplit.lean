/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildRegionPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentRange

/-! The actual list-split prefix fixes the three outputs and reconstructs its input count. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ChildSplit
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The list-split instructions retain their exact imported positions. -/
theorem raw_split : MetaPrefix.raw.extract 58340 58372 = Pinned.childSplitRaw :=
  MetaPrefix.imported (fun raw => raw.extract 58340 58372) Pinned.childSplitRaw Pinned.parsed_checked.2.2.2.2.2.1

/-- The retained list-split prefix is nonjump and precedes its original return. -/
theorem split_shape : 58340 + Pinned.childSplitRaw.size < 488806 ∧
    Pinned.childSplitRaw.all (fun instruction => !instruction.isJump) = true := by
  simp only [← Array.all_toList]
  decide +kernel

/-- Every actual list-split prefix instruction establishes its exact cell equation. -/
theorem equations_of_run {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow 58340, fp⟩ = some (Regs.final Pinned.program)) :
    ∀ equation ∈ (Pinned.childSplitRaw.toList.map (·.instruction)).filterMap instructionEquation,
      equation.Holds image.read fp := by
  apply prefixEquations_sound Pinned.program image _ 58340 steps fp
  · change 58340 + (Pinned.childSplitRaw.toList.map (·.instruction)).length < 2 ^ 19 - 1
    decide +kernel
  · exact ChildRegionPinned.slice_fetched 58340 Pinned.childSplitRaw raw_split split_shape
  · exact execution

/-- A demanded operand in the actual split prefix has its exact local reading. -/
private theorem demanded_value (read : K → Option E) (fp : K)
    (equations : ∀ equation ∈ (Pinned.childSplitRaw.toList.map (·.instruction)).filterMap instructionEquation,
      equation.Holds read fp)
    (index offset destination : Nat)
    (selected : Pinned.childSplitRaw[index]? = some (.deref offset 0 destination .cell)) :
    ∃ value, read (fp * gpow offset) = some value := by
  have member : Pinned.RawInstruction.deref offset 0 destination .cell ∈ Pinned.childSplitRaw.toList :=
    List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using selected)
  obtain ⟨value, accessed, _⟩ := equations ⟨.load (.local (gpow offset)) 1, .local (gpow destination)⟩
    (List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨_, member, rfl⟩, rfl⟩)
  obtain ⟨pointer, pointerRead, _⟩ := Option.bind_eq_some_iff.mp accessed
  exact ⟨pointer, pointerRead⟩

/-- Each actual split multiplication binds the exact product of its local operands. -/
private theorem multiply (read : K → Option E) (fp : K)
    (equations : ∀ equation ∈ (Pinned.childSplitRaw.toList.map (·.instruction)).filterMap instructionEquation,
      equation.Holds read fp)
    (index left right destination : Nat)
    (selected : Pinned.childSplitRaw[index]? = some (.mul left right destination)) (a b : E)
    (leftRead : read (fp * gpow left) = some a) (rightRead : read (fp * gpow right) = some b) :
    read (fp * gpow destination) = some (a * b) := by
  have member : Pinned.RawInstruction.mul left right destination ∈ Pinned.childSplitRaw.toList :=
    List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using selected)
  obtain ⟨value, stored, computed⟩ := equations
    ⟨.local (gpow destination), .mul (.local (gpow left)) (.local (gpow right))⟩
    (List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨_, member, rfl⟩, rfl⟩)
  change (read (fp * gpow left) >>= fun x => read (fp * gpow right) >>= fun y => some (x * y)) = some value at computed
  simp only [leftRead, rightRead] at computed
  exact stored.trans (congrArg some (Option.some.inj computed).symm)

/-- The split's explicit repeated-squaring instructions preserve the ordinary sum of exponents. -/
private theorem powers (read : K → Option E) (fp : K)
    (equations : ∀ equation ∈ (Pinned.childSplitRaw.toList.map (·.instruction)).filterMap instructionEquation,
      equation.Holds read fp)
    (index left right destination : Nat)
    (selected : Pinned.childSplitRaw[index]? = some (.mul left right destination)) (a : E) (i j : Nat)
    (leftRead : read (fp * gpow left) = some (a ^ i))
    (rightRead : read (fp * gpow right) = some (a ^ j)) :
    read (fp * gpow destination) = some (a ^ (i + j)) := by
  rw [pow_add]
  exact multiply read fp equations index left right destination selected _ _ leftRead rightRead

/-- Successful actual list-split execution supplies all output reads and the guest's exact count reconstruction. -/
theorem outputs_of_run {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow 58340, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ bigs groups rest count,
      image.read (fp * gpow 3) = some bigs ∧
      image.read (fp * gpow 4) = some groups ∧
      image.read (fp * gpow 5) = some rest ∧
      image.read (fp * gpow 2) = some count ∧ bigs ^ 136 * groups ^ 17 * rest = count := by
  have equations := equations_of_run image steps fp execution
  obtain ⟨bigs, bigsRead⟩ := demanded_value image.read fp equations 9 6 19 rfl
  obtain ⟨groups, groupsRead⟩ := demanded_value image.read fp equations 5 7 15 rfl
  obtain ⟨rest, restRead⟩ := demanded_value image.read fp equations 1 8 11 rfl
  have bigs1 : image.read (fp * gpow 6) = some (bigs ^ 1) := by simpa only [pow_one] using bigsRead
  have groups1 : image.read (fp * gpow 7) = some (groups ^ 1) := by simpa only [pow_one] using groupsRead
  have bigs2 := powers image.read fp equations 12 6 6 21 rfl bigs 1 1 bigs1 bigs1
  have bigs4 := powers image.read fp equations 13 21 21 22 rfl bigs 2 2 bigs2 bigs2
  have bigs8 := powers image.read fp equations 14 22 22 23 rfl bigs 4 4 bigs4 bigs4
  have bigs16 := powers image.read fp equations 15 23 23 24 rfl bigs 8 8 bigs8 bigs8
  have bigs17 := powers image.read fp equations 16 24 6 25 rfl bigs 16 1 bigs16 bigs1
  have bigs34 := powers image.read fp equations 17 25 25 26 rfl bigs 17 17 bigs17 bigs17
  have bigs68 := powers image.read fp equations 18 26 26 27 rfl bigs 34 34 bigs34 bigs34
  have bigs136 := powers image.read fp equations 19 27 27 28 rfl bigs 68 68 bigs68 bigs68
  have groups2 := powers image.read fp equations 20 7 7 29 rfl groups 1 1 groups1 groups1
  have groups4 := powers image.read fp equations 21 29 29 30 rfl groups 2 2 groups2 groups2
  have groups8 := powers image.read fp equations 22 30 30 31 rfl groups 4 4 groups4 groups4
  have groups16 := powers image.read fp equations 23 31 31 32 rfl groups 8 8 groups8 groups8
  have groups17 := powers image.read fp equations 24 32 7 33 rfl groups 16 1 groups16 groups1
  have combined := multiply image.read fp equations 25 28 33 34 rfl _ _ bigs136 groups17
  have total := multiply image.read fp equations 26 34 8 35 rfl _ _ combined restRead
  have one : image.read (fp * gpow 36) = some 1 := by
    obtain ⟨value, stored, literal⟩ := equations ⟨.local (gpow 36), .constant 1⟩
      (List.mem_filterMap.mpr ⟨.setConstant (gpow 36) 1, by decide +kernel, rfl⟩)
    exact stored.trans literal.symm
  have input := multiply image.read fp equations 28 35 36 2 rfl _ _ total one
  have outputBigs := multiply image.read fp equations 29 6 36 3 rfl _ _ bigsRead one
  have outputGroups := multiply image.read fp equations 30 7 36 4 rfl _ _ groupsRead one
  have outputRest := multiply image.read fp equations 31 8 36 5 rfl _ _ restRead one
  exact ⟨bigs, groups, rest, bigs ^ 136 * groups ^ 17 * rest,
    by simpa only [mul_one] using outputBigs,
    by simpa only [mul_one] using outputGroups,
    by simpa only [mul_one] using outputRest,
    by simpa only [mul_one] using input, rfl⟩

/-- A nonempty input count forces at least one actual split output to be nonempty. -/
theorem nonempty_of_run {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (count : E)
    (input : image.read (fp * gpow 2) = some count) (nonempty : count ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58340, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ bigs groups rest,
      image.read (fp * gpow 3) = some bigs ∧
      image.read (fp * gpow 4) = some groups ∧
      image.read (fp * gpow 5) = some rest ∧
      bigs ^ 136 * groups ^ 17 * rest = count ∧ (bigs ≠ 1 ∨ groups ≠ 1 ∨ rest ≠ 1) := by
  obtain ⟨bigs, groups, rest, actual, bigsAt, groupsAt, restAt, actualAt, reconstructed⟩ := outputs_of_run image steps fp execution
  have same := Option.some.inj (actualAt.symm.trans input)
  have relation := reconstructed.trans same
  refine ⟨bigs, groups, rest, bigsAt, groupsAt, restAt, relation, ?_⟩
  by_cases bigsEmpty : bigs = 1
  · by_cases groupsEmpty : groups = 1
    · right; right
      intro restEmpty
      exact nonempty (by simpa only [bigsEmpty, groupsEmpty, restEmpty, one_pow, one_mul] using relation.symm)
    · exact Or.inr (Or.inl groupsEmpty)
  · exact Or.inl bigsEmpty

/-- The split's actual residual gadget defines its output as a generator power with exponent below seventeen. -/
theorem rest_bound_of_run {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (steps : Nat) (fp : K)
    (execution : run Pinned.program image steps ⟨gpow 58340, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ count, count < 17 ∧ image.read (fp * gpow 5) = some (ofK (gpow count)) := by
  have small : κ < 64 := lt_of_le_of_lt memoryBound (by decide)
  have equations := equations_of_run image steps fp execution
  obtain ⟨leftWord, leftLoad, _⟩ := equations
    ⟨.load (.local (gpow 8)) 1, .local (gpow 11)⟩
    (List.mem_filterMap.mpr ⟨.deref (gpow 8) 1 (gpow 11) .cell, by decide +kernel, rfl⟩)
  obtain ⟨rightWord, rightLoad, _⟩ := equations
    ⟨.load (.local (gpow 10)) 1, .local (gpow 12)⟩
    (List.mem_filterMap.mpr ⟨.deref (gpow 10) 1 (gpow 12) .cell, by decide +kernel, rfl⟩)
  obtain ⟨leftIndex, leftAt⟩ := ExponentRange.read_exponent image small fp _ _ leftLoad
  obtain ⟨rightIndex, rightAt⟩ := ExponentRange.read_exponent image small fp _ _ rightLoad
  obtain ⟨literal, literalAt, literalValue⟩ := equations
    ⟨.local (gpow 9), .constant (ofK (K.ofBits 65536))⟩
    (List.mem_filterMap.mpr ⟨.setConstant (gpow 9) (ofK (K.ofBits 65536)), by decide +kernel, rfl⟩)
  have boundRead : image.read (fp * gpow 9) = some (ofK (K.ofBits 65536)) := literalAt.trans literalValue.symm
  have multiplied := multiply image.read fp equations 2 8 10 9 rfl _ _ leftAt rightAt
  have base : gpow leftIndex.val * gpow rightIndex.val = K.ofBits 65536 :=
    ofK_injective ((ofK_mul _ _).trans (Option.some.inj (multiplied.symm.trans boundRead)))
  have literalBound : K.ofBits 65536 * g = gpow 17 := by decide +kernel
  have encoded : gpow (leftIndex.val + rightIndex.val + 1) = gpow 17 := by
    rw [gpow, pow_succ, pow_add, base, literalBound]
  have capacity : 2 ^ κ ≤ (2 : Nat) ^ 32 := Nat.pow_le_pow_right (by decide) memoryBound
  have bounded : leftIndex.val + rightIndex.val + 1 < 2 ^ 64 - 1 := by
    have := leftIndex.isLt
    have := rightIndex.isLt
    omega
  have exactBound := gpow_injOn bounded (by decide : 17 < 2 ^ 64 - 1) encoded
  obtain ⟨oneValue, oneAt, oneLiteral⟩ := equations ⟨.local (gpow 36), .constant 1⟩
    (List.mem_filterMap.mpr ⟨.setConstant (gpow 36) 1, by decide +kernel, rfl⟩)
  have one : image.read (fp * gpow 36) = some 1 := oneAt.trans oneLiteral.symm
  have output := multiply image.read fp equations 31 8 36 5 rfl _ _ leftAt one
  exact ⟨leftIndex.val, by omega, by simpa only [mul_one] using output⟩

end LeanVmSecurity.Recursion.GuestReader.ChildSplit
