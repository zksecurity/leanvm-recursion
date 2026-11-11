/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Counts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Validator

/-! The first authenticated coverage mark establishes its actual region pointer. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ChildRegion
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A demanded coverage cell at a generator-indexed slot fixes the region's group membership. -/
theorem group_of_mark {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (region : E) (slot : Nat) (mark : E)
    (base : IsInK (region * ofK (gpow slot)))
    (cell : image.read ((region * ofK (gpow slot)).limb 0) = some mark) :
    region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨address, same⟩ := (isInK_iff _).mp base
  have cell : image.read address = some mark := by
    rw [same] at cell
    exact cell
  obtain ⟨position, addressAt, _⟩ := (image.read_eq_some_iff small).mp cell
  have nonzero : address ≠ 0 := by
    rw [addressAt]
    exact gpow_ne_zero position
  have addressPower := FiniteField.pow_card_sub_one_eq_one address nonzero
  simp only [BF64.card_bf64] at addressPower
  have power : (region * ofK (gpow slot)) ^ (2 ^ 64 - 1) = 1 := by
    rw [same]
    change (algebraMap K E address) ^ (2 ^ 64 - 1) = 1
    rw [← map_pow, addressPower, map_one]
  have slotPower : ofK (gpow slot) ^ (2 ^ 64 - 1) = 1 := by
    have group := FiniteField.pow_card_sub_one_eq_one (gpow slot) (gpow_ne_zero slot)
    simp only [BF64.card_bf64] at group
    change (algebraMap K E (gpow slot)) ^ (2 ^ 64 - 1) = 1
    rw [← map_pow, group, map_one]
  simpa only [mul_pow, slotPower, mul_one] using power

/-- A demanded indirect operand has its exact nonzero bounded-image address, independently of source execution. -/
private theorem demanded {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (fp : K) (offset : K) (word : E)
    (accessed : (Term.load (.local offset) 1).eval image.read fp = some word) :
    ∃ index : Fin (2 ^ κ), image.read (fp * offset) = some (ofK (gpow index.val)) := by
  obtain ⟨pointer, pointerRead, rest⟩ := Option.bind_eq_some_iff.mp accessed
  have inside : IsInK pointer := by
    by_contra missing
    simp only [guard, missing, ↓reduceIte] at rest
    contradiction
  obtain ⟨address, rfl⟩ := (isInK_iff _).mp inside
  have allowed : (guard (IsInK (ofK address)) : Option Unit) = some () := by
    simp only [guard, inside, ↓reduceIte, pure]
  rw [allowed] at rest
  change image.read (address * 1) = some word at rest
  rw [mul_one] at rest
  obtain ⟨index, same, _⟩ := (image.read_eq_some_iff small).mp rest
  exact ⟨index, same ▸ pointerRead⟩

/-- Both child encodings certify the original pointer from their actual factor demand, multiplication and mark demand. -/
theorem mark_window {κ : Nat} (prog : Program) (image : MemImage κ) (small : κ < 64)
    (code : List Instr) (start steps : Nat) (fp factor original product factorWord mark : K)
    (before : start + code.length < 2 ^ prog.logSize - 1)
    (fetched : ∀ i ins, code[i]? = some ins →
      prog.fetch (gpow (start + i)) = some ins ∧ ins.opcode ≠ .jump)
    (factorDemand : Instr.deref factor 1 factorWord .cell ∈ code)
    (multiplied : Instr.mulNative original factor product ∈ code)
    (markDemand : Instr.deref product 1 mark .cell ∈ code)
    (execution : run prog image steps ⟨gpow start, fp⟩ = some (Regs.final prog)) :
    ∃ region, image.read (fp * original) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  have equations := prefixEquations_sound prog image code start steps fp before fetched execution
  obtain ⟨word, readFactor, _⟩ := equations
    ⟨.load (.local factor) 1, .local factorWord⟩
    (List.mem_filterMap.mpr ⟨_, factorDemand, rfl⟩)
  obtain ⟨slot, factorAt⟩ := demanded image small fp factor word readFactor
  obtain ⟨word, productAt, values⟩ := equations
    ⟨.local product, .mul (.local original) (.local factor)⟩
    (List.mem_filterMap.mpr ⟨_, multiplied, rfl⟩)
  obtain ⟨region, regionAt, rest⟩ := Option.bind_eq_some_iff.mp values
  change (image.read (fp * factor) >>= fun value => some (region * value)) = some word at rest
  rw [factorAt] at rest
  have same : region * ofK (gpow slot.val) = word := Option.some.inj rest
  obtain ⟨markValue, accessed, _⟩ := equations
    ⟨.load (.local product) 1, .local mark⟩
    (List.mem_filterMap.mpr ⟨_, markDemand, rfl⟩)
  obtain ⟨actual, pointerAt, tail⟩ := Option.bind_eq_some_iff.mp accessed
  have actualEq : actual = word := Option.some.inj (pointerAt.symm.trans productAt)
  rw [actualEq, ← same] at tail
  have inside : IsInK (region * ofK (gpow slot.val)) := by
    by_contra missing
    simp only [guard, missing, ↓reduceIte] at tail
    contradiction
  have allowed : (guard (IsInK (region * ofK (gpow slot.val))) : Option Unit) = some () := by
    simp only [guard, inside, ↓reduceIte, pure]
  rw [allowed] at tail
  change image.read ((region * ofK (gpow slot.val)).limb 0 * 1) = some markValue at tail
  rw [mul_one] at tail
  exact ⟨region, regionAt, group_of_mark image small region slot.val markValue inside tail⟩

end LeanVmSecurity.Recursion.GuestReader.ChildRegion
