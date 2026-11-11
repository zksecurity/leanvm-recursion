/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.AnyResidual
public import LeanVmSecurity.Recursion.Guest.MonoResidual
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressPowers

/-! The actual child-list digest certifies its original coverage region on every nonempty path. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ChildDigestRegion
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation LeanVmSecurity.Recursion.Translation.Dsl

/-- All actual nonempty child-list paths certify the original region from the guest's first demanded mark. -/
theorem nonempty_region {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (anyTable : ∀ k : Fin 17, image.read (gpow (2095 + k.val)) = some (ofK (gpow (ChildTables.anyTarget k))))
    (monoTable : ∀ k : Fin 17, image.read (gpow (2112 + k.val)) = some (ofK (gpow (ChildTables.monoTarget k))))
    (steps : Nat) (fp : K) (count : E)
    (input : image.read (fp * gpow 6) = some count) (nonempty : count ≠ 1)
    (execution : run Pinned.program image steps ⟨gpow 58481, fp⟩ = some (Regs.final Pinned.program)) :
    ∃ region, image.read (fp * gpow 3) = some region ∧ region ^ (2 ^ 64 - 1) = 1 := by
  obtain ⟨mono, remaining, callee, region, bigs, groups, rest, _, regionRead, calleeRegion,
    bigsRead, groupsRead, restRead, _, nonemptyOutputs, bounded, suffix⟩ :=
    ChildEncoding.nonempty_arm image memoryBound steps fp count input nonempty execution
  have original : ∃ actual, image.read (callee * gpow 3) = some actual ∧ actual ^ (2 ^ 64 - 1) = 1 := by
    cases mono with
    | false =>
      exact AnyResidual.region_of_table image memoryBound anyTable remaining callee bigs groups rest
        bigsRead groupsRead restRead nonemptyOutputs bounded suffix
    | true =>
      exact MonoResidual.region_of_tables image memoryBound monoTable remaining callee bigs groups rest
        bigsRead groupsRead restRead nonemptyOutputs bounded suffix
  obtain ⟨actual, actualRead, group⟩ := original
  have same : actual = region := Option.some.inj (actualRead.symm.trans calleeRegion)
  exact ⟨region, regionRead, same ▸ group⟩

/-- The conditional contract imposes no group restriction for an empty list and retains actual defined operands. -/
theorem conditional (read : K → Option E) (fp : K) (pointer count : Term) (region value : E)
    (pointerRead : pointer.eval read fp = some region) (countRead : count.eval read fp = some value)
    (nonempty : value ≠ 1 → region ^ (2 ^ 64 - 1) = 1) :
    (AddressPowers.whenNonempty pointer count).Holds read fp := by
  have product : (value + 1) ^ (2 ^ 192 - 1) * (region ^ (2 ^ 64 - 1) + 1) = 0 := by
    by_cases empty : value = 1
    · rw [empty, CharTwo.add_self_eq_zero, zero_pow (by decide : (2 ^ 192 - 1 : Nat) ≠ 0), zero_mul]
    · rw [nonempty empty, CharTwo.add_self_eq_zero, mul_zero]
  refine ⟨0, ?_, rfl⟩
  simpa only [AddressPowers.whenNonempty, Term.eval, pointerRead, countRead,
    Bind.bind, Pure.pure, Option.bind, Option.map] using congrArg some product

/-- The actual digest entry proves its conditional pointer contract from initialized facts and its exact argument cells. -/
theorem whenNonempty_of_run {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (initialized : GlobalInitialization.Facts MetaPrefix.raw image.read)
    (steps : Nat) (fp : K) (region count : E)
    (pointer : image.read (fp * gpow 3) = some region)
    (input : image.read (fp * gpow 6) = some count)
    (execution : run Pinned.program image steps ⟨gpow 58481, fp⟩ = some (Regs.final Pinned.program)) :
    (AddressPowers.whenNonempty (.local (gpow 3)) (.local (gpow 6))).Holds image.read fp := by
  apply conditional image.read fp (.local (gpow 3)) (.local (gpow 6)) region count pointer input
  intro nonempty
  obtain ⟨actual, actualRead, group⟩ := nonempty_region image memoryBound
    (ChildTables.any_of_facts image.read initialized) (ChildTables.mono_of_facts image.read initialized)
    steps fp count input nonempty execution
  have same : actual = region := Option.some.inj (actualRead.symm.trans pointer)
  exact same ▸ group

end LeanVmSecurity.Recursion.GuestReader.ChildDigestRegion
