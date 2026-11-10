/-
Copyright (c) 2026 leanEthereum.
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.VC
import Mathlib.Tactic.Ring

/-! Functional mirrors of the pinned guest's field-packing helpers. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The guest's polynomial-basis encoding of the tower generator. -/
def tower : E := E.ofLimbs 0 1 0

/-- The guest's polynomial-basis encoding of the tower generator's inverse. -/
def towerInv : E := E.ofLimbs 1 0 1

/-- The encoded tower generator is the specification's adjoined root. -/
theorem tower_eq_y : tower = y := by
  rfl

/-- The guest's inverse constant cancels its tower generator. -/
theorem towerInv_mul_tower : towerInv * tower = 1 := by
  rw [towerInv, tower, mul_limbs]
  simp only [mul_zero, mul_one, add_zero, zero_add, CharTwo.add_self_eq_zero]
  exact (ofK_eq_ofLimbs 1).symm

/-- The mirror of `canonical_limbs` retains its arbitrary hinted low limb. -/
def canonicalLimbs (word low : E) : Option (E × E) :=
  let high := (word + low) * towerInv
  if IsInK low ∧ IsInK high then some (low, high) else none

/-- The mirror of `assert_canonical` checks the hinted decomposition and returns zero. -/
def assertCanonical (word low : E) : Option E := do
  let _ ← canonicalLimbs word low
  return 0

/-- The mirror of `pack64x2` checks both lanes before combining them. -/
def pack64x2 (a b : E) : Option E :=
  if IsInK a ∧ IsInK b then some (a + tower * b) else none

/-- Successful decomposition reconstructs the word and proves both exposed lanes lie in the base field. -/
theorem canonicalLimbs_sound {word low a b : E}
    (h : canonicalLimbs word low = some (a, b)) :
    a = ofK (word.limb 0) ∧ b = ofK (word.limb 1) ∧ IsCanonical128 word := by
  dsimp only [canonicalLimbs] at h
  split at h
  next hc =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨l, hl⟩ := (isInK_iff low).mp hc.1
    obtain ⟨u, hu⟩ := (isInK_iff ((word + low) * towerInv)).mp hc.2
    have rebuild : word = low + tower * ofK u := by
      have he := congrArg (fun z : E => z * tower) hu
      rw [mul_assoc, towerInv_mul_tower, mul_one] at he
      calc word = (word + low) + low := by
             rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
           _ = ofK u * tower + low := by rw [he]
           _ = low + tower * ofK u := by ring
    have limbs : word = E.ofLimbs l u 0 := by
      rw [rebuild, hl, ofLimbs_eq, tower_eq_y]
      simp only [show ofK (0 : K) = 0 from map_zero (algebraMap K E)]
      ring
    have l0 := congrArg (fun z : E => z.limb 0) limbs
    have l1 := congrArg (fun z : E => z.limb 1) limbs
    have l2 := congrArg (fun z : E => z.limb 2) limbs
    simp only [limb_ofLimbs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at l0 l1 l2
    exact ⟨hl.trans (congrArg ofK l0.symm), hu.trans (congrArg ofK l1.symm), l2⟩
  next => cases h

/-- A successful canonicality assertion returns zero and proves the specification's canonical-cell predicate. -/
theorem assertCanonical_sound {word low out : E} (h : assertCanonical word low = some out) :
    out = 0 ∧ IsCanonical128 word := by
  obtain ⟨pair, hp, ho⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨Option.some.inj ho.symm, (canonicalLimbs_sound hp).2.2⟩

/-- Packing computes exactly the specification's two-limb cell without a top limb. -/
theorem pack64x2_sound {a b out : E} (h : pack64x2 a b = some out) :
    out = E.ofLimbs (a.limb 0) (b.limb 0) 0 ∧ IsCanonical128 out := by
  unfold pack64x2 at h
  split at h
  next hc =>
    cases Option.some.inj h
    have ha := (ofLimbs_of_isInK hc.1).symm
    have hb := (ofLimbs_of_isInK hc.2).symm
    have he : a + tower * b = E.ofLimbs (a.limb 0) (b.limb 0) 0 := by
      conv_lhs => rw [ha, hb, tower]
      rw [mul_limbs, add_limbs]
      simp only [zero_mul, mul_zero, one_mul, add_zero, zero_add]
    exact ⟨he, by rw [he]; exact limb_ofLimbs _ _ _ 2⟩
  next => cases h

end LeanVmSecurity.Recursion.Translation
