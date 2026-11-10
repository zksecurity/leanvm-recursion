/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Transport
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.FinEnum

/-! Kernel-checked limits of reconstructing one shared row from separately authenticated occurrences. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurityTests.GuestReaderGuards
open LeanVmSecurity LeanVmSecurity.Field

/-- Fixed-width guest leaves have distinct preimages with identical Keccak digests. -/
theorem fixedWidth_leaf_collision :
    ∃ left right : Fin 64 → K, left ≠ right ∧
      Commit.hashLeaf (List.ofFn left) = Commit.hashLeaf (List.ofFn right) := by
  classical
  let digest : (Fin 64 → K) → (Fin 32 → UInt8) := fun row i =>
    (Commit.hashLeaf (List.ofFn row))[i.val]
  have notInjective : ¬ Function.Injective digest := by
    intro injective
    have bound := Fintype.card_le_of_injective digest injective
    have byteCard : Fintype.card UInt8 = 2 ^ 8 :=
      FinEnum.card_eq_fintypeCard.symm.trans FinEnum.card_UInt8
    simp only [Fintype.card_fun, Fintype.card_fin, BF64.card_bf64, byteCard] at bound
    norm_num at bound
  simp only [Function.Injective, not_forall] at notInjective
  obtain ⟨left, right, same, different⟩ := notInjective
  refine ⟨left, right, different, ?_⟩
  apply Vector.ext
  intro i hi
  exact congrFun same ⟨i, hi⟩

/-- Reusing an identical sibling path preserves equal authenticated roots for colliding rows. -/
theorem same_path_root {left right : List K}
    (same : Commit.hashLeaf left = Commit.hashLeaf right) (siblings : List Commit.Digest) :
    siblings.foldl Commit.compress (Commit.hashLeaf left) =
      siblings.foldl Commit.compress (Commit.hashLeaf right) := by
  rw [same]

/-- Equal authenticated roots along the same path cannot imply equality of fixed-width leaf rows. -/
theorem shared_root_does_not_identify_rows (siblings : List Commit.Digest) :
    ∃ left right : Fin 64 → K, left ≠ right ∧
      siblings.foldl Commit.compress (Commit.hashLeaf (List.ofFn left)) =
        siblings.foldl Commit.compress (Commit.hashLeaf (List.ofFn right)) := by
  obtain ⟨left, right, different, same⟩ := fixedWidth_leaf_collision
  exact ⟨left, right, different, same_path_root same siblings⟩

end LeanVmSecurityTests.GuestReaderGuards
