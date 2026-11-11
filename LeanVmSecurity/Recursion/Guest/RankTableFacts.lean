/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RankTable

/-! Shared-table equations retain their exact reads when a checked symbolic pointer is replaced by its value. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.RankTableFacts
open LeanVmSecurity.Field
open LeanVmSecurity.Recursion.Translation.Dsl

/-- All four shared-table segments transport from the actual frame to their evaluated constant pointer. -/
theorem transport (read : K → Option E) (fp : K) (pointer : Term) (squares : E)
    (pointerValue : pointer.eval read fp = some squares)
    (tables : ∀ equation ∈ RankTable.equations pointer, equation.Holds read fp) :
    ∀ equation ∈ RankTable.equations (.constant squares), equation.Holds read 1 := by
  have replace (offset : K) (value : E)
      (member : (⟨.load pointer offset, .constant value⟩ : Equation) ∈ RankTable.equations pointer) :
      (⟨.load (.constant squares) offset, .constant value⟩ : Equation).Holds read 1 := by
    simpa only [Equation.Holds, Term.eval, pointerValue] using tables _ member
  intro equation member
  simp only [RankTable.equations, List.mem_append] at member
  rcases member with ((square | rank) | side) | share
  · obtain ⟨exponent, bounded, rfl⟩ := List.mem_map.mp square
    apply replace
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨exponent, bounded, rfl⟩)))
  · obtain ⟨exponent, bounded, rfl⟩ := List.mem_map.mp rank
    apply replace
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨exponent, bounded, rfl⟩)))
  · obtain ⟨group, bounded, rfl⟩ := List.mem_map.mp side
    apply replace
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨group, bounded, rfl⟩))
  · obtain ⟨position, positionBound, digits⟩ := List.mem_flatMap.mp share
    obtain ⟨digit, digitBound, rfl⟩ := List.mem_map.mp digits
    apply replace
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨position, positionBound,
      List.mem_map.mpr ⟨digit, digitBound, rfl⟩⟩)

end LeanVmSecurity.Recursion.GuestReader.RankTableFacts
