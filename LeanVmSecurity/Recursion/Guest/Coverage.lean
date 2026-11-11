/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-! Equal counts and distinct matching assignments establish complete publication coverage. -/

set_option autoImplicit false

@[expose] public section
namespace LeanVmSecurity.Recursion.CoverageTable

/-- Distinct bounded slots fill a finite region when their number equals the region's size. -/
theorem covers_of_count (slots : List Nat) (size : Nat) (distinct : slots.Nodup)
    (bounded : ∀ slot ∈ slots, slot < size) (count : slots.length = size) :
    ∀ slot, slot < size → slot ∈ slots := by
  have subset : slots.toFinset ⊆ Finset.range size := by
    intro slot member
    exact Finset.mem_range.mpr (bounded slot (List.mem_toFinset.mp member))
  have complete : slots.toFinset = Finset.range size :=
    Finset.eq_of_subset_of_card_le subset (by
      rw [Finset.card_range, List.toFinset_card_of_nodup distinct, count])
  intro slot bound
  apply List.mem_toFinset.mp
  rw [complete]
  exact Finset.mem_range.mpr bound

/-- Matching assignments are necessarily in range because their supporting claims exist. -/
theorem assignment_bounded (table : CoverageTable) (published support : List SignatureClaim)
    (length : table.assignment.length = support.length)
    (matching : ∀ i, i < support.length → ∃ slot,
      table.assignment[i]? = some slot ∧
      (published ++ table.extras)[slot]? = support[i]?) :
    ∀ slot ∈ table.assignment, slot < (published ++ table.extras).length := by
  intro slot member
  obtain ⟨i, atSlot⟩ := List.mem_iff_getElem?.mp member
  have inAssignments := (List.getElem?_eq_some_iff.mp atSlot).1
  have inSupport : i < support.length := length ▸ inAssignments
  obtain ⟨assigned, atAssigned, same⟩ := matching i inSupport
  have equal : assigned = slot := Option.some.inj (atAssigned.symm.trans atSlot)
  subst assigned
  rw [List.getElem?_eq_getElem inSupport] at same
  exact (List.getElem?_eq_some_iff.mp same).1

/-- Count equality discharges the surjectivity clause of coverage without assuming any claim uniqueness. -/
theorem valid_of_count (table : CoverageTable) (published support : List SignatureClaim)
    (length : table.assignment.length = support.length)
    (distinct : table.assignment.Pairwise (fun a b => a ≠ b))
    (matching : ∀ i, i < support.length → ∃ slot,
      table.assignment[i]? = some slot ∧
      (published ++ table.extras)[slot]? = support[i]?)
    (count : support.length = (published ++ table.extras).length) :
    table.Valid published support := by
  refine ⟨length, distinct, matching, ?_⟩
  exact covers_of_count table.assignment _ distinct
    (assignment_bounded table published support length matching) (length.trans count)

/-- Fixed memory separates different occurrence marks, while ordered positions separate occurrences sharing a mark. -/
theorem distinct_of_marks {Marker : Type} (slots : List Nat)
    (read : Nat → Option Marker) (mark : Fin slots.length → Marker)
    (written : ∀ i : Fin slots.length, read slots[i.val] = some (mark i))
    (ordered : ∀ i j : Fin slots.length, i.val < j.val → mark i = mark j →
      slots[i.val] < slots[j.val]) : slots.Pairwise (fun a b => a ≠ b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj before same
  have marks : mark ⟨i, hi⟩ = mark ⟨j, hj⟩ := by
    apply Option.some.inj
    rw [← written ⟨i, hi⟩, ← written ⟨j, hj⟩, same]
  have increasing := ordered ⟨i, hi⟩ ⟨j, hj⟩ before marks
  exact (Nat.ne_of_lt increasing) same

/-- Write-once occurrence marks and within-mark order establish full coverage when counts and claims match. -/
theorem valid_of_marks {Marker : Type} (table : CoverageTable) (published support : List SignatureClaim)
    (length : table.assignment.length = support.length)
    (read : Nat → Option Marker) (mark : Fin table.assignment.length → Marker)
    (written : ∀ i : Fin table.assignment.length, read table.assignment[i.val] = some (mark i))
    (ordered : ∀ i j : Fin table.assignment.length, i.val < j.val → mark i = mark j →
      table.assignment[i.val] < table.assignment[j.val])
    (matching : ∀ i, i < support.length → ∃ slot,
      table.assignment[i]? = some slot ∧
      (published ++ table.extras)[slot]? = support[i]?)
    (count : support.length = (published ++ table.extras).length) :
    table.Valid published support :=
  valid_of_count table published support length
    (distinct_of_marks table.assignment read mark written ordered) matching count

/-- Distinct matching assignments cannot outnumber the available slots of their signature scheme. -/
theorem support_length_le (table : CoverageTable) (published support : List SignatureClaim)
    (length : table.assignment.length = support.length)
    (distinct : table.assignment.Pairwise (fun a b => a ≠ b))
    (matching : ∀ i, i < support.length → ∃ slot,
      table.assignment[i]? = some slot ∧
      (published ++ table.extras)[slot]? = support[i]?) :
    support.length ≤ (published ++ table.extras).length := by
  have subset : table.assignment.toFinset ⊆ Finset.range (published ++ table.extras).length := by
    intro slot member
    exact Finset.mem_range.mpr
      (assignment_bounded table published support length matching slot (List.mem_toFinset.mp member))
  have bound := Finset.card_le_card subset
  rwa [List.toFinset_card_of_nodup distinct, Finset.card_range, length] at bound

/-- The guest's combined write count suffices for both schemes once each has distinct matching slots. -/
theorem valid_pair_of_total (left right : CoverageTable)
    (publishedLeft supportLeft publishedRight supportRight : List SignatureClaim)
    (leftLength : left.assignment.length = supportLeft.length)
    (rightLength : right.assignment.length = supportRight.length)
    (leftDistinct : left.assignment.Pairwise (fun a b => a ≠ b))
    (rightDistinct : right.assignment.Pairwise (fun a b => a ≠ b))
    (leftMatching : ∀ i, i < supportLeft.length → ∃ slot,
      left.assignment[i]? = some slot ∧ (publishedLeft ++ left.extras)[slot]? = supportLeft[i]?)
    (rightMatching : ∀ i, i < supportRight.length → ∃ slot,
      right.assignment[i]? = some slot ∧ (publishedRight ++ right.extras)[slot]? = supportRight[i]?)
    (total : supportLeft.length + supportRight.length =
      (publishedLeft ++ left.extras).length + (publishedRight ++ right.extras).length) :
    left.Valid publishedLeft supportLeft ∧ right.Valid publishedRight supportRight := by
  have leftBound := support_length_le left publishedLeft supportLeft leftLength leftDistinct leftMatching
  have rightBound := support_length_le right publishedRight supportRight rightLength rightDistinct rightMatching
  exact ⟨valid_of_count left publishedLeft supportLeft leftLength leftDistinct leftMatching (by omega),
    valid_of_count right publishedRight supportRight rightLength rightDistinct rightMatching (by omega)⟩

end LeanVmSecurity.Recursion.CoverageTable
