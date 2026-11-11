/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Coverage
public import LeanVmSecurity.Recursion.Guest.ChildSlots

/-! Accepted physical coverage marks separate occurrences except within strictly ordered shared-mark groups. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field

/-- The physical coverage check succeeds exactly when the demanded cell contains its encoded mark. -/
theorem coverageMark_eq_ok (memory : Memory) (base : E) (slot mark : Nat) :
    coverageMark memory base slot mark = .ok () ↔
      memory.cellAt base slot = .ok (ofK (gpow mark)) := by
  unfold coverageMark
  cases found : memory.cellAt base slot with
  | error message => constructor <;> intro impossible <;> cases impossible
  | ok value =>
      by_cases same : value = ofK (gpow mark)
      · simp [same]
      · simp [same]

/-- Two accepted marks at one physical address encode the same bounded occurrence number. -/
theorem coverageMark_eq_of_address (memory : Memory) (leftBase rightBase : E)
    (leftSlot rightSlot leftMark rightMark : Nat)
    (leftBound : leftMark < 2 ^ 64 - 1) (rightBound : rightMark < 2 ^ 64 - 1)
    (address : leftBase * ofK (gpow leftSlot) = rightBase * ofK (gpow rightSlot))
    (left : coverageMark memory leftBase leftSlot leftMark = .ok ())
    (right : coverageMark memory rightBase rightSlot rightMark = .ok ()) :
    leftMark = rightMark := by
  have leftRead := (coverageMark_eq_ok memory leftBase leftSlot leftMark).mp left
  have rightRead := (coverageMark_eq_ok memory rightBase rightSlot rightMark).mp right
  unfold Memory.cellAt at leftRead rightRead
  rw [address] at leftRead
  exact gpow_injOn leftBound rightBound
    (ofK_injective (Except.ok.inj (leftRead.symm.trans rightRead)))

/-- Accepted marks give distinct slots when equal occurrence marks have strictly increasing assignments. -/
theorem coverageMark_distinct (memory : Memory) (base : E) (slots : List Nat)
    (mark : Fin slots.length → Nat)
    (bounded : ∀ i, mark i < 2 ^ 64 - 1)
    (checked : ∀ i : Fin slots.length, coverageMark memory base slots[i.val] (mark i) = .ok ())
    (ordered : ∀ i j : Fin slots.length, i.val < j.val → mark i = mark j →
      slots[i.val] < slots[j.val]) : slots.Pairwise (fun a b => a ≠ b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj before same
  have marks := coverageMark_eq_of_address memory base base slots[i] slots[j]
    (mark ⟨i, hi⟩) (mark ⟨j, hj⟩) (bounded ⟨i, hi⟩) (bounded ⟨j, hj⟩)
    (by rw [same]) (checked ⟨i, hi⟩) (checked ⟨j, hj⟩)
  exact (Nat.ne_of_lt (ordered ⟨i, hi⟩ ⟨j, hj⟩ before marks)) same

/-- Both child-slot encodings reject repeated assignments: gaps enforce order, and indices carry distinct marks. -/
theorem childSlots_coverage_distinct (memory : Memory) (base : E) (count limit written : Nat)
    (before after : Channels) (slots : List Nat) (mono : Bool)
    (decoded : childSlots memory count limit before = .ok ((slots, mono), after))
    (bounded : written + count < 2 ^ 64 - 1)
    (checked : ∀ i : Fin slots.length,
      coverageMark memory base slots[i.val] (written + if mono then 0 else i.val) = .ok ()) :
    slots.Pairwise (fun a b => a ≠ b) := by
  obtain ⟨length, _, ordered⟩ := childSlots_spec memory count limit before after slots mono decoded
  apply coverageMark_distinct memory base slots (fun i => written + if mono then 0 else i.val)
  · intro i
    have bound : i.val < count := length ▸ i.isLt
    cases mono <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega
  · exact checked
  · intro i j earlier equal
    cases mono with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at equal
        omega
    | true => exact List.pairwise_iff_getElem.mp (ordered rfl) i.val j.val i.isLt j.isLt earlier

/-- Separated occurrence-mark ranges prevent collisions when a raw or child slot block is appended. -/
theorem coverageMark_append_distinct (memory : Memory) (base : E) (before after : List Nat)
    (beforeMark : Fin before.length → Nat) (afterMark : Fin after.length → Nat)
    (beforeDistinct : before.Pairwise (fun a b => a ≠ b))
    (afterDistinct : after.Pairwise (fun a b => a ≠ b))
    (beforeBounded : ∀ i, beforeMark i < 2 ^ 64 - 1)
    (afterBounded : ∀ i, afterMark i < 2 ^ 64 - 1)
    (beforeChecked : ∀ i : Fin before.length,
      coverageMark memory base before[i.val] (beforeMark i) = .ok ())
    (afterChecked : ∀ i : Fin after.length,
      coverageMark memory base after[i.val] (afterMark i) = .ok ())
    (separated : ∀ i j, beforeMark i < afterMark j) :
    (before ++ after).Pairwise (fun a b => a ≠ b) := by
  apply List.pairwise_append.mpr
  refine ⟨beforeDistinct, afterDistinct, ?_⟩
  intro a memberA b memberB same
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp memberA
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp memberB
  have marks := coverageMark_eq_of_address memory base base before[i] after[j]
    (beforeMark ⟨i, hi⟩) (afterMark ⟨j, hj⟩) (beforeBounded ⟨i, hi⟩) (afterBounded ⟨j, hj⟩)
    (by rw [same]) (beforeChecked ⟨i, hi⟩) (afterChecked ⟨j, hj⟩)
  exact (Nat.ne_of_lt (separated ⟨i, hi⟩ ⟨j, hj⟩)) marks

/-- Successful memory checks and within-mark order turn the combined guest count into both coverage tables. -/
theorem coverage_valid_pair_of_marks (memory : Memory) (leftBase rightBase : E)
    (left right : CoverageTable) (publishedLeft supportLeft publishedRight supportRight : List SignatureClaim)
    (leftLength : left.assignment.length = supportLeft.length)
    (rightLength : right.assignment.length = supportRight.length)
    (leftMark : Fin left.assignment.length → Nat) (rightMark : Fin right.assignment.length → Nat)
    (leftBounded : ∀ i, leftMark i < 2 ^ 64 - 1)
    (rightBounded : ∀ i, rightMark i < 2 ^ 64 - 1)
    (leftChecked : ∀ i : Fin left.assignment.length,
      coverageMark memory leftBase left.assignment[i.val] (leftMark i) = .ok ())
    (rightChecked : ∀ i : Fin right.assignment.length,
      coverageMark memory rightBase right.assignment[i.val] (rightMark i) = .ok ())
    (leftOrdered : ∀ i j : Fin left.assignment.length, i.val < j.val → leftMark i = leftMark j →
      left.assignment[i.val] < left.assignment[j.val])
    (rightOrdered : ∀ i j : Fin right.assignment.length, i.val < j.val → rightMark i = rightMark j →
      right.assignment[i.val] < right.assignment[j.val])
    (leftMatching : ∀ i, i < supportLeft.length → ∃ slot,
      left.assignment[i]? = some slot ∧ (publishedLeft ++ left.extras)[slot]? = supportLeft[i]?)
    (rightMatching : ∀ i, i < supportRight.length → ∃ slot,
      right.assignment[i]? = some slot ∧ (publishedRight ++ right.extras)[slot]? = supportRight[i]?)
    (total : supportLeft.length + supportRight.length =
      (publishedLeft ++ left.extras).length + (publishedRight ++ right.extras).length) :
    left.Valid publishedLeft supportLeft ∧ right.Valid publishedRight supportRight := by
  exact CoverageTable.valid_pair_of_total left right publishedLeft supportLeft publishedRight supportRight
    leftLength rightLength
    (coverageMark_distinct memory leftBase left.assignment leftMark leftBounded leftChecked leftOrdered)
    (coverageMark_distinct memory rightBase right.assignment rightMark rightBounded rightChecked rightOrdered)
    leftMatching rightMatching total

end LeanVmSecurity.Recursion.GuestReader
