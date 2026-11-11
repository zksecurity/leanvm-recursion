/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ChildDigestRegion
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Demand
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Postconditions

/-! A checked actual child-digest call establishes its conditional region contract independently of source execution. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ChildDigestObservation
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.GuestReader

/-- The observation retains the actual call offsets and independent evidence for all demanded arguments. -/
structure Evidence where
  /-- The actual jump's condition cell. -/
  condition : Nat
  /-- The actual jump's destination cell. -/
  destination : Nat
  /-- The actual jump's advised frame cell. -/
  frame : Nat
  /-- The call condition is the literal one. -/
  conditionProof : EqualityProof
  /-- The destination is exactly the pinned child-digest entry. -/
  destinationProof : EqualityProof
  /-- The actual callee's region argument is defined. -/
  regionDefined : EqualityProof
  /-- The actual callee's count argument is defined. -/
  countDefined : EqualityProof

/-- The exported conditional group fact names the exact argument cells in the actual advised frame. -/
def equation (evidence : Evidence) : Equation :=
  Postconditions.inFrame (.local (gpow evidence.frame))
    (AddressPowers.whenNonempty (.local (gpow 3)) (.local (gpow 6)))

/-- Only an exact pinned actual call with independently defined arguments can introduce the child-region fact. -/
def check (raw : Array Translation.Pinned.RawInstruction) (start : Nat)
    (premises : List Equation) (evidence : Evidence) : Option Equation := do
  guard (raw == MetaPrefix.raw)
  guard (Demand.check raw start (.jump (gpow evidence.condition) (gpow evidence.destination) (gpow evidence.frame)))
  guard (checkTermEq premises (.local (gpow evidence.condition)) (.constant 1) evidence.conditionProof)
  guard (checkTermEq premises (.local (gpow evidence.destination)) (.constant (ofK (gpow 58481))) evidence.destinationProof)
  guard (definedBy premises (.load (.local (gpow evidence.frame)) (gpow 3)) evidence.regionDefined)
  guard (definedBy premises (.load (.local (gpow evidence.frame)) (gpow 6)) evidence.countDefined)
  pure (equation evidence)

/-- The checked observation follows the actual call and every possible digest path without a source or callee contract premise. -/
theorem check_sound (raw : Array Translation.Pinned.RawInstruction) (start : Nat)
    (premises : List Equation) (evidence : Evidence) (extra : Equation)
    (checked : check raw start premises evidence = some extra)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (initialized : GlobalInitialization.Facts raw image.read) (steps : Nat) (fp : K)
    (valid : ∀ equation ∈ premises, equation.Holds image.read fp)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    extra.Holds image.read fp := by
  unfold check at checked
  obtain ⟨sameRaw, checked⟩ := guard_some checked
  obtain ⟨demand, checked⟩ := guard_some checked
  obtain ⟨conditionChecked, checked⟩ := guard_some checked
  obtain ⟨destinationChecked, checked⟩ := guard_some checked
  obtain ⟨regionChecked, checked⟩ := guard_some checked
  obtain ⟨countChecked, checked⟩ := guard_some checked
  cases checked
  have sameRaw : raw = MetaPrefix.raw := eq_of_beq sameRaw
  subst raw
  have programSame : Range.program MetaPrefix.raw = Pinned.program := rfl
  rw [programSame] at execution
  obtain ⟨condition, conditionRead, conditionValue⟩ := checkTermEq_sound premises _ _ evidence.conditionProof
    image.read fp valid conditionChecked
  have one : image.read (fp * gpow evidence.condition) = some 1 := conditionRead.trans conditionValue.symm
  obtain ⟨destination, destinationRead, destinationValue⟩ := checkTermEq_sound premises _ _ evidence.destinationProof
    image.read fp valid destinationChecked
  have target : image.read (fp * gpow evidence.destination) = some (ofK (gpow 58481)) :=
    destinationRead.trans destinationValue.symm
  obtain ⟨region, regionRead⟩ := definedBy_sound premises _ evidence.regionDefined image.read fp valid regionChecked
  obtain ⟨count, countRead⟩ := definedBy_sound premises _ evidence.countDefined image.read fp valid countChecked
  obtain ⟨callee, frame, regionAt⟩ := ChildSplitCall.load_address image.read fp _ _ _ regionRead
  have countAt : image.read (callee * gpow 6) = some count := by
    have converted := Term.inFrame_sound (.local (gpow evidence.frame)) (.local (gpow 6)) image.read fp callee frame
    exact converted.symm.trans countRead
  simp only [Demand.check, Bool.and_eq_true, decide_eq_true_eq] at demand
  obtain ⟨actual, selected, actualInstruction⟩ := Option.map_eq_some_iff.mp demand.2
  have fetched := Range.fetch_raw MetaPrefix.raw start actual (by omega) selected
  rw [programSame, actualInstruction] at fetched
  obtain ⟨remaining, _, suffix⟩ := Dsl.jump_split Pinned.program image (gpow start) fp steps
    (gpow evidence.condition) (gpow evidence.destination) (gpow evidence.frame) (gpow 58481) callee
    (beforeSentinel Pinned.program start fp demand.1) fetched one target frame execution
  have calleeFact := ChildDigestRegion.whenNonempty_of_run image memoryBound initialized remaining callee region count regionAt countAt suffix
  exact (Postconditions.inFrame_iff (.local (gpow evidence.frame)) _ image.read fp callee frame).mpr calleeFact

end LeanVmSecurity.Recursion.Translation.Dsl.ChildDigestObservation
