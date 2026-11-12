/-
  Recursion.Theorems

  The end file: the end theorems against their statements, and their axioms.
-/

module

public import Recursion.Core
public import Recursion.Check
public import Recursion.Tree
public import Recursion.Generic
public import Recursion.Rom.Numbers
public import Recursion.Game

/-!
# The end theorems

`theorems` proves the end statements of `RecursionStatement`: the single-proof core at the
deployed Keccak (`SingleProofCore`), the escape checker's decision (`EscapeCheckDecides`), soundness
across recursion levels (`TreeSoundness`), the application statement (`ApplicationSoundness`),
knowledge soundness of the recursion (`RecursionKnowledgeSoundness`), the executable doom
(`LeanVmDoomDecides`) and the closed escape game's decision (`EscapeGameDecides`).
Their axioms are Lean's three. So are those of the ideal-model steps: the tree's events as the
deployed-Keccak instances of generic ones (`batchBadAt_eq`, `digestCollisionAt_eq`) and the bounds
against two random oracles (`Recursion.Rom`), which, as in leanVM, are proof steps and not end
statements.
-/

namespace Recursion

@[expose] public section

/-- **The end theorems.** -/
theorem theorems : SingleProofCore ∧ EscapeCheckDecides ∧ TreeSoundness ∧ ApplicationSoundness ∧
    RecursionKnowledgeSoundness ∧ LeanVmDoomDecides ∧ EscapeGameDecides :=
  ⟨singleProofCore, escapeCheckDecides, treeSoundness, applicationSoundness,
    fun D hG ↦ recursionKnowledgeSoundness D hG, leanVmDoomDecides, escapeGameDecides⟩

end
end Recursion

/-- info: 'Recursion.theorems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.theorems

/-- info: 'Recursion.batchBadAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.batchBadAt_eq

/-- info: 'Recursion.digestCollisionAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.digestCollisionAt_eq

/-- info: 'Recursion.Rom.coreEvents_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Rom.coreEvents_rom

/-- info: 'Recursion.Rom.coreBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Rom.coreBound_le

/-- info: 'Recursion.Rom.listCollision_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Rom.listCollision_rom

/-- info: 'Recursion.Rom.digestCollision_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Rom.digestCollision_rom

/-- info: 'Recursion.Rom.failure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Rom.failure_le

/-- info: 'Recursion.Rom.batching_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Rom.batching_rom
