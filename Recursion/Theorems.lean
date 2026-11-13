/-
  Recursion.Theorems

  The end file: soundness of aggregation against its statement, and the axioms of it and of the
  lemmas behind it.
-/

module

public import Recursion.Aggregation
public import Recursion.Games
public import Recursion.Check
public import Recursion.Generic
public import Recursion.Rom.Numbers

/-!
# The end theorem

`aggregationSoundness_of` proves `AggregationSoundness D` (`RecursionStatement/Aggregation.lean`)
for every decoder program `D` with leanVM's guest soundness. Its axioms are Lean's three, and so
are those of the lemmas behind it: the main lemma `recursionKnowledgeSoundness`, the pointwise tree
and application lemmas, the single-proof core, the escape checker and the computed doom with the
witness-CI referee, the tree's events as the deployed-Keccak instances of generic ones
(`batchBadAt_eq`, `digestCollisionAt_eq`) and the bounds against two random oracles
(`Recursion.Rom`).
-/

namespace Recursion

open LeanVM LeanVM.Node

/-- The end statement, checked against the statement library. -/
example (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D) : AggregationSoundness D :=
  aggregationSoundness_of D hG

end Recursion

/-- info: 'Recursion.aggregationSoundness_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.aggregationSoundness_of

/-- info: 'Recursion.recursionKnowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.recursionKnowledgeSoundness

/-- info: 'Recursion.treeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.treeSoundness

/-- info: 'Recursion.applicationSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.applicationSoundness

/-- info: 'Recursion.singleProofCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.singleProofCore

/-- info: 'Recursion.escapeCheckDecides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.escapeCheckDecides

/-- info: 'Recursion.leanVmDoomDecides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.leanVmDoomDecides

/-- info: 'Recursion.escapeGameDecides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.escapeGameDecides

/-- info: 'Recursion.witnessCIReferee_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.witnessCIReferee_iff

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
