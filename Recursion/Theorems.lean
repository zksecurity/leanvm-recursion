/-
  Recursion.Theorems

  The end file: soundness of aggregation for the deployed leanVM, against its statement, and the
  axioms of it and of the lemmas behind it.
-/

module

public import Recursion.Aggregation
public import Recursion.Cost
public import Recursion.Games
public import Recursion.Check
public import Recursion.Generic
public import Recursion.Rom.Numbers
public import LeanVM.Cost.Bounds.Guest.Budget

/-!
# The end theorem

`aggregationSoundness` is soundness of aggregation for the deployed leanVM: the statement
`AggregationSoundness` (`RecursionStatement/Aggregation.lean`) at leanVM's compiled guest witness
decoder, with no hypothesis. Guest soundness enters as leanVM's theorem
(`compiledGuestKnowledgeSoundness`: leanVM's `guestKnowledge_of_decode`, from the compiled decoder's
specification within its budget), and the bound is `aggregationSoundness_of` at it. Its axioms are
Lean's three, and so are those of the lemmas behind it: the main lemma
`recursionKnowledgeSoundness`, the pointwise tree and application lemmas, the single-proof core, the
escape checker and the computed doom with the witness-CI referee, the tree's events as the
deployed-Keccak instances of generic ones (`batchBadAt_eq`, `digestCollisionAt_eq`) and the bounds
against two random oracles (`Recursion.Rom`).

`extractorRunningTime` is the tree extractor's running time for the deployed leanVM: the statement
`ExtractorRunningTime` (`RecursionStatement/Cost.lean`) at leanVM's compiled extractor on
evaluations and its compiled guest witness decoder, `extractorRunningTime_of` at leanVM's guest
soundness. Its axioms are Lean's three.
-/

namespace Recursion

open LeanVM LeanVM.Node
open LeanVM.Cost (compiledGuestWitnessDecoder)
open scoped ENNReal

@[expose] public section

/-- **Guest soundness of leanVM's compiled decoder**, leanVM's theorem. -/
theorem compiledGuestKnowledgeSoundness :
    GuestKnowledgeSoundness compiledGuestWitnessDecoder :=
  LeanVM.Guest.End.guestKnowledge_of_decode
    (LeanVM.Cost.decoderProgram_spec LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget)

/-- **Soundness of aggregation for the deployed leanVM**: an accepted root whose signature and DA
claims are not held by the extracted tree is one of the four breaks. -/
theorem aggregationSoundness {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof ∧
        ¬ (SignaturesHeld d (A ω).statement (treeOf A compiledGuestWitnessDecoder d ω) ∧
          DaHeld d (A ω).statement (treeOf A compiledGuestWitnessDecoder d ω))} ≤
      Adv.aware μ A compiledGuestWitnessDecoder d +
        Adv.witnessCI μ A compiledGuestWitnessDecoder d +
        Adv.batchCI μ A compiledGuestWitnessDecoder d +
        Adv.collision μ A compiledGuestWitnessDecoder d :=
  aggregationSoundness_of _ compiledGuestKnowledgeSoundness μ A d

/-- The end statement, checked against the statement library. -/
example : AggregationSoundness compiledGuestWitnessDecoder := aggregationSoundness

/-- **The tree extractor's running time for the deployed leanVM**: leanVM's compiled extractor on
evaluations computes every node's execution within `nodeExtractorBudget`, a tree of depth `d` has
at most `maxTreeNodes d` nodes, and the budgets of the runs behind it sum to at most
`maxTreeNodes d * (nodeExtractorBudget L + nodeDecoderBudget)`. -/
theorem extractorRunningTime :
    ExtractorRunningTime LeanVM.Cost.compiledEvaluationsExtractor compiledGuestWitnessDecoder :=
  extractorRunningTime_of _ compiledGuestKnowledgeSoundness

/-- The main lemma at the compiled decoder. -/
theorem recursionKnowledgeSoundness_compiled {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput)
    (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof ∧
        ¬ TreeGood (treeOf A compiledGuestWitnessDecoder d ω)} ≤
      Adv.aware μ A compiledGuestWitnessDecoder d +
        Adv.witnessCI μ A compiledGuestWitnessDecoder d +
        Adv.batchCI μ A compiledGuestWitnessDecoder d +
        Adv.collision μ A compiledGuestWitnessDecoder d :=
  recursionKnowledgeSoundness _ compiledGuestKnowledgeSoundness μ A d

end
end Recursion

/-- info: 'Recursion.aggregationSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.aggregationSoundness

/-- info: 'Recursion.extractorRunningTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.extractorRunningTime

/-- info: 'Recursion.recursionKnowledgeSoundness_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.recursionKnowledgeSoundness_compiled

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
