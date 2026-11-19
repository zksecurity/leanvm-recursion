/-
  Recursion.Theorems

  The end file: soundness of aggregation for the Lean model of leanVM, against its statement, and
  the axioms of it and of the lemmas behind it.
-/

module

public import Recursion.Aggregation
public import Recursion.Cost
public import Recursion.TreeProgram.Run
public import Recursion.RootGuard
public import Recursion.HashReads
public import Recursion.Fresh
public import Recursion.Games
public import Recursion.Check
public import Recursion.Generic
public import Recursion.BadChallenges
public import Recursion.Density
public import Recursion.Seg.Test
public import Recursion.Seg.Guard
public import Recursion.Seg.Sparse
public import Recursion.Seg.Perm
public import Recursion.Rom.Numbers
public import LeanVM.Cost.Bounds.Guest.Budget
public import Recursion.Count.Referee
public import Recursion.Count.Decoder
public import Recursion.Count.WhirDecoder
public import Recursion.Count.Doom.Returns

/-!
# The end theorem

`aggregationSoundness` is soundness of aggregation for the Lean model of leanVM: the statement
`AggregationSoundness` (`RecursionStatement/Aggregation.lean`) at leanVM's compiled guest witness
decoder, with no hypothesis. Guest soundness enters as leanVM's theorem
(`compiledGuestKnowledgeSoundness`: leanVM's `guestKnowledge_of_decode`, from the compiled decoder's
specification within its budget), and the bound is `aggregationSoundness_of` at it. Its axioms are
Lean's three, and so are those of the lemmas behind it: the main lemma
`recursionKnowledgeSoundness`, the pointwise tree and application lemmas, the single-proof core,
the tree's events as the deployed-Keccak instances of generic ones (`batchBadAt_eq`, `digestCollisionAt_eq`) and the bounds
against two random oracles (`Recursion.Rom`).

`nodeExtractionComputed` and `extractorRunningTime` are the tree extractor's running time for the
Lean model of leanVM: the two parts of the statement `ExtractorRunningTime`
(`RecursionStatement/Cost.lean`) at leanVM's compiled extractor on evaluations and its compiled
guest witness decoder, `extractorRunningTime_of` at leanVM's guest soundness. Their axioms are
Lean's three.

`treeExtractorRunningTime` is the tree extractor as one program of the cost machine: the statement
`TreeExtractorRunningTime` (`RecursionStatement/Cost.lean`) at `treeExtractorProgram`
(`Recursion/TreeProgram/`), which holds leanVM's compiled extractor on evaluations and compiled
guest decoder and computes, besides their runs, the guest's seed, the listed evaluations and each
node's statement digest with Keccak-256 compiled on leanVM's compiled Keccak-f. Its axioms are
Lean's three.

The two facts about where the hash enters, which are not end statements, have their axioms checked
here too: every commitment's root is absorbed before the challenges that follow it
(`verifier_root_absorbed_before_challenge`, `Recursion/RootGuard.lean`), and the events and the
batching's bad challenge read the answers only where the runs evaluate them
(`Recursion/HashReads.lean`).

`witnessCIRefereeRunningTime` is the witness-CI referee's running time in a counting model: the
statement `WitnessCIRefereeRunningTime` (`RecursionStatement/RefereeCost.lean`): the counted referee
computes `witnessCIReferee compiledGuestWitnessDecoder d o` within `refereeBudget d o`. The tree is
priced at the tree program's budget (`treeExtractorRunningTime`) and the stack's list decoder at
the bound proved for leanVM's compiled decoder (`decodePrice_compiled`), the WHIR levels' list
decoding at the bound proved for leanVM's compiled pruning (`whirPrune_compiled`, its conditions
decided at every level of every admissible ladder); every relation doom asks of a candidate (the
commitment's `M3Holds`, the bus, GKR and table relations, the public-input phase, the Keccak
reduction's families, column claims and alive predicates, ring switching, a decoded stack's
agreement) and each WHIR level's tests (a decoded message's closeness, claim and out-of-domain
values, the weights evaluated from first-order descriptions), doom's tests and the verifier's
computation between two of its events, on a counted copy of leanVM's verifier program whose erasure
is leanVM's, are priced operation by operation, at prices set in this repository for field
operations, Keccak rounds and fixed-size helpers (listed in `RefereeCost.lean`). The budget is a sum
of these steps and of the compiled programs' budgets in the cost machine's word operations, not the
running time of a program of the cost machine.
The layout, the bus phase's result and the public input's claims, which the doom writes by their
definitions, are the values the walk of the verifier returns (`Steps.readAnnouncedSizesC_layout`,
`Steps.verifyBusBalanceC_retSplit`, `Steps.publicInputPhaseC_retSplit`). Their axioms are Lean's
three.

`freshMessageSoundness` is the bound with a number for claims on a fresh message: the statement
`FreshMessageSoundness` (`RecursionStatement/Fresh.lean`) at leanVM's compiled guest witness
decoder, `freshMessageSoundness_of` at leanVM's guest soundness, under the hypothesis
`FreshZeroTesting`. Its attempts are counted on the output, in their mean over the message
(`expectedAttempts`); `expectedAttemptsDepth` bounds them by the attempts at `maxTreeNodes d` nodes,
and `expectedAttempts_le` by those at `N` nodes where no output has more than `N` nodes carrying
the message. Its axioms are Lean's three.

`escapeInBadChallenges` places an escape of the witness game in a set of challenges that the
transcript before them fixes: for lists `L ⊆ L'` with no collision among the inputs of `L'`, a
group without openings that leaves doom on the history read on `L` is, read on `L'`, a group at a
reachable boundary whose challenges are bad on it (`BadChallenges`,
`RecursionStatement/BadChallenges.lean`): a history that reads fewer columns is doomed there and
is not doomed after them. `badChallengesDensity` bounds that set: at every reachable boundary, the
share of its challenges, discounted by the proof of work, is at most `2^-128`. Their axioms are
Lean's three.

`segmentDoomDecides`, `segmentKeysBound`, `segmentDoomReadsKeys` and `segmentDoomAfterProduct` are
leanVM's doom with Keccak's two twelve-round segments as parameters (`Seg.doomAt`,
`RecursionStatement/Seg/`): at Keccak's segments it decides leanVM's doom on reachable histories;
at any history it reads the segments at most at `2^37` states, the keys of the history
(`Seg.segmentKeys`); along the group from a boundary it reads them only at the keys of the boundary;
and after the first product read of the Keccak reduction it is the guard of the public input at
the segments and leanVM's doom. `Seg.splitTest` is it as a group test of the split experiment,
given the bound on its groups (`SplitDoomSparse`). Their axioms are Lean's three.

`segmentDoomSparse` is that bound at any two segment functions, bijective or not: from a doomed
reachable boundary, the group's escape, discounted by the proof of work before it, is at most
`2^-128` (`SegmentDoomSparse`). Its proof is leanVM's specification of the verifier with the
stack's root, the bus, the table sumcheck, the public input and the start of the Keccak reduction
at the segment functions, as a specification that bounds groups and has no rule for prover moves
(`Seg.leanVmSpec`, `GroupSpec`), whose doom the executable doom decides; the escape of a group is at
most its potential (`Seg.doomAt_esc_le`). `splitDoomSparse` is the bound at the two halves of the
split experiment, and `leanVmSplitTest` the doom at the two halves as a group test, at most `2^37`
half queries and escape `2^-128` per group. Their axioms are Lean's three.

`keccakTables` is the pair of Keccak's two twelve-round segments as permutations of the state,
whose segment functions are Keccak's segments and whose composition is Keccak-f[1600]
(`keccakTablesHalves`, `KeccakHalves`); at it the split experiment's test is leanVM's doom on
reachable histories (`splitDoomDecides`, `SplitDoomDecides`). Each round is injective on the
state's bits (`Seg.round_injective`) and so bijective. Their axioms are Lean's three.
-/

namespace Recursion

open LeanVM LeanVM.Node
open LeanVM.Cost (compiledGuestWitnessDecoder compiledEvaluationsExtractor)
open LeanVM.Protocol.Compile (Bytes Proof)
open scoped ENNReal

@[expose] public section

/-- **Guest soundness of leanVM's compiled decoder**, leanVM's theorem. -/
theorem compiledGuestKnowledgeSoundness :
    GuestKnowledgeSoundness compiledGuestWitnessDecoder :=
  LeanVM.Guest.End.guestKnowledge_of_decode
    (LeanVM.Cost.decoderProgram_spec LeanVM.Cost.Bounds.Guest.decoderPriceWithinBudget)

/-- **Soundness of aggregation for the Lean model of leanVM**: an accepted root whose signature and
DA claims are not held by the extracted tree is one of the five breaks. -/
theorem aggregationSoundness {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof (A ω).daRoot ∧
        ¬ (SignaturesHeld d (A ω).statement ((A ω).tree compiledGuestWitnessDecoder d) ∧
          DaHeld d (A ω).daRoot (A ω).statement ((A ω).tree compiledGuestWitnessDecoder d))} ≤
      Adv.aware μ A compiledGuestWitnessDecoder d +
        Adv.witnessCI μ A compiledGuestWitnessDecoder d +
        Adv.batchCI μ A compiledGuestWitnessDecoder d +
        Adv.membershipCI μ A compiledGuestWitnessDecoder d +
        Adv.collision μ A compiledGuestWitnessDecoder d :=
  aggregationSoundness_of _ compiledGuestKnowledgeSoundness μ A d

/-- The end statement, checked against the statement library. -/
example : AggregationSoundness compiledGuestWitnessDecoder := aggregationSoundness

/-- **Every node's extraction is a run of leanVM's compiled extractor on evaluations**, within
`nodeExtractorBudget`: its output, parsed, is the node's execution. -/
theorem nodeExtractionComputed (L : List Bytes) (s : NodeStatement) (π : Proof) :
    nodeExtractionRun compiledEvaluationsExtractor L s π = nodeExecution L s π :=
  nodeExtractionRun_eq L s π

/-- **The tree extractor's running time for the Lean model of leanVM**: a tree of depth `d` has at
most `maxTreeNodes d` nodes, and the budgets of the extractor and decoder runs behind it sum to at
most `maxTreeNodes d * (nodeExtractorBudget L + nodeDecoderBudget)`. -/
theorem extractorRunningTime (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof) :
    (extractTree compiledGuestWitnessDecoder L d s π).length ≤ maxTreeNodes d ∧
      treeRunsBudget compiledGuestWitnessDecoder L d s π ≤
        maxTreeNodes d * (nodeExtractorBudget L + nodeDecoderBudget) :=
  (extractorRunningTime_of _ compiledGuestKnowledgeSoundness).2 L d s π

/-- The running-time statement, checked against the statement library. -/
example : ExtractorRunningTime compiledEvaluationsExtractor compiledGuestWitnessDecoder :=
  ⟨nodeExtractionComputed, extractorRunningTime⟩

/-- **The tree extractor as one program of leanVM's cost machine**: `treeExtractorProgram`, of
size at most `treeExtractorSizeBound`, run on the guest program, the list, the depth, the root
statement and its proof within `treeExtractorBudget L d s`, outputs the tree: its output, parsed,
is `extractTree compiledGuestWitnessDecoder L d s π`. -/
theorem treeExtractorRunningTime (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof) :
    (Cost.outputWithin TreeProgram.treeExtractorProgram treeExtractorSizeBound
        (treeExtractorBudget L d s) (encodeTreeExtractorInput L d s π)).bind decodeTree =
      some (extractTree compiledGuestWitnessDecoder L d s π) :=
  TreeProgram.treeExtractorRunningTime_of L d s π

/-- The tree extractor's statement, checked against the statement library. -/
example : TreeExtractorRunningTime TreeProgram.treeExtractorProgram := treeExtractorRunningTime

/-- **The witness-CI referee's running time**, in the counting model of
`RecursionStatement/RefereeCost.lean`: the counted referee's value is
`witnessCIReferee compiledGuestWitnessDecoder d o`, and it takes at most `refereeBudget d o`
steps: the tree program's budget, the guest's seed, and at each node its statement's digest and
the escape checker at leanVM's doom, within `doomBound` at every prefix of the listed history.
Doom's relations, tests and weights and the verifier's computation between two of its events, on a
counted copy of leanVM's verifier program whose erasure is leanVM's, are priced operation by
operation at prices set in this repository. -/
theorem witnessCIRefereeRunningTime (d : ℕ) (o : TreeOutput) :
    (witnessCIRefereeCounted d o).val = witnessCIReferee compiledGuestWitnessDecoder d o ∧
      (witnessCIRefereeCounted d o).steps ≤ refereeBudget d o :=
  witnessCIRefereeRunningTime_of d o

/-- The referee's running-time statement, checked against the statement library. -/
example : WitnessCIRefereeRunningTime := witnessCIRefereeRunningTime

/-- **Soundness for fresh messages for the Lean model of leanVM**: under `FreshZeroTesting`, a
leanXMSS or leanSPHINCS claim on a uniformly random message, or a DA root that reaches it through
the listed inputs, is broken with probability at most
the awareness and collision advantages plus `κ` times the expected attempts times
`2^-128 + 17·2^-191 + (2^14 - 1)·2^-192`, plus `3·s·t·2^-256`. -/
theorem freshMessageSoundness (d s t : ℕ) (κ : ℝ≥0∞)
    (hZT : FreshZeroTesting compiledGuestWitnessDecoder d κ s t) (A : Cost.MachineProgram) :
    saltProb A s t (FreshClaimBroken compiledGuestWitnessDecoder d) ≤
      Adv.aware uniformMessage (outputOn A s t) compiledGuestWitnessDecoder d +
        Adv.collision uniformMessage (outputOn A s t) compiledGuestWitnessDecoder d +
        κ * expectedAttempts compiledGuestWitnessDecoder d A s t *
          (2⁻¹ ^ 128 + 17 * 2⁻¹ ^ 191 + (2 ^ 14 - 1) * 2⁻¹ ^ 192) +
        3 * (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 :=
  freshMessageSoundness_of _ compiledGuestKnowledgeSoundness d s t κ hZT A

/-- **The expected attempts in a tree of depth `d` for the Lean model of leanVM** are at most the
program's budget in Keccak-f evaluations and the verifier's calls at `maxTreeNodes d` nodes. -/
theorem expectedAttemptsDepth (d : ℕ) (A : Cost.MachineProgram) (s t : ℕ) :
    expectedAttempts compiledGuestWitnessDecoder d A s t ≤ attempts (maxTreeNodes d) t :=
  expectedAttempts_le_depth compiledGuestKnowledgeSoundness d A s t

/-- The fresh-message statement, checked against the statement library. -/
example : FreshMessageSoundness compiledGuestWitnessDecoder := freshMessageSoundness

/-- **An escape on a smaller list is a bad challenge of the transcript read on a larger,
collision-free list**: for lists `L ⊆ L'` with no collision among the inputs of `L'`, a group of
the history read on `L` that leaves doom and opens no column is, read on `L'`, a group at a
reachable boundary `h'` with the same challenges, among the bad challenges on `h'`. -/
theorem escapeInBadChallenges (prog : LeanVM.Semantics.LeanIsaProgram) (input : LeanVM.Semantics.PublicInput) :
    EscapeInBadChallenges prog input :=
  leavesDoom_badChallenges prog input

/-- **The bad challenges are rare**: at every reachable boundary, the share of the challenges bad
on it, discounted by the proof of work before the group, is at most `2^-128`. -/
theorem badChallengesDensity (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : LeanVM.Semantics.PublicInput) : BadChallengesDensity prog input :=
  badChallenges_rare prog input

/-- **At Keccak's segments, the doom at two segment functions decides leanVM's doom** on
reachable histories. -/
theorem segmentDoomDecides : SegmentDoomDecides :=
  fun prog input _ hr ↦ Seg.doomAt_deployed_iff prog input hr

/-- **The doom at two segment functions reads them at most at `2^37` states**, the keys of the
history. -/
theorem segmentKeysBound : SegmentKeysBound := Seg.segmentKeys_card_le

/-- **Along a group, the doom at two segment functions reads them only at the keys of its
boundary.** -/
theorem segmentDoomReadsKeys : SegmentDoomReadsKeys := Seg.doomAt_readsKeys

/-- **After the first product read, the doom at two segment functions is the guard of the public
input at the segments and leanVM's doom.** -/
theorem segmentDoomAfterProduct : SegmentDoomAfterProduct := Seg.restPubB_afterProduct

/-- **The groups of leanVM's doom at two segment functions are sparse**, at any segment
functions. -/
theorem segmentDoomSparse : SegmentDoomSparse := Seg.doomAt_sparse

/-- **The groups of the doom at the two halves are sparse.** -/
theorem splitDoomSparse (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : LeanVM.Semantics.PublicInput) : SplitDoomSparse prog input :=
  Seg.splitDoomSparse prog input

/-- **The doom at the two halves as a group test** of the split experiment, for every public
input: at most `2^37` half queries per group, escape at most `2^-128`. -/
def leanVmSplitTest (prog : LeanVM.Semantics.LeanIsaProgram) :
    ∀ input, Split.GroupTest (programOf prog input) (2 ^ 37) ((2 : ℝ≥0∞)⁻¹ ^ 128) :=
  Seg.leanVmSplitTest prog

/-- **Keccak's halves as tables**: Keccak's two twelve-round segments as permutations. -/
noncomputable def keccakTables : Split.Tables := Seg.keccakTables

/-- **Keccak's tables are Keccak's halves**: their segment functions are Keccak's segments and
their composition `V ∘ U` is Keccak-f[1600]. -/
theorem keccakTablesHalves : KeccakHalves keccakTables := Seg.keccakTables_halves

/-- **At Keccak's halves, the split experiment's test is leanVM's doom** on reachable histories. -/
theorem splitDoomDecides : SplitDoomDecides keccakTables := Seg.splitDoomDecides

/-- Keccak's halves and the test at them, checked against the statement library. -/
example : ∃ T, KeccakHalves T ∧ SplitDoomDecides T :=
  ⟨keccakTables, keccakTablesHalves, splitDoomDecides⟩

/-- The lemmas behind the end theorems, checked against the statement library. -/
example : RecursionKnowledgeSoundness := fun D hG _ μ A d ↦ recursionKnowledgeSoundness D hG μ A d

example : WitnessCIRefereeDecides := witnessCIReferee_iff

example : LeanVmDoomDecides := leanVmDoomDecides

example : EscapeGameDecides := escapeGameDecides

example : EscapeCheckDecides := escapeCheckDecides

example : DaMatrixEncodes := fun _ hc ↦ daMatrix_encodes hc

example : RootAbsorbedBeforeChallenge :=
  fun prog input π _ _ hij _ _ _ _ hi hj ↦ verifier_root_absorbed_before_challenge prog input π hij hi hj

example : ExpectedAttemptsDepth compiledGuestWitnessDecoder := expectedAttemptsDepth

example (D : Cost.MachineProgram) : ExpectedAttemptsBound D :=
  fun _ _ _ _ _ h ↦ expectedAttempts_le (D := D) h

/-- The main lemma at the compiled decoder. -/
theorem recursionKnowledgeSoundness_compiled {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput)
    (d : ℕ) :
    μ.toOuterMeasure {ω | RootAccepted (A ω).statement (A ω).proof (A ω).daRoot ∧
        ¬ TreeGood ((A ω).tree compiledGuestWitnessDecoder d)} ≤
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

/-- info: 'Recursion.nodeExtractionComputed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.nodeExtractionComputed

/-- info: 'Recursion.extractorRunningTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.extractorRunningTime

/-- info: 'Recursion.treeExtractorRunningTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.treeExtractorRunningTime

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

/-- info: 'Recursion.daMatrix_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.daMatrix_encodes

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

/-- info: 'Recursion.verifier_root_absorbed_before_challenge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.verifier_root_absorbed_before_challenge

/-- info: 'Recursion.root_absorbed_before_challenge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.root_absorbed_before_challenge

/-- info: 'Recursion.challenge_eq_challengeAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.challenge_eq_challengeAfter

/-- info: 'Recursion.powWork_eq_challengeAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.powWork_eq_challengeAfter

/-- info: 'Recursion.leanVmVerifier_eq_verifierTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.leanVmVerifier_eq_verifierTrace

/-- info: 'Recursion.simulateQ_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.simulateQ_congr

/-- info: 'Recursion.unlisted_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.unlisted_congr

/-- info: 'Recursion.incompleteQueryEscape_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.incompleteQueryEscape_congr

/-- info: 'Recursion.witnessEscape_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.witnessEscape_congr

/-- info: 'Recursion.batchBadWith_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.batchBadWith_congr

/-- info: 'Recursion.witnessCIRefereeRunningTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.witnessCIRefereeRunningTime

/-- info: 'Recursion.decodePrice_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.decodePrice_compiled

/-- info: 'Recursion.Steps.whirPrune_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Steps.whirPrune_compiled

/-- info: 'Recursion.Steps.readAnnouncedSizesC_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Steps.readAnnouncedSizesC_layout

/-- info: 'Recursion.Steps.verifyBusBalanceC_retSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Steps.verifyBusBalanceC_retSplit

/-- info: 'Recursion.Steps.publicInputPhaseC_retSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Steps.publicInputPhaseC_retSplit

/-- info: 'Recursion.freshMessageSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.freshMessageSoundness

/-- info: 'Recursion.freshMessageSoundness_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.freshMessageSoundness_of

/-- info: 'Recursion.xmss_claim_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.xmss_claim_event

/-- info: 'Recursion.sphincs_claim_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.sphincs_claim_event

/-- info: 'Recursion.certEscapeBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.certEscapeBound_le

/-- info: 'Recursion.da_digest_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.da_digest_event

/-- info: 'Recursion.membershipDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.membershipDensity_le

/-- info: 'Recursion.expectedAttemptsDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.expectedAttemptsDepth

/-- info: 'Recursion.expectedAttempts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.expectedAttempts_le

/-- info: 'Recursion.escapeInBadChallenges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.escapeInBadChallenges

/-- info: 'Recursion.badChallengesDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.badChallengesDensity

/-- info: 'Recursion.segmentDoomDecides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.segmentDoomDecides

/-- info: 'Recursion.segmentKeysBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.segmentKeysBound

/-- info: 'Recursion.segmentDoomReadsKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.segmentDoomReadsKeys

/-- info: 'Recursion.segmentDoomAfterProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.segmentDoomAfterProduct

/-- info: 'Recursion.Seg.splitTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Seg.splitTest

/-- info: 'Recursion.Seg.splitDoom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Seg.splitDoom_iff

/-- info: 'Recursion.segmentDoomSparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.segmentDoomSparse

/-- info: 'Recursion.splitDoomSparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.splitDoomSparse

/-- info: 'Recursion.leanVmSplitTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.leanVmSplitTest

/-- info: 'Recursion.keccakTables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.keccakTables

/-- info: 'Recursion.keccakTablesHalves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.keccakTablesHalves

/-- info: 'Recursion.splitDoomDecides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.splitDoomDecides

/-- info: 'Recursion.Seg.doomAt_esc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Seg.doomAt_esc_le
