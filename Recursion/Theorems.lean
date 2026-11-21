/-
  Recursion.Theorems

  The end file: soundness of aggregation for the Lean model of leanVM, for claims on a uniformly
  random message, against its statement, and the axioms of it and of the lemmas behind it.
-/

module

public import Recursion.Cost
public import Recursion.TreeProgram.Run
public import Recursion.RootGuard
public import Recursion.HashReads
public import Recursion.Aggregation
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
public import Recursion.Salted.Soundness
public import Recursion.Salted.Evaluations
public import Recursion.Extractor.Valid
public import Recursion.Extractor.Replay
public import Recursion.Extractor.FrontDoom
public import Recursion.Extractor.TheoremE
public import Recursion.Extractor.LargerQ
public import Recursion.Extractor.Larger
public import Recursion.Extractor.QueryDensity
public import Recursion.Extractor.Reduce
public import Recursion.Extractor.Interpolate
public import Recursion.SecondDigest.Theorem
public import Recursion.SecondDigest.Facts
public import Recursion.SecondDigest.Split
public import Recursion.Decoder.Locator
public import Recursion.ErasureCost.DecoderEq
public import Recursion.ErasureCost.Figures
public import Recursion.ErasureCost.MarkedCost
public import Recursion.ErasureCost.IndexCost
public import Recursion.ErasureCost.BackwardEq
public import Recursion.ErasureTree.Figures
public import Recursion.NodeExtractor.WhirCost
public import Recursion.NodeExtractor.WhirOpening
public import Recursion.NodeExtractor.GkrCost
public import Recursion.NodeExtractor.TableCost
public import Recursion.NodeExtractor.KeccakCost
public import Recursion.NodeExtractor.RingCost
public import Recursion.NodeExtractor.BusCost
public import Recursion.NodeExtractor.LayoutCost
public import Recursion.NodeExtractor.Front
public import Recursion.NodeExtractor.FrontCost
public import Recursion.NodeExtractor.Soundness
public import Recursion.NodeExtractor.Figures

/-!
# The end theorem

`aggregationSoundness` is soundness of aggregation for the Lean model of leanVM, for claims on a
uniformly random message: the statement `AggregationSoundness`
(`RecursionStatement/Aggregation.lean`), with its hypothesis on Keccak written out. Guest soundness
enters as leanVM's theorem at its compiled guest witness decoder (`compiledGuestKnowledgeSoundness`,
`Recursion/Tree.lean`), and the proof is the union bound over the three events on the message
(`claimsNotHeld_cases`, `Recursion/Aggregation.lean`). Its axioms are Lean's three, and so are those
of the lemmas behind it: the single-proof core, the pointwise tree and application lemmas
(`treeSoundness`, `applicationSoundness`), the events on a claim's path (`xmss_claim_event`,
`sphincs_claim_event`, `da_digest_event`), the errors (`roundError_le`, `batchingError_eq`,
`membershipError_le`, `batching_add_membership_le`), the tree's events as the deployed-Keccak
instances of generic ones (`batchBadAt_eq`, `digestCollisionAt_eq`) and the bounds against two
random oracles (`Recursion.Rom`).

`nodeExtractionComputed` and `extractorRunningTime` are the tree extractor's running time for the
Lean model of leanVM: the two parts of the statement `ExtractorRunningTime`
(`RecursionStatement/Cost.lean`) at leanVM's compiled extractor on evaluations, from the node count
(`length_extractTree_le`) and the runs' budgets (`treeRunsBudget_le`). Their axioms are Lean's
three.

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

`escapeInBadChallenges` places an escape of the witness game in a set of challenges that the
transcript before them fixes: for lists `L ⊆ L'` with no collision among the inputs of `L'`, a
group without openings that leaves doom on the history read on `L` is, read on `L'`, a group at a
reachable boundary whose challenges are bad on it (`BadChallenges`,
`RecursionStatement/BadChallenges.lean`): a history that reads fewer columns is doomed there and
is not doomed after them. `badChallengesDensity` bounds that set: at every reachable boundary, the
share of its challenges, discounted by the proof of work, is at most `2^-128`. Their axioms are
Lean's three.

`segmentKeysBound`, `segmentDoomReadsKeys` and `segmentDoomAfterProduct` are about leanVM's doom
with Keccak's two twelve-round segments as parameters (`doomAt`, `RecursionStatement/Doom/`), which
at Keccak's segments is `leanVmDoom` and decides leanVM's doom on reachable histories
(`LeanVmDoomDecides`): at any history it reads the segments at most at `2^37` states, the keys of
the history (`Seg.segmentKeys`); along the group from a boundary it reads them only at the keys of
the boundary; and after the first product read of the Keccak reduction it is the guard of the
public input at the segments and leanVM's doom. `Seg.splitTest` is it as a group test of the split
experiment, given the bound on its groups (`SplitDoomSparse`). Their axioms are Lean's three.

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

**The salted leanVM**, its guest a parameter (`RecursionStatement/Salted/`). `saltedTreeRecordsWin`
(`SaltedTreeRecordsWin`): for a knowledge-sound salted guest, every salt and tree output, an
accepted root whose claims the tree extracted under the salt's seed with the erasure-decoding
extractor does not hold, with awareness not broken, makes the records of every list of that tree's distinct nodes win one of the four local
games. `saltedReduction` (`SaltedReduction`): for a tree extractor program that outputs the salted
tree's distinct nodes within its budget at a number of nodes, the probability over the salt of that
event for an adversary program, on trees of at most that many distinct nodes, is at most the sum of
the reduction program's winning probabilities in the local games, the reduction program running the
adversary, the extractor and the records writer. `saltedAggregationSoundness`
(`SaltedAggregationSoundness`): under the hypothesis on Keccak on the local games, written out, the
event has probability at most the bound with the numbers `2^-128` and `2^-177`, at the adversary's
bit length and the bits the reduction adds (`bitLength_reductionProgram_le`). They rest on the
statement about one proof for the erasure-decoding extractor (`erasureCore`) at the verifier with
a second public digest and the answers under the salt's seed and the salted tree (`tree_soundAt`).
`recordsCheckWithinEvaluations` (`RecordsCheckWithinEvaluations`): the challenger's check of any
records, its calls to Keccak-256 and Keccak-f[1600] answered by Keccak, evaluates Keccak-f[1600] at
most `Records.evaluations` times, the count of checking evaluations in the hypothesis on Keccak.
Their axioms are Lean's three.

**The verifier with a second public digest** (`RecursionStatement/SecondDigest/`): leanVM's verifier
with a second digest in memory words `2` and `3`, bound by the public-input phase with its one
challenge at `(r, 1, 0, …, 0)` and absorbed in the seed call. `secondDigestCertificate`
(`LeanVmCertificate₂`): for every program and public input of two digests, the verifier program
has a doom certificate (`SecondDigest.leanVmCert₂`) whose every group's error, discounted by the
proof of work before it, is at most `2^-128` (`SecondDigest.leanVmCert₂_bound`), and at which a
proof accepted under a cache's answers, without an extracted stack that satisfies the relation for
the first digest and holds the second, has a doomed boundary
(`SecondDigest.doomed_of_not_extracted₂`). Their axioms are Lean's three.

**The erasure decoder** (`RecursionStatement/ErasureDecoder.lean`), with which the erasure-decoding
extractor decodes a level's lanes. `erasureDecoderCorrect` (`Decoder.ErasureDecoderCorrect`): on a
word that agrees with a codeword of leanVM's code at every present column, with at least `2^κ`
distinct present columns, it returns the codeword's message. `erasureDecoderIsInterpolation`: on
`2^κ` distinct columns it is the reference decoder `interpolate` at any values. Their axioms are
Lean's three.

`erasureLevelDecodeCompiled` is the erasure decoder of a level as a program of leanVM's cost
machine (`Recursion/ErasureCost/`): in every program holding its bodies, the compiled
`levelDecodeM` returns the lanes the decoder `decode` returns with the columns' locator, on `2^κ`
strictly increasing columns below `2^(κ+R)`, within `levelDecodePrice κ R ℓ B`
(`RecursionStatement/ErasureCost.lean`) for a reader of the word's values of price at most `B`.
The parts' prices (`locatorC_cost`, `decodeLimbMC_cost`, `decodeMC_cost`, the transforms by any
plan `planFwdQ_cost`, `planInvQ_cost`) and the machine's limb decoder's equality with
`decodeLimb` (`decodeLimbM_eq`) are pinned with it, and `erasureDecoderFigures` evaluates the
locator's and a limb's prices at the six codes of leanVM's largest admissible shape. Their axioms
are Lean's three.

`erasureMarkedInversionCompiled` is the marked inversion of a Merkle tree through leanVM's preimage
index as a program of the cost machine: in every program holding its bodies, the compiled
`markedLeavesIn` on the index of a list's answered pairs returns the extractor's marked leaves
(`markedLeaves` at `listIndex`, whose word is `markedWord`), within `markedLeavesPrice
(lookupPrice D W) w h`. The lookup's price (`preimageLookup_cost`) rests on the invariant of the
preimage index of any pairs (`preimageIndex_good`: a good sorted map whose weights sum to the
number of pairs), pinned with it; `erasureMarkedFigures` evaluates the six inversions of the
largest shape. Their axioms are Lean's three.

`erasureListIndexCompiled` is the index of the list built once as a program of the cost machine:
the compiled `listedIndexOf` computes the digests of the listed inputs of at most `512` bytes with
the repository's compiled Keccak-256 and enters them into leanVM's preimage index, within
`listedIndexPrice N D W` for `N ≤ 2^D` inputs; at every length of at most `512` bytes the index
answers as the list's index `listIndex keccakAnswers L`, so the marked inversion through it is the
extractor's. `listedIndexPrice_39` is its price at `D = 39`. Their axioms are Lean's three.

`erasureBackwardCompiled` is the extractor's backward pass, without the verifier, as a program of
the cost machine: on the roots, the levels, their fold challenges and the residual, the compiled
`backwardTop` inverts the committed words through the list's index and runs the levels from the
last to the first (the lanes of every column, the encoding of the message by leanVM's `novelFwd`,
the folds, the agreeing columns, the erasure decoder of the level); it returns lanes exactly when
the extractor's `backward` does on the words the roots commit to through `listIndex`, and then the
same lanes, within `backwardTopPrice` (`RecursionStatement/ErasureCost.lean`), a formula in the
ladder's folds and rate exponents, the roots' heights and widths and the residual's length.
`erasureBackwardFigures` evaluates it at the largest shape. Their axioms are Lean's three.
`saltedTreeExtractorSoundness` is soundness of salted aggregation with the salted tree extractor
program (`Recursion/ErasureTree/`), without a hypothesis on a tree extractor: for a knowledge-sound
salted guest whose decoder decodes within `B` and `C` (`SaltedGuest.DecodesWithin`) and a node
extractor that extracts for it (`NodeExtractor.Extracts`: a program of the cost machine computing
the erasure-decoding extractor of the verifier with a second public digest at a node, within its
price), the bound of `saltedAggregationSoundness` holds at the reduction's budget with the
extractor's budget formula (`saltedReductionBudget`, `saltedTreeBudget` in
`RecursionStatement/Salted/TreeProgram.lean`). `saltedTreeExtractorExtracts` is the tree extractor
it rests on: the program, whose budget is `saltedTreeBudget`, extracts the salted tree's distinct
nodes (`TreeExtractor.Extracts`). Its parts are pinned with it: the index of the list under the
keyed hash (`keyedIndexCompiled`, within `keyedIndexPrice`), the node table's walk listing the
distinct nodes (`nodeTableDistinct`), and the validity for both digests of what the extractor of
the verifier with a second public digest returns (`secondDigestExtractorValid`). The figures at
leanVM's largest shape (`RecursionStatement/Salted/Figures.lean`) are pinned as
`saltedTreeExtractorBudgetFigures`, the extractor's budget at trees of `40`, `273` and `1,300`
distinct nodes, and `saltedTreeExtractorFigures`, the resulting bounds `2^-63`, `2^-60` and
`2^-58`. Their axioms are Lean's three.
`saltedNodeProgramSoundness` is `saltedTreeExtractorSoundness` at the node extractor program
`nodeExtractorOf G acceptedProofSize` (`Recursion/NodeExtractor/`), with no hypothesis on a program
besides the guest's: the verifiers with a second public digest accept only proofs of the accepted
shape (`acceptedProofShape`), whose size is at most `acceptedProofSize = 706579`
(`acceptedProofSizeFigure`), so every proof the deferring verifier accepts under a seed's keyed hash
has at most that size (`acceptedProofsWithin`). `saltedNodeProgramFigures` is the bounds `2^-63`,
`2^-60` and `2^-58` at that node extractor. Their axioms are Lean's three.
-/

namespace Recursion

open LeanVM LeanVM.Node
open LeanVM.Cost (compiledEvaluationsExtractor)
open LeanVM.Protocol.Compile (Bytes Proof)
open scoped ENNReal

@[expose] public section

/-- **Aggregation soundness for the Lean model of leanVM**: if one Keccak-f evaluation takes
`keccakCost` steps of the cost machine and for every program, depth and budget an escape, a bad
batching challenge and a bad membership challenge on a uniformly random message each have
probability at most the Keccak-f evaluations in play times its error, plus `A.size·budget·2^-256`,
then the root is accepted, a claim on the message is not held, and the output breaks neither
awareness nor collision resistance with probability at most the Keccak-f evaluations in play times
`2^-128 + 2^-177`, plus `3·A.size·budget·2^-256`. -/
theorem aggregationSoundness (keccakCost : ℕ)
    (hKeccak : ∀ (A : Cost.MachineProgram) (depth budget : ℕ),
      Pr[message | ∃ o ∈ A.treeOutput budget message, EscapeOnMessage depth message o] ≤
          keccakEvaluations keccakCost depth budget * roundError Guest.guestProgram +
            (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 ∧
        Pr[message | ∃ o ∈ A.treeOutput budget message, BadBatchingOnMessage depth message o] ≤
          keccakEvaluations keccakCost depth budget * batchingError +
            (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 ∧
        Pr[message | ∃ o ∈ A.treeOutput budget message, BadMembershipOnMessage depth message o] ≤
          keccakEvaluations keccakCost depth budget * membershipError +
            (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256)
    (A : Cost.MachineProgram) (depth budget : ℕ) :
    Pr[message | ∃ o ∈ A.treeOutput budget message,
        RootAccepted o.statement o.proof o.daRoot ∧ ¬ MessageClaimsHeld depth message o ∧
        ¬ BreaksAwareness depth o ∧ ¬ FindsCollision depth o] ≤
      keccakEvaluations keccakCost depth budget * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
        3 * (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 := by
  obtain ⟨h1, h2, h3⟩ := hKeccak A depth budget
  simp only [uniformProbability] at h1 h2 h3 ⊢
  set μ := (Cslib.Probability.PMF.uniformOfFintype HashSig.Message).toOuterMeasure
  let S1 := {message | ∃ o ∈ A.treeOutput budget message, EscapeOnMessage depth message o}
  let S2 := {message | ∃ o ∈ A.treeOutput budget message, BadBatchingOnMessage depth message o}
  let S3 := {message | ∃ o ∈ A.treeOutput budget message, BadMembershipOnMessage depth message o}
  have hsub : {message | ∃ o ∈ A.treeOutput budget message,
      RootAccepted o.statement o.proof o.daRoot ∧ ¬ MessageClaimsHeld depth message o ∧
        ¬ BreaksAwareness depth o ∧ ¬ FindsCollision depth o} ⊆ S1 ∪ S2 ∪ S3 := by
    rintro message ⟨o, ho, hacc, hnh, hna, hnc⟩
    rcases claimsNotHeld_cases hacc hnh with h | h | h | h | h
    · exact absurd h hna
    · exact absurd h hnc
    · exact Or.inl (Or.inl ⟨o, ho, h⟩)
    · exact Or.inl (Or.inr ⟨o, ho, h⟩)
    · exact Or.inr ⟨o, ho, h⟩
  refine (MeasureTheory.measure_mono hsub).trans ?_
  refine ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [batchingError_eq]
  calc
    _ ≤ keccakEvaluations keccakCost depth budget * 2⁻¹ ^ 128 +
          (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 +
        (keccakEvaluations keccakCost depth budget * (17 * 2⁻¹ ^ 191) +
          (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256) +
        (keccakEvaluations keccakCost depth budget * ((2 ^ 14 - 1) * 2⁻¹ ^ 192) +
          (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256) := by
      gcongr
      · exact roundError_le _
      · exact membershipError_le
    _ = keccakEvaluations keccakCost depth budget *
            (2⁻¹ ^ 128 + (17 * 2⁻¹ ^ 191 + (2 ^ 14 - 1) * 2⁻¹ ^ 192)) +
          3 * (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 := by
      ring
    _ ≤ keccakEvaluations keccakCost depth budget * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
          3 * (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 := by
      gcongr
      exact batching_add_membership_le

/-- The aggregation statement, checked against the statement library. -/
example : AggregationSoundness := aggregationSoundness

/-- **Every node's extraction is a run of leanVM's compiled extractor on evaluations**, within
`nodeExtractorBudget`: its output, parsed, is the node's execution. -/
theorem nodeExtractionComputed (L : List Bytes) (s : NodeStatement) (π : Proof) :
    nodeExtractionRun compiledEvaluationsExtractor L s π = nodeExecution L s π :=
  nodeExtractionRun_eq L s π

/-- **The tree extractor's running time for the Lean model of leanVM**: a tree of depth `depth`
has at most `maxTreeNodes depth` nodes, and the budgets of the extractor and decoder runs behind it
sum to at most `maxTreeNodes depth * (nodeExtractorBudget L + nodeDecoderBudget)`. -/
theorem extractorRunningTime (L : List Bytes) (depth : ℕ) (s : NodeStatement) (π : Proof) :
    (extractTree L depth s π).length ≤ maxTreeNodes depth ∧
      treeRunsBudget L depth s π ≤
        maxTreeNodes depth * (nodeExtractorBudget L + nodeDecoderBudget) :=
  ⟨length_extractTree_le L depth s π, (treeRunsBudget_le L depth s π).trans
    (Nat.mul_le_mul_right _ (length_extractTree_le L depth s π))⟩

/-- The running-time statement, checked against the statement library. -/
example : ExtractorRunningTime compiledEvaluationsExtractor :=
  ⟨nodeExtractionComputed, extractorRunningTime⟩

/-- **The tree extractor as one program of leanVM's cost machine**: `treeExtractorProgram`, of
size at most `treeExtractorSizeBound`, run on the guest program, the list, the depth, the root
statement and its proof within `treeExtractorBudget L depth s`, outputs the tree: its output,
parsed, is `extractTree L depth s π`. -/
theorem treeExtractorRunningTime (L : List Bytes) (depth : ℕ) (s : NodeStatement) (π : Proof) :
    (Cost.outputWithin TreeProgram.treeExtractorProgram treeExtractorSizeBound
        (treeExtractorBudget L depth s) (encodeTreeExtractorInput L depth s π)).bind decodeTree =
      some (extractTree L depth s π) :=
  TreeProgram.treeExtractorRunningTime_of L depth s π

/-- The tree extractor's statement, checked against the statement library. -/
example : TreeExtractorRunningTime TreeProgram.treeExtractorProgram := treeExtractorRunningTime

/-- **An escape on a smaller list is a bad challenge of the transcript read on a larger,
collision-free list**: for lists `L ⊆ L'` with no collision among the inputs of `L'`, a group of
the history read on `L` that leaves doom and opens no column is, read on `L'`, a group at a
reachable boundary `h'` with the same challenges, among the bad challenges on `h'`. -/
theorem escapeInBadChallenges (prog : LeanVM.Semantics.LeanIsaProgram) (input : LeanVM.Semantics.PublicInput) :
    EscapeInBadChallenges (seededLeanVm prog input) :=
  leavesDoom_badChallenges (seededLeanVm prog input)

/-- **The bad challenges are rare**: at every reachable boundary, the share of the challenges bad
on it, discounted by the proof of work before the group, is at most `2^-128`. -/
theorem badChallengesDensity (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : LeanVM.Semantics.PublicInput) : BadChallengesDensity (seededLeanVm prog input) :=
  badChallenges_rare prog input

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
example : WitnessCIRefereeDecides := witnessCIReferee_iff

example : LeanVmDoomDecides := leanVmDoomDecides

example : EscapeGameDecides := escapeGameDecides

example : EscapeCheckDecides := escapeCheckDecides

example : DaMatrixEncodes := fun _ hc ↦ daMatrix_encodes hc

example : RootAbsorbedBeforeChallenge :=
  fun prog input π _ _ hij _ _ _ _ hi hj ↦ verifier_root_absorbed_before_challenge prog input π hij hi hj

/-- The salted statements, checked against the statement library. -/
example : Salted.SaltedTreeRecordsWin := Salted.saltedTreeRecordsWin

example : Salted.SaltedReduction := Salted.saltedReduction

example : Salted.SaltedAggregationSoundness := Salted.saltedAggregationSoundness

example : Salted.RecordsCheckWithinEvaluations := Salted.recordsCheckWithinEvaluations

/-! ## The erasure-decoding extractor -/

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.KeccakHash in
/-- **Whatever the erasure-decoding extractor returns is a valid execution.** -/
theorem erasureExtractorValid (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (pre : Digest → ℕ → Option Bytes)
    (perm : KeccakState → Option KeccakState) (π : Proof) (t : Execution prog)
    (h : extractE (seededLeanVm prog input) hash pre perm π = some t) : ValidExecution prog input t :=
  extractE_valid h

/-- **R on a larger list**: a group whose challenges are bad on its boundary read on a list is
such a group on every larger list without a collision. -/
theorem badGroupOnLargerList (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : LeanVM.Semantics.PublicInput) : BadGroupOnLargerList (seededLeanVm prog input) :=
  badGroup_larger (seededLeanVm prog input)

/-- **The density of Q** at a level with a next commitment: at most `2^-128` after the proof of
work. -/
theorem queryPassDensityAtLevel : QueryPassDensity := queryPassDensity

/-- **The density of Q** at the last level: at most `2^-128` after the proof of work. -/
theorem queryPassDensityAtLast : QueryPassDensityLast := queryPassDensityLast

/-- **A query group's challenges are never bad on its boundary.** -/
theorem queryGroupNeverBad (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : LeanVM.Semantics.PublicInput) : QueryGroupNotBad (seededLeanVm prog input) :=
  queryGroupNotBad (seededLeanVm prog input)

/-- **The deployed thresholds separate**: `A_i ≥ 2^κ_i + 1` and `t_i < A_i` at every level of every
admissible shape. -/
theorem deployedThresholdsSeparate : ThresholdsSeparate := thresholdsSeparate

/-- **Theorem E, the statement about one proof for the erasure-decoding extractor.** -/
theorem erasureStatementAboutOneProof (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : LeanVM.Semantics.PublicInput) : ErasureCore (seededLeanVm prog input) :=
  erasureCore (seededLeanVm prog input)

/-- **Q over a complete word on a larger list** without a collision is Q or R there, with the same
values of the opening. -/
theorem queryPassCompleteOnLargerList (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : LeanVM.Semantics.PublicInput) : QueryPassOnLargerList (seededLeanVm prog input) :=
  queryPassOnLargerList (seededLeanVm prog input)

/-! ## The verifier with a second public digest -/

/-- **The certificate of the verifier with a second public digest**: every group's error at most
`2^-128` after the proof of work, and an accepted proof without an extracted stack that holds both
digests has a doomed boundary. -/
theorem secondDigestCertificate : SecondDigest.LeanVmCertificate₂ :=
  SecondDigest.leanVmCertificate₂

/-- **Theorem E for the verifier with a second public digest**: at hash and permutation answers at
which the verifier accepts, if the erasure-decoding extractor on the list's index returns no
execution that is valid for the first digest and holds the second in memory words `2` and `3`, then
the run hashed an input outside the list, two listed inputs collide, a group without an opening has
bad challenges, or an unsupported member or residual passes a query group. -/
theorem secondDigestStatementAboutOneProof (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : SecondDigest.PublicInput₂) : ErasureCore (SecondDigest.seededSecondDigest prog input) :=
  erasureCore (SecondDigest.seededSecondDigest prog input)

/-- **An escape on a smaller list is a bad challenge of the larger one**, for the verifier with a
second public digest. -/
theorem secondDigestEscapeInBadChallenges (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : SecondDigest.PublicInput₂) :
    EscapeInBadChallenges (SecondDigest.seededSecondDigest prog input) :=
  leavesDoom_badChallenges (SecondDigest.seededSecondDigest prog input)

/-- **R on a larger list**, for the verifier with a second public digest. -/
theorem secondDigestBadGroupOnLargerList (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : SecondDigest.PublicInput₂) :
    BadGroupOnLargerList (SecondDigest.seededSecondDigest prog input) :=
  badGroup_larger (SecondDigest.seededSecondDigest prog input)

/-- **Q over a complete word on a larger list**, for the verifier with a second public digest. -/
theorem secondDigestQueryPassOnLargerList (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : SecondDigest.PublicInput₂) :
    QueryPassOnLargerList (SecondDigest.seededSecondDigest prog input) :=
  queryPassOnLargerList (SecondDigest.seededSecondDigest prog input)

/-- **The bad challenges are rare** for the verifier with a second public digest: at every reachable
boundary, the share of the challenges bad on it, discounted by the proof of work before the group,
is at most `2^-128`. -/
theorem secondDigestBadChallengesDensity (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : SecondDigest.PublicInput₂) :
    BadChallengesDensity (SecondDigest.seededSecondDigest prog input) :=
  SecondDigest.secondDigestBadChallengesRare prog input

/-- **A query group's challenges are never bad on its boundary**, for the verifier with a second
public digest. -/
theorem secondDigestQueryGroupNeverBad (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : SecondDigest.PublicInput₂) :
    QueryGroupNotBad (SecondDigest.seededSecondDigest prog input) :=
  queryGroupNotBad (SecondDigest.seededSecondDigest prog input)

/-- **The erasure decoder is correct**: on a word that agrees with a codeword at every present column,
with at least `2^κ` distinct present columns below `2^(κ+R)`, it returns the codeword's message. -/
theorem erasureDecoderCorrect : Decoder.ErasureDecoderCorrect :=
  fun _ _ hκR _ hnd hlt hlen g _ hy u ↦ Decoder.erasureDecode_enc hκR hnd hlt hlen g hy u

open LeanVM.Parameters in
/-- **The erasure decoder is the reference decoder**: on `2^κ` distinct columns below `2^(κ+R)`, at
any values, the decoder with the columns' locator returns the interpolating message
(`interpolate`, Lagrange interpolation followed by leanVM's `novelInv`), which is what the
extractor's lanes are decoded with. -/
theorem erasureDecoderIsInterpolation {κ R : ℕ} (hκR : κ + R < 64) {T : List ℕ} (hT : T.Nodup)
    (hlen : T.length = 2 ^ κ) (hlt : ∀ v ∈ T, v < 2 ^ (κ + R)) (y : ℕ → E) :
    Decoder.decode κ R (Decoder.locator κ R T) y = interpolate κ T y :=
  decode_eq_interpolate hκR ⟨hT, hlen, hlt⟩ y

open LeanVM.Parameters in
/-- **The erasure decoder of a level, compiled, with its price**: in every program holding its
bodies, the compiled `levelDecodeM` on `2^κ` strictly increasing columns `T` below `2^(κ+R)`,
`κ + R ≤ 40`, and a reader `Y` of the word's lanes of price at most `B` returns the lanes
`levelDecodeM κ R ℓ T Y`, within `levelDecodePrice κ R ℓ B`; lane `u < 2^ℓ` at coefficient `j < 2^κ`
is what the decoder `decode` returns with the columns' locator. -/
theorem erasureLevelDecodeCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P ErasureCost.levelDecodeMC.costDeps) {κ R ℓ : ℕ} (hκR : κ + R ≤ 40)
    (hℓ : ℓ < 64) (T : List ℕ) (hT : T.length = 2 ^ κ) (hs : T.Pairwise (· < ·))
    (hlt : ∀ v ∈ T, v < 2 ^ (κ + R)) (Y : ℕ → ℕ → E) (YVal : Cost.MachineValue)
    (hY : ∀ a b : ℕ, Cost.RunsApp P YVal [Cost.encodeValue a, Cost.encodeValue b]
      (Cost.encodeValue (Y a b)))
    (B : ℕ) (hB : ∀ a b : ℕ, Cost.appCost P YVal [Cost.encodeValue a, Cost.encodeValue b] ≤ B) :
    Cost.RunsBody P ErasureCost.levelDecodeMC.costIdx
        [Cost.encodeValue κ, Cost.encodeValue R, Cost.encodeValue ℓ, Cost.encodeValue T, YVal]
        (Cost.encodeValue (ErasureCost.levelDecodeM κ R ℓ T Y))
        (Cost.machineCost P ErasureCost.levelDecodeMC.costIdx
          [Cost.encodeValue κ, Cost.encodeValue R, Cost.encodeValue ℓ, Cost.encodeValue T, YVal]) ∧
      Cost.machineCost P ErasureCost.levelDecodeMC.costIdx
          [Cost.encodeValue κ, Cost.encodeValue R, Cost.encodeValue ℓ, Cost.encodeValue T, YVal] ≤
        ErasureCost.levelDecodePrice κ R ℓ B ∧
      ∀ u < 2 ^ ℓ, ∀ j < 2 ^ κ, ((ErasureCost.levelDecodeM κ R ℓ T Y).getD u #[]).getD j 0 =
        Decoder.decode κ R (Decoder.locator κ R T) (Y u) j :=
  ⟨ErasureCost.levelDecodeMC.costSpec P hP κ R ℓ T Y YVal hY,
    ErasureCost.levelDecodeMC_cost P hP hκR hℓ T hT hlt Y YVal hY B hB,
    fun _ hu _ hj ↦ ErasureCost.levelDecodeM_getD hs hlt Y hu hj⟩

/-- **The erasure decoder's figures at the largest shape**: the locator's, one limb's and a level's
lanes' prices (a reader of `15` a value) at the codes `(24, 4)`, `(20, 7)`, `(16, 10)`, `(12, 13)`,
`(8, 16)`, `(4, 19)` of the ladder of a stack of `2^30` rows at the rate exponent `4`, with `64` and
then `16` lanes. -/
theorem erasureDecoderFigures :
    LeanVM.Parameters.Whir.ladderShape 30 4 =
        [(6, 4), (4, 7), (4, 10), (4, 13), (4, 16), (4, 19)] ∧
      ErasureCost.locatorPrice 24 4 = 2960368280177 ∧
      ErasureCost.locatorPrice 20 7 = 588821153079 ∧
      ErasureCost.locatorPrice 16 10 = 246455013661 ∧
      ErasureCost.locatorPrice 12 13 = 117243388155 ∧
      ErasureCost.locatorPrice 8 16 = 56397711881 ∧
      ErasureCost.locatorPrice 4 19 = 27141615119 ∧
      ErasureCost.decodeLimbPrice 24 4 = 776231458894 ∧
      ErasureCost.decodeLimbPrice 20 7 = 336109507938 ∧
      ErasureCost.decodeLimbPrice 16 10 = 160092066422 ∧
      ErasureCost.decodeLimbPrice 12 13 = 77018808202 ∧
      ErasureCost.decodeLimbPrice 8 16 = 37044586398 ∧
      ErasureCost.decodeLimbPrice 4 19 = 17792256866 ∧
      ErasureCost.levelDecodePrice 24 4 6 15 = 152120288702412 ∧
      ErasureCost.levelDecodePrice 20 7 4 15 = 16724006915170 ∧
      ErasureCost.levelDecodePrice 16 10 4 15 = 7930994789384 ∧
      ErasureCost.levelDecodePrice 12 13 4 15 = 3814153719718 ∧
      ErasureCost.levelDecodePrice 8 16 4 15 = 1834538331252 ∧
      ErasureCost.levelDecodePrice 4 19 4 15 = 881169975354 :=
  ⟨ErasureCost.ladderShape_30_4, ErasureCost.locatorPrice_24_4, ErasureCost.locatorPrice_20_7,
    ErasureCost.locatorPrice_16_10, ErasureCost.locatorPrice_12_13, ErasureCost.locatorPrice_8_16,
    ErasureCost.locatorPrice_4_19, ErasureCost.decodeLimbPrice_24_4,
    ErasureCost.decodeLimbPrice_20_7, ErasureCost.decodeLimbPrice_16_10,
    ErasureCost.decodeLimbPrice_12_13, ErasureCost.decodeLimbPrice_8_16,
    ErasureCost.decodeLimbPrice_4_19, ErasureCost.levelDecodePrice_24_4,
    ErasureCost.levelDecodePrice_20_7, ErasureCost.levelDecodePrice_16_10,
    ErasureCost.levelDecodePrice_12_13, ErasureCost.levelDecodePrice_8_16,
    ErasureCost.levelDecodePrice_4_19⟩

open LeanVM.Parameters LeanVM.Protocol LeanVM.Extraction.Fast in
/-- **The marked inversion through the preimage index, compiled, with its price**: in every
program holding its bodies, the compiled `markedLeavesIn` on the preimage index of the answered
pairs of a list `L` of at most `2^D − 2` inputs below `2^64` bytes returns the extractor's marked
leaves under a root `d` (`markedLeaves` at `listIndex hash L`, leaf `v mod 2^h` being position `v`
of `markedWord`), within `markedLeavesPrice (lookupPrice D W) w h`. -/
theorem erasureMarkedInversionCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P ErasureCost.markedLeavesInC.costDeps) (hash : Bytes → Option Digest)
    (L : List Bytes) (hL : ∀ x ∈ L, x.length < 2 ^ 64) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → Cost.limbCount x ≤ W) (hN : L.length + 2 ≤ 2 ^ D) (w h : ℕ)
    (hw : w < 2 ^ 61) (hh : h < 64) (d : Digest) :
    Cost.RunsBody P ErasureCost.markedLeavesInC.costIdx
        [Cost.encodeValue (preimageIndex (Extraction.answerPairs hash L)), Cost.encodeValue w,
          Cost.encodeValue h, Cost.encodeValue d]
        (Cost.encodeValue (markedLeaves (listIndex hash L) w h d))
        (Cost.machineCost P ErasureCost.markedLeavesInC.costIdx
          [Cost.encodeValue (preimageIndex (Extraction.answerPairs hash L)), Cost.encodeValue w,
            Cost.encodeValue h, Cost.encodeValue d]) ∧
      Cost.machineCost P ErasureCost.markedLeavesInC.costIdx
          [Cost.encodeValue (preimageIndex (Extraction.answerPairs hash L)), Cost.encodeValue w,
            Cost.encodeValue h, Cost.encodeValue d] ≤
        ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice D W) w h ∧
      ∀ v, markedWord (listIndex hash L) d h w v = (markedLeaves (listIndex hash L) w h d).getD
        (v % 2 ^ h) [] := by
  have hp : ∀ p ∈ Extraction.answerPairs hash L, p.1.length < 2 ^ 64 := fun p hp ↦ by
    obtain ⟨x, hx, hpx⟩ := List.mem_filterMap.1 hp
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hpx
    exact hL x hx
  have hlen : (Extraction.answerPairs hash L).length ≤ L.length := List.length_filterMap_le _ _
  refine ⟨?_, ErasureCost.markedLeavesInC_cost P hP _ hp D W hW (by omega) w h hw hh d,
    fun v ↦ ErasureCost.markedWord_eq _ d h w v⟩
  rw [← ErasureCost.markedLeavesIn_preimageIndex]
  exact ErasureCost.markedLeavesInC.costSpec P hP _ w h d

/-- **The marked inversions' figures at the largest shape**: the six committed words, of heights
`28` to `23` and leaves of `64` and then `48` words, through a preimage index of `28`, `39` and
`41` levels, one limb a position. -/
theorem erasureMarkedFigures :
    ErasureCost.lookupPrice 39 1 = 274251 ∧
      ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 28 1) 64 28 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 28 1) 48 27 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 28 1) 48 26 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 28 1) 48 25 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 28 1) 48 24 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 28 1) 48 23 = 182171348238336 ∧
      ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 39 1) 64 28 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 39 1) 48 27 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 39 1) 48 26 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 39 1) 48 25 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 39 1) 48 24 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 39 1) 48 23 = 319586259959808 ∧
      ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 41 1) 64 28 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 41 1) 48 27 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 41 1) 48 26 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 41 1) 48 25 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 41 1) 48 24 +
          ErasureCost.markedLeavesPrice (ErasureCost.lookupPrice 41 1) 48 23 = 349270054010880 :=
  ⟨by decide, ErasureCost.markedInversions_28, ErasureCost.markedInversions_39,
    ErasureCost.markedInversions_41⟩

open LeanVM.Parameters LeanVM.Protocol LeanVM.Extraction.Fast in
/-- **The index of the list, built once, compiled, with its price**: in every program holding its
bodies, the compiled `listedIndexOf` on a list `L` of `N ≤ 2^D` inputs returns leanVM's preimage
index of its inputs of at most `512` bytes with their Keccak-256 digests, within
`listedIndexPrice N D W`; a lookup in it at a length of at most `512` bytes is the list's index
`listIndex keccakAnswers L`, and the marked inversion through it, leaves of at most `64` words, is
the extractor's. -/
theorem erasureListIndexCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P ErasureCost.listedIndexOfC.costDeps) (L : List Bytes) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → Cost.limbCount x ≤ W) (hN : L.length ≤ 2 ^ D) :
    Cost.RunsBody P ErasureCost.listedIndexOfC.costIdx [Cost.encodeValue L]
        (Cost.encodeValue (ErasureCost.listedIndexOf L))
        (Cost.machineCost P ErasureCost.listedIndexOfC.costIdx [Cost.encodeValue L]) ∧
      Cost.machineCost P ErasureCost.listedIndexOfC.costIdx [Cost.encodeValue L] ≤
        ErasureCost.listedIndexPrice L.length D W ∧
      (∀ d len, len ≤ 512 →
        preimageIn (ErasureCost.listedIndexOf L) d len = listIndex keccakAnswers L d len) ∧
      ∀ w, w ≤ 64 → ∀ h d, ErasureCost.markedLeavesIn (ErasureCost.listedIndexOf L) w h d =
        markedLeaves (listIndex keccakAnswers L) w h d :=
  ⟨ErasureCost.listedIndexOfC.costSpec P hP L, ErasureCost.listedIndexOfC_cost P hP L D W hW hN,
    fun d _ hlen ↦ ErasureCost.listedIndexOf_lookup L d hlen,
    fun _ hw h d ↦ ErasureCost.markedLeavesIn_listedIndexOf L hw h d⟩

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile in
/-- **The backward pass from the roots, compiled, with its price**: in every program holding its
bodies, the compiled `backwardTop` on a stack of `2^μ` rows, `μ ≤ 64`, the list's index of `N`
listed inputs, `N + 2 ≤ 2^D`, roots of height below `64` and width at most `64`, at most `64` levels
that fit (`Fits`: every level's code with `κ + R ≤ 40` and as many fold challenges as lane bits),
their fold challenges and the residual, returns `backwardTop`, within
`backwardTopPrice μ (lookupPrice D W)` of the levels' folds and rate exponents, the roots' heights
and widths and the residual's length; it returns lanes exactly when the extractor's `backward`
does on the words the roots commit to through `listIndex keccakAnswers L`, and then they agree at
every lane below `2^ℓ` and coefficient below `2^κ` of the first level. -/
theorem erasureBackwardCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P ErasureCost.backwardTopC.costDeps) (μ : ℕ) (hμ : μ ≤ 64)
    (L : List Bytes) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → Cost.limbCount x ≤ W)
    (hN : L.length + 2 ≤ 2 ^ D) (roots : List (Digest × ℕ × ℕ))
    (hr : ∀ r ∈ roots, r.2.1 < 64 ∧ r.2.2 ≤ 64) (levels : List Whir.Level)
    (hlev : levels.length ≤ 64) (lfs : List (List E)) (hF : ErasureCost.Fits μ 0 levels lfs)
    (res : List E) :
    Cost.RunsBody P ErasureCost.backwardTopC.costIdx
        [Cost.encodeValue μ, Cost.encodeValue (ErasureCost.listedIndexOf L), Cost.encodeValue roots,
          Cost.encodeValue levels, Cost.encodeValue lfs, Cost.encodeValue res]
        (Cost.encodeValue
          (ErasureCost.backwardTop μ (ErasureCost.listedIndexOf L) roots levels lfs res))
        (Cost.machineCost P ErasureCost.backwardTopC.costIdx
          [Cost.encodeValue μ, Cost.encodeValue (ErasureCost.listedIndexOf L), Cost.encodeValue roots,
            Cost.encodeValue levels, Cost.encodeValue lfs, Cost.encodeValue res]) ∧
      Cost.machineCost P ErasureCost.backwardTopC.costIdx
          [Cost.encodeValue μ, Cost.encodeValue (ErasureCost.listedIndexOf L), Cost.encodeValue roots,
            Cost.encodeValue levels, Cost.encodeValue lfs, Cost.encodeValue res] ≤
        ErasureCost.backwardTopPrice μ (ErasureCost.lookupPrice D W)
          (levels.map fun l ↦ (l.fold, l.logInvRate)) (roots.map fun r ↦ (r.2.1, r.2.2))
          res.length ∧
      ErasureCost.LanesRel (levels.headD ⟨0, 0, 0⟩).fold (μ - (levels.headD ⟨0, 0, 0⟩).fold)
        (backward μ (roots.map fun r ↦
          (r.2.1, r.2.2, markedWord (listIndex keccakAnswers L) r.1 r.2.1 r.2.2)) 0 0 levels lfs res)
        (ErasureCost.backwardTop μ (ErasureCost.listedIndexOf L) roots levels lfs res) :=
  ⟨ErasureCost.backwardTopC.costSpec P hP μ _ roots levels lfs res,
    ErasureCost.backwardTopC_cost P hP μ hμ L D W hW hN roots
      (fun r h ↦ ⟨(hr r h).1, by have := (hr r h).2; omega⟩) levels hlev lfs hF res,
    ErasureCost.backwardTop_rel μ hμ L roots (fun r h ↦ (hr r h).2) levels lfs res⟩

/-- **The backward pass's figures at the largest shape**: the six levels, with a message of `2^κ`
coefficients and the residual's `16` at the last, the levels together, and with the six
inversions through an index of `39` levels. -/
theorem erasureBackwardFigures :
    ErasureCost.levelPrice 24 4 6 64 16777216 = 163912859821867 ∧
      ErasureCost.levelPrice 20 7 4 48 1048576 = 21263867214513 ∧
      ErasureCost.levelPrice 16 10 4 48 65536 = 10063182737735 ∧
      ErasureCost.levelPrice 12 13 4 48 4096 = 4811391855573 ∧
      ErasureCost.levelPrice 8 16 4 48 256 = 2298730433427 ∧
      ErasureCost.levelPrice 4 19 4 48 16 = 1096052594441 ∧
      ErasureCost.backwardPrice 30 0 (LeanVM.Parameters.Whir.ladderShape 30 4)
        [64, 48, 48, 48, 48, 48] 16 = 203446836276746 ∧
      ErasureCost.backwardTopPrice 30 (ErasureCost.lookupPrice 39 1)
        (LeanVM.Parameters.Whir.ladderShape 30 4)
        [(28, 64), (27, 48), (26, 48), (25, 48), (24, 48), (23, 48)] 16 = 523033096236788 :=
  ⟨ErasureCost.levelPrice_24_4, ErasureCost.levelPrice_20_7, ErasureCost.levelPrice_16_10,
    ErasureCost.levelPrice_12_13, ErasureCost.levelPrice_8_16, ErasureCost.levelPrice_4_19,
    ErasureCost.backwardPrice_30_4, ErasureCost.backwardTopPrice_30_4⟩


open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile in
/-- **Soundness of salted aggregation with the salted tree extractor program**: for a
knowledge-sound salted guest whose decoder decodes within its bounds and a node extractor that
extracts for it, the bound of `saltedAggregationSoundness`, at the reduction's budget with the
salted tree extractor's budget formula. -/
theorem saltedTreeExtractorSoundness : Salted.SaltedAggregationSoundnessOfNodeExtractor :=
  ErasureTree.saltedAggregationSoundnessOfNodeExtractor

/-- **The salted tree extractor**: for a knowledge-sound salted guest whose decoder decodes within
`B` and `C` and a node extractor that extracts for it, the program `treeProgramOf G X` with the
budget `saltedTreeBudget G X B C` extracts the salted tree's distinct nodes. -/
theorem saltedTreeExtractorExtracts (G : Salted.SaltedGuest) (X : Salted.NodeExtractor)
    (hKS : G.KnowledgeSound) {B C : ℕ} (hdec : G.DecodesWithin B C) (hX : X.Extracts G) :
    (ErasureTree.saltedTreeExtractor G X B C).Extracts G ∧
      (ErasureTree.saltedTreeExtractor G X B C).program = ErasureTree.treeProgramOf G X ∧
      ∀ depth nodes size, (ErasureTree.saltedTreeExtractor G X B C).budget depth nodes size =
        Salted.saltedTreeBudget G X B C depth nodes size :=
  ⟨ErasureTree.saltedTreeExtractor_extracts G X hKS hdec hX, rfl, fun _ _ _ ↦ rfl⟩

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Extraction.Fast in
/-- **The index of the list under the keyed hash, built once, compiled, with its price**: in every
program holding its bodies, the compiled `keyedIndexOf` on the IV input, a seed and a list of
at most `2^D` inputs returns leanVM's preimage index of its inputs of the lengths the inversions read
(`64`, `384` and `512` bytes) with their answers under the seed, within `keyedIndexPrice S D W` at
the list's size `S`; at the guest's IV input a lookup in it at those lengths is the list's index
under the seed's answers. -/
theorem keyedIndexCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P ErasureTree.keyedIndexOfC.costDeps) (prog : LeanVM.Semantics.LeanIsaProgram)
    (seed : Digest) (L : List Bytes) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → Cost.limbCount x ≤ W)
    (hN : L.length ≤ 2 ^ D) :
    Cost.RunsBody P ErasureTree.keyedIndexOfC.costIdx
        [Cost.encodeValue (ivInput prog), Cost.encodeValue seed, Cost.encodeValue L]
        (Cost.encodeValue (ErasureTree.keyedIndexOf (ivInput prog) seed L))
        (Cost.machineCost P ErasureTree.keyedIndexOfC.costIdx
          [Cost.encodeValue (ivInput prog), Cost.encodeValue seed, Cost.encodeValue L]) ∧
      Cost.machineCost P ErasureTree.keyedIndexOfC.costIdx
          [Cost.encodeValue (ivInput prog), Cost.encodeValue seed, Cost.encodeValue L] ≤
        ErasureCost.keyedIndexPrice (Cost.encodeValue L).size D W ∧
      ∀ d len, (len = 64 ∨ len = 384 ∨ len = 512) →
        preimageIn (ErasureTree.keyedIndexOf (ivInput prog) seed L) d len =
          listIndex (Salted.keyedAnswers prog seed) L d len :=
  ⟨ErasureTree.keyedIndexOfC.costSpec P hP _ _ _,
    ErasureTree.keyedIndexOfC_cost P hP _ seed L D W hW hN,
    fun d _ hlen ↦ ErasureTree.keyedIndexOf_lookup prog seed L d ((ErasureTree.readLength_iff _).2 hlen)⟩

/-- **The node table's walk lists the tree's distinct nodes**: from the root, every node of the
tree `extractNodes` lists, once. -/
theorem nodeTableDistinct (decode : NodeStatement → Proof → Option SeedStatementAndWitness)
    (depth : ℕ) (s : NodeStatement) (π : Proof) :
    Salted.DistinctNodes (Salted.extractNodes decode 0 depth s π)
      (ErasureTree.walk decode depth s π) :=
  ErasureTree.distinctNodes_walk decode depth s π

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile in
/-- **What the extractor of the verifier with a second public digest returns is valid for both
digests.** -/
theorem secondDigestExtractorValid (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : SecondDigest.PublicInput₂) (hash : Bytes → Option Digest)
    (pre : Digest → ℕ → Option Bytes) (perm : LeanVM.Semantics.KeccakState → Option LeanVM.Semantics.KeccakState)
    (π : Proof) (t : LeanVM.Semantics.Execution prog)
    (h : extractE (SecondDigest.seededSecondDigest prog input) hash pre perm π = some t) :
    SecondDigest.ValidExecution₂ prog input t :=
  ErasureTree.extractE_valid₂ h


/-- **The salted tree extractor's budget at leanVM's largest shape**: at most `9·2^60`, `2^66` and
`9·2^65` at trees of `40`, `273` and `1,300` distinct nodes on outputs of size at most `2^45`,
`2^48` and `2^50`, within the figures' bounds. -/
theorem saltedTreeExtractorBudgetFigures : Salted.SaltedTreeBudgetFigures :=
  ErasureTree.saltedTreeBudgetFigures

/-- **Soundness of salted aggregation at the figures**: with the salted tree extractor program, at
`keccakCost = 1`, adversaries of budget at most `2^60`, at most `2^-63`, `2^-60` and `2^-58` at
the three trees. -/
theorem saltedTreeExtractorFigures : Salted.SaltedFigures := ErasureTree.saltedFigures

/-! ## The verifier's run at a node, phase by phase -/

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The WHIR opening of the verifier, state-passing, compiled, with its price.** For stacked
claims `cs` as data (`StackD`) batched at `ρ`, a stack of `2^μ` rows with `μ ≤ 30` at the rate
exponent `R`, and the hash `H` a closure that costs at most `Hc` on inputs of at most `512` bytes: in
every program holding its bodies, the compiled opening on a state of the invariant (`Inv L`, leaf
indices of at most `L` limbs) holding at most the stack's root returns `whirS`, within
`whirPrice |cs| Hc L`; and `whirS` is the run without history of leanVM's opening with a threaded
running claim (`verifyWhirT`) at the claims' batched value and weight, its sponge over
Keccak-f[1600]. -/
theorem whirOpeningCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P NodeExtractor.whirSC.costDeps) (H : Bytes → Option Digest)
    (hVal : Cost.MachineValue)
    (hH : ∀ x, Cost.RunsApp P hVal [Cost.encodeValue x] (Cost.encodeValue (H x))) (Hc : ℕ)
    (hHc : ∀ x : Bytes, x.length ≤ 512 → Cost.appCost P hVal [Cost.encodeValue x] ≤ Hc)
    (μ R : ℕ) (cs : List NodeExtractor.StackD) (ρ : E) (L : ℕ) (s : VerifierProgramState)
    (h : NodeExtractor.Inv L s) (hr : s.roots.length ≤ 1) (hμ : μ ≤ 30) (hR : R < 2 ^ 64)
    (hcs : cs.length < 2 ^ 63) (hc : ∀ c ∈ cs, c.Ok 64) :
    Cost.RunsBody P NodeExtractor.whirSC.costIdx
        [hVal, Cost.encodeValue μ, Cost.encodeValue R, Cost.encodeValue cs, Cost.encodeValue ρ,
          Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.whirS H μ R cs ρ s))
        (Cost.machineCost P NodeExtractor.whirSC.costIdx
          [hVal, Cost.encodeValue μ, Cost.encodeValue R, Cost.encodeValue cs, Cost.encodeValue ρ,
            Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.whirSC.costIdx
          [hVal, Cost.encodeValue μ, Cost.encodeValue R, Cost.encodeValue cs, Cost.encodeValue ρ,
            Cost.encodeValue s] ≤ NodeExtractor.whirPrice cs.length Hc L ∧
      NodeExtractor.vrun H keccakPermAnswers
          (verifyWhirT μ R (Doom.batchedT (cs.map NodeExtractor.StackD.toT) ρ)
            (Doom.batchedW (cs.map NodeExtractor.StackD.toT) ρ)) s =
        (NodeExtractor.whirS H μ R cs ρ s).map fun r ↦ ((), r.2) :=
  ⟨NodeExtractor.whirSC.costSpec P hP H hVal hH μ R cs ρ s,
    NodeExtractor.whirSC_cost P hP H hVal hH Hc hHc μ R cs ρ s h hr hμ hR hcs hc,
    NodeExtractor.vrun_verifyWhirT H μ R cs ρ s⟩

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The extractor reads of the WHIR levels what the state-passing levels return**: along the
events a run of the opening's levels from level `i` records, with the hash `H`, Keccak-f[1600] and
any words, followed by any events, the extractor's walk of the opening (`walkOpening`) finds every
level, and the levels' fold challenges and the residual are those the state-passing levels
(`levelsS`) return with the run's final state. -/
theorem whirOpeningValues (H : Bytes → Option Digest) (word : Digest → ℕ → ℕ → Word)
    (μ ℓ₀ : ℕ) (cs : List NodeExtractor.StackD) (ρ : E) (i : ℕ) (levels : List Whir.Level)
    (d : NodeExtractor.WhirD) (s : VerifierProgramState) (h : List Ev) {s' : VerifierProgramState}
    {l : List Ev}
    (hrun : Recursion.xrunWith H keccakPermAnswers word
        (whirLevelsT μ ℓ₀ (Doom.batchedW (cs.map NodeExtractor.StackD.toT) ρ) i levels d.toT) s h =
      some ((), s', h ++ l)) :
    ∃ out, NodeExtractor.levelsS H μ ℓ₀ cs ρ i levels d s = some (out, s') ∧ ∀ rest : List Ev,
      ∃ mids last, walkOpening μ i levels d.toT (l ++ rest) = some (mids, last) ∧
        mids.map (·.1.2) ++ [last.1.2] = out.folds ∧ last.2.residual = out.residual :=
  NodeExtractor.walkOpening_of_xrunWith H word μ ℓ₀ cs ρ i levels d s h hrun

/-- **The WHIR opening's price at the largest shape**: at most `2^40` steps for `256` stacked
claims, a hash of at most `2^23` steps and leaf indices of one limb. -/
theorem whirOpeningFigure : NodeExtractor.whirPrice 256 (2 ^ 23) 1 ≤ 2 ^ 40 := by
  decide

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The verifier's sumcheck, state-passing, compiled, with its price.** For round polynomials of
`2 ≤ c` coefficients, in every program holding its bodies, the compiled sumcheck from a claim, one
round per entry of `equalities`, on a state of the invariant returns `sumcheckS`, within
`sumcheckPrice c |equalities|`; and `sumcheckS` is the run without history of the verifier's
`sumcheck`, its sponge over Keccak-f[1600]. -/
theorem sumcheckCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P NodeExtractor.sumcheckSC.costDeps) (H : Bytes → Option Digest) (c : ℕ)
    (hc : 2 ≤ c) (hc' : c < 2 ^ 64) (equalities : List (Option E)) (claim : E) (L : ℕ)
    (s : VerifierProgramState) (h : NodeExtractor.Inv L s) :
    Cost.RunsBody P NodeExtractor.sumcheckSC.costIdx
        [Cost.encodeValue claim, Cost.encodeValue c, Cost.encodeValue equalities, Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.sumcheckS claim c equalities s))
        (Cost.machineCost P NodeExtractor.sumcheckSC.costIdx
          [Cost.encodeValue claim, Cost.encodeValue c, Cost.encodeValue equalities, Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.sumcheckSC.costIdx
          [Cost.encodeValue claim, Cost.encodeValue c, Cost.encodeValue equalities, Cost.encodeValue s] ≤
        NodeExtractor.sumcheckPrice c equalities.length ∧
      NodeExtractor.vrun H keccakPermAnswers (sumcheck claim c equalities) s =
        NodeExtractor.sumcheckS claim c equalities s :=
  ⟨NodeExtractor.sumcheckSC.costSpec P hP claim c equalities s,
    NodeExtractor.sumcheckSC_cost P hP c hc hc' equalities claim s h,
    NodeExtractor.vrun_sumcheck H c equalities claim s⟩

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The bus's GKR walk, state-passing, compiled, with its price.** For a walk of `d ≤ 40`
levels, in every program holding its bodies, the compiled walk on a state of the invariant returns
`gkrS d`, the count root, the GKR point and the three trees' values there, within `gkrPrice d`;
and `gkrS d` is the run without history of the verifier's `verifyGkrGrandProducts d`, its sponge
over Keccak-f[1600]. -/
theorem gkrWalkCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P NodeExtractor.gkrSC.costDeps) (H : Bytes → Option Digest) (d : ℕ)
    (hd : d ≤ 40) (L : ℕ) (s : VerifierProgramState) (h : NodeExtractor.Inv L s) :
    Cost.RunsBody P NodeExtractor.gkrSC.costIdx [Cost.encodeValue d, Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.gkrS d s))
        (Cost.machineCost P NodeExtractor.gkrSC.costIdx [Cost.encodeValue d, Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.gkrSC.costIdx [Cost.encodeValue d, Cost.encodeValue s] ≤
        NodeExtractor.gkrPrice d ∧
      NodeExtractor.vrun H keccakPermAnswers (verifyGkrGrandProducts d) s = NodeExtractor.gkrS d s :=
  ⟨NodeExtractor.gkrSC.costSpec P hP d s, NodeExtractor.gkrSC_cost P hP d hd s h,
    NodeExtractor.vrun_verifyGkrGrandProducts H d s⟩

/-- **The GKR walk's price at the largest depth**: at most `2^33` steps for `40` levels. -/
theorem gkrWalkFigure : NodeExtractor.gkrPrice 40 ≤ 2 ^ 33 := by
  decide

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The table phase of the verifier on the claim list, state-passing, compiled, with its
price.** For tables' log-heights of at most six tables of height at most `40` and the bus's result
with forms of data within `T` (`FormsOk`), a point of at most `40` coordinates and at most five
claims: in every program holding its bodies, the compiled table phase on a state of the invariant
returns `tablePhaseS`, the bus's and the tables' column claims, within `tablePhasePrice T`; and
`tablePhaseS` at a layout's log-heights is the run without history of the verifier's
`tablePhaseClaims`, its sponge over Keccak-f[1600]. -/
theorem tablePhaseCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P NodeExtractor.tablePhaseSC.costDeps) (H : Bytes → Option Digest) (T : ℕ)
    (layout : Layout) (bus : BusResult) (L : ℕ) (s : VerifierProgramState) (h : NodeExtractor.Inv L s)
    (hh : layout.tableLogHeights.length ≤ 6) (hh' : ∀ x ∈ layout.tableLogHeights, x ≤ 40)
    (hf : NodeExtractor.FormsOk T bus.forms) (he : bus.point.length ≤ 40) (hc : bus.claims.length ≤ 5) :
    Cost.RunsBody P NodeExtractor.tablePhaseSC.costIdx
        [Cost.encodeValue layout.tableLogHeights, Cost.encodeValue bus, Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.tablePhaseS layout.tableLogHeights bus s))
        (Cost.machineCost P NodeExtractor.tablePhaseSC.costIdx
          [Cost.encodeValue layout.tableLogHeights, Cost.encodeValue bus, Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.tablePhaseSC.costIdx
          [Cost.encodeValue layout.tableLogHeights, Cost.encodeValue bus, Cost.encodeValue s] ≤
        NodeExtractor.tablePhasePrice T ∧
      NodeExtractor.vrun H keccakPermAnswers (tablePhaseClaims layout bus) s =
        NodeExtractor.tablePhaseS layout.tableLogHeights bus s :=
  ⟨NodeExtractor.tablePhaseSC.costSpec P hP layout.tableLogHeights bus s,
    NodeExtractor.tablePhaseSC_cost P hP T layout.tableLogHeights bus s h hh hh' hf he hc,
    NodeExtractor.vrun_tablePhaseClaims H layout bus s⟩

/-- **The table phase's price at the largest shape**: at most `2^29` steps for forms of at most
`64` monomials. -/
theorem tablePhaseFigure : NodeExtractor.tablePhasePrice 64 ≤ 2 ^ 29 := by
  decide

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The Keccak phase, compiled**: on a state of the invariant, a list of at most `N` claims with
word-sized columns whose output lanes' points have at most the `KECCAK` table's log-height
`logSteps ≤ T ≤ 64` coordinates, the compiled function computes `keccakPhaseS` at a price of at most
`keccakPhasePrice N T`; and `keccakPhaseS` at the table's log-height is the run of the verifier's
Keccak phase on the claim list. -/
theorem keccakPhaseCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P NodeExtractor.keccakPhaseSC.costDeps) (H : Bytes → Option Digest)
    (layout : Layout) (claims : List ColumnClaim) (L N T : ℕ) (s : VerifierProgramState)
    (h : NodeExtractor.Inv L s) (hT : layout.tableLogHeights.getD 5 0 ≤ T) (hT64 : T ≤ 64)
    (hN : claims.length ≤ N) (hcol : ∀ c ∈ claims, c.column < 2 ^ 64)
    (hpt : ∀ c ∈ claims, c.column ∈ NodeExtractor.keccakOutputColumnsD →
      c.point.length ≤ layout.tableLogHeights.getD 5 0) :
    Cost.RunsBody P NodeExtractor.keccakPhaseSC.costIdx
        [Cost.encodeValue (layout.tableLogHeights.getD 5 0), Cost.encodeValue claims,
          Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.keccakPhaseS (layout.tableLogHeights.getD 5 0) claims s))
        (Cost.machineCost P NodeExtractor.keccakPhaseSC.costIdx
          [Cost.encodeValue (layout.tableLogHeights.getD 5 0), Cost.encodeValue claims,
            Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.keccakPhaseSC.costIdx
          [Cost.encodeValue (layout.tableLogHeights.getD 5 0), Cost.encodeValue claims,
            Cost.encodeValue s] ≤ NodeExtractor.keccakPhasePrice N T ∧
      NodeExtractor.vrun H keccakPermAnswers (keccakPhaseClaims layout claims) s =
        NodeExtractor.keccakPhaseS (layout.tableLogHeights.getD 5 0) claims s :=
  ⟨NodeExtractor.keccakPhaseSC.costSpec P hP _ claims s,
    NodeExtractor.keccakPhaseSC_cost P hP _ claims s h hT hT64 hN hcol hpt,
    NodeExtractor.vrun_keccakPhaseClaims H layout claims s⟩

/-- **The Keccak phase's price at the largest shape**: at most `2^32` steps for `200` claims and a
log-height of at most `64`. -/
theorem keccakPhaseFigure : NodeExtractor.keccakPhasePrice 200 64 ≤ 2 ^ 32 := by
  decide

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Recursion.SecondDigest in
/-- **The public-input phase for two digests, compiled**: on a state of the invariant and a memory
of at most `64` variables, the compiled function computes `publicPhaseS` at a price of at most
`publicPhasePrice`; and `publicPhaseS` at the memory's variable count is the run of the verifier's
public-input phase for two digests. -/
theorem publicPhaseCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P NodeExtractor.publicPhaseSC.costDeps) (H : Bytes → Option Digest)
    (layout : Layout) (publicInput second : Digest) (L : ℕ) (s : VerifierProgramState)
    (h : NodeExtractor.Inv L s) (hmv : (layout.placement memory0).variableCount ≤ 64) :
    Cost.RunsBody P NodeExtractor.publicPhaseSC.costIdx
        [Cost.encodeValue (layout.placement memory0).variableCount, Cost.encodeValue publicInput,
          Cost.encodeValue second, Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.publicPhaseS (layout.placement memory0).variableCount
          publicInput second s))
        (Cost.machineCost P NodeExtractor.publicPhaseSC.costIdx
          [Cost.encodeValue (layout.placement memory0).variableCount, Cost.encodeValue publicInput,
            Cost.encodeValue second, Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.publicPhaseSC.costIdx
          [Cost.encodeValue (layout.placement memory0).variableCount, Cost.encodeValue publicInput,
            Cost.encodeValue second, Cost.encodeValue s] ≤ NodeExtractor.publicPhasePrice ∧
      NodeExtractor.vrun H keccakPermAnswers (publicInputPhase₂ layout publicInput second) s =
        NodeExtractor.publicPhaseS (layout.placement memory0).variableCount publicInput second s :=
  ⟨NodeExtractor.publicPhaseSC.costSpec P hP _ publicInput second s,
    NodeExtractor.publicPhaseSC_cost P hP _ hmv publicInput second s h,
    NodeExtractor.vrun_publicInputPhase₂ H layout publicInput second s⟩

/-- **The public-input phase's price**: at most `2^19` steps. -/
theorem publicPhaseFigure : NodeExtractor.publicPhasePrice ≤ 2 ^ 19 := by
  decide

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **Ring switching, compiled**: on a state of the invariant and at most `64` slices, the compiled
function computes `ringSwitchS` at a price of at most `ringSwitchPrice`; and the run of the
verifier's ring switching returns `ringSwitchS`'s target, the weight `ringWeight point · c` at its
coefficients `c`, and its state. -/
theorem ringSwitchCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P NodeExtractor.ringSwitchSC.costDeps) (H : Bytes → Option Digest)
    (point slices : List E) (L : ℕ) (s : VerifierProgramState) (h : NodeExtractor.Inv L s)
    (hs : slices.length ≤ 64) :
    Cost.RunsBody P NodeExtractor.ringSwitchSC.costIdx [Cost.encodeValue slices, Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.ringSwitchS slices s))
        (Cost.machineCost P NodeExtractor.ringSwitchSC.costIdx
          [Cost.encodeValue slices, Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.ringSwitchSC.costIdx
          [Cost.encodeValue slices, Cost.encodeValue s] ≤ NodeExtractor.ringSwitchPrice ∧
      NodeExtractor.vrun H keccakPermAnswers (ringSwitch point slices) s =
        some (((NodeExtractor.ringSwitchS slices s).1.1,
          fun rPrime ↦ ringWeight point rPrime (NodeExtractor.ringSwitchS slices s).1.2),
          (NodeExtractor.ringSwitchS slices s).2) :=
  ⟨NodeExtractor.ringSwitchSC.costSpec P hP slices s,
    NodeExtractor.ringSwitchSC_cost P hP slices s h hs,
    NodeExtractor.vrun_ringSwitch H point slices s⟩

/-- **Ring switching's price**: at most `2^25` steps. -/
theorem ringSwitchFigure : NodeExtractor.ringSwitchPrice ≤ 2 ^ 25 := by
  decide

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The bus balance, compiled**: on a state of the invariant and a layout whose bus has bounded
data (`BusOk`) and whose bytecode has at most `BL` words, the compiled function computes `busS` at a
price of at most `busPrice BL`; and `busS` is the run of the verifier's bus balance with the
bytecode's value computed. -/
theorem busCompiled (P : Cost.MachineProgram) (hP : Cost.Includes P NodeExtractor.busSC.costDeps)
    (H : Bytes → Option Digest) (layout : Layout) (L BL : ℕ) (s : VerifierProgramState)
    (h : NodeExtractor.Inv L s) (hl : NodeExtractor.BusOk layout) (hbl : layout.bytecode.length ≤ BL) :
    Cost.RunsBody P NodeExtractor.busSC.costIdx [Cost.encodeValue layout, Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.busS layout s))
        (Cost.machineCost P NodeExtractor.busSC.costIdx [Cost.encodeValue layout, Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.busSC.costIdx [Cost.encodeValue layout, Cost.encodeValue s] ≤
        NodeExtractor.busPrice BL ∧
      NodeExtractor.vrun H keccakPermAnswers (verifyBusBalance computedBytecodeValue layout) s =
        NodeExtractor.busS layout s :=
  ⟨NodeExtractor.busSC.costSpec P hP layout s, NodeExtractor.busSC_cost P hP layout s h hl hbl,
    NodeExtractor.vrun_verifyBusBalance H layout s⟩

/-- **The bus balance's price at the largest shape**: at most `2^50` steps for a bytecode of
`2^34` words, the most `buildLayout` admits. -/
theorem busFigure : NodeExtractor.busPrice (2 ^ 34) ≤ 2 ^ 50 := by
  decide

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The announced sizes and the layout, compiled**: on a state of the invariant and a bytecode of
at most `BL < 2^63` words, the compiled function computes `readSizesS` at a price of at most
`readSizesPrice BL`; and `readSizesS` is the run of the verifier's reading of the announced sizes,
the layout built with the tables' bus flushes over the columns' numbers. -/
theorem readSizesCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P NodeExtractor.readSizesSC.costDeps) (H : Bytes → Option Digest)
    (bytecode : List K) (L BL : ℕ) (s : VerifierProgramState) (h : NodeExtractor.Inv L s)
    (hb : bytecode.length ≤ BL) (hBL : BL < 2 ^ 63) :
    Cost.RunsBody P NodeExtractor.readSizesSC.costIdx [Cost.encodeValue bytecode, Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.readSizesS bytecode s))
        (Cost.machineCost P NodeExtractor.readSizesSC.costIdx
          [Cost.encodeValue bytecode, Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.readSizesSC.costIdx
          [Cost.encodeValue bytecode, Cost.encodeValue s] ≤ NodeExtractor.readSizesPrice BL ∧
      NodeExtractor.vrun H keccakPermAnswers (readAnnouncedSizes bytecode) s =
        NodeExtractor.readSizesS bytecode s :=
  ⟨NodeExtractor.readSizesSC.costSpec P hP bytecode s,
    NodeExtractor.readSizesSC_cost P hP bytecode s h hb hBL,
    NodeExtractor.vrun_readAnnouncedSizes H bytecode s⟩

/-- **The announced sizes' price at the largest shape**: at most `2^38` steps for a bytecode of
`2^34` words. -/
theorem readSizesFigure : NodeExtractor.readSizesPrice (2 ^ 34) ≤ 2 ^ 38 := by
  decide

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The verifier's front with a second public digest, state-passing**: the run of `openingFront`
at the public-input phase for two digests is `frontS`, the phases composed, its claims on the stack
the data's. -/
theorem frontRun (H : Bytes → Option Digest) (bytecode : List K) (publicInput second : Digest)
    (s : VerifierProgramState) :
    NodeExtractor.vrun H keccakPermAnswers
        (openingFront bytecode (SecondDigest.publicInputPhase₂ · publicInput second)) s =
      (NodeExtractor.frontS bytecode publicInput second s).map NodeExtractor.frontT :=
  NodeExtractor.vrun_openingFront₂ H bytecode publicInput second s

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The front with a second public digest, compiled**: on a state of the invariant and a bytecode
of at most `BL < 2^63` words, the compiled front computes `frontS` at a price of at most
`frontPrice BL r` for a state of `r` roots; what it returns from such a state is a state of the
invariant with one root more, the layout of a stack of log-size at most `30`, a rate of at most `4`,
and at most `200` claims of bounded data. -/
theorem frontCompiled (P : Cost.MachineProgram) (hP : Cost.Includes P NodeExtractor.frontSC.costDeps)
    (bytecode : List K) (publicInput second : Digest) (L BL : ℕ) (s : VerifierProgramState)
    (h : NodeExtractor.Inv L s) (hb : bytecode.length ≤ BL) (hBL : BL < 2 ^ 63) :
    Cost.RunsBody P NodeExtractor.frontSC.costIdx [Cost.encodeValue bytecode,
        Cost.encodeValue publicInput, Cost.encodeValue second, Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.frontS bytecode publicInput second s))
        (Cost.machineCost P NodeExtractor.frontSC.costIdx [Cost.encodeValue bytecode,
          Cost.encodeValue publicInput, Cost.encodeValue second, Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.frontSC.costIdx [Cost.encodeValue bytecode,
          Cost.encodeValue publicInput, Cost.encodeValue second, Cost.encodeValue s] ≤
        NodeExtractor.frontPrice BL s.roots.length ∧
      ∀ r, NodeExtractor.frontS bytecode publicInput second s = some r →
        NodeExtractor.Inv L r.2 ∧ r.2.roots.length = s.roots.length + 1 ∧
          r.1.1.1.stackLog ≤ 30 ∧ r.1.1.2 ≤ 4 ∧ r.1.2.1.length ≤ 200 ∧
          ∀ c ∈ r.1.2.1, c.Ok 64 :=
  ⟨NodeExtractor.frontSC.costSpec P hP bytecode publicInput second s,
    NodeExtractor.frontSC_cost P hP bytecode publicInput second s h hb hBL,
    fun _ hr ↦ NodeExtractor.frontS_ok h hr⟩

/-- **The front's price at the largest shape**: a bytecode of `2^34` words, a state with no root. -/
theorem frontFigure : NodeExtractor.frontPrice (2 ^ 34) 0 ≤ 2 ^ 52 := by
  decide

section NodeExtractorPins

attribute [local instance] lexOrd

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile in
/-- **The extractor's view of the replay at a node is the state-passing replay's**: at a node under
`seed` for the statement digest `d`, with answers giving the seed at the program's IV input and an
index `pre`, the layout, the levels, the fold challenges, the residual and the committed words the
extractor reads off `replayHistory` are those of `replayS` under the answers through the index. -/
theorem nodeReplayView (prog : LeanIsaProgram) (seed d : Digest) (hash : Bytes → Option Digest)
    (hiv : hash (ivInput prog) = some seed) (pre : Digest → ℕ → Option Bytes) (π : Proof) :
    (replayHistory (SecondDigest.seededSecondDigest prog
        ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩) hash pre keccakPermAnswers π).bind
        (NodeExtractor.historyView (SecondDigest.seededSecondDigest prog
          ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩)) =
      (NodeExtractor.replayS (indexAnswers prog hash pre) (bytecodeWords prog) seed d π).map
        (NodeExtractor.replayView pre) :=
  NodeExtractor.replay_view prog seed d hash hiv pre π

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Extraction.Fast in
/-- **A node's extraction as one data function**: at an index that answers as the list's index at
the Merkle lengths (`64`, `384` and `512` bytes), `nodeExtractionAt` is `nodeExtractD`: the
state-passing replay under the answers through the index, the backward pass from its roots through
the index, and the candidate execution of the first level's lanes on the runner's tables, if it
holds the seed in memory words `2` and `3`. -/
theorem nodeExtractionData (G : Salted.SaltedGuest) (seed d : Digest) (L : List Bytes)
    (idx : LeanVM.Extraction.Fast.SortedMap (List UInt64 × ℕ) LeanVM.Extraction.Fast.Hits)
    (hidx : ∀ d len, (len = 64 ∨ len = 384 ∨ len = 512) →
      preimageIn idx d len = listIndex (Salted.keyedAnswers G.program seed) L d len)
    (π : Proof) :
    Salted.nodeExtractionAt G seed d L π = NodeExtractor.nodeExtractD G.program seed d idx π :=
  NodeExtractor.nodeExtractionAt_eq G seed d L idx hidx π

/-- **The shapes' facts the node extractor rests on**, decided over the admissible ladders (stacks of
at most `2^30` rows, rate exponents at most `4`): the first level folds `6` variables and every later
one `4`, so the stack's root has width `64` and the opening's `3 · 2^4 = 48`; the levels fit the
backward pass (`ShapeFits`); and at the replay's roots the backward pass's leaves are at most `2^29`
and its price without the lookups at most `2^49` (`BackwardOk`). -/
theorem nodeShapeFacts : ∀ μ < 31, ∀ R < 5,
    NodeExtractor.FoldsOk (LeanVM.Parameters.Whir.ladder μ R) = true ∧
      ((LeanVM.Parameters.Whir.ladder μ R).map fun levels ↦
        NodeExtractor.ShapeFits μ 0 levels).getD true = true ∧
      ((LeanVM.Parameters.Whir.ladder μ R).map fun levels ↦
        NodeExtractor.BackwardOk μ levels).getD true = true :=
  fun μ hμ R hR ↦ ⟨NodeExtractor.foldsOk_table μ hμ R hR, NodeExtractor.shapeFits_table μ hμ R hR,
    NodeExtractor.backwardOk_table μ hμ R hR⟩

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile in
/-- **The node extractor's program outputs a node's extraction within its price**: on the seed, a
statement digest, an index of a list `L` under the seed's answers with `D` levels
(`IsListIndex`) and a proof `π`, the output of `nodeProgramOf G.program` within
`nodeBudget G.program D (encodeValue π).size` is the encoding of `nodeExtractionAt`. -/
theorem nodeExtractorOutput (G : Salted.SaltedGuest) (seed d : Digest) (L : List Bytes) (D : ℕ)
    (idx : LeanVM.Extraction.Fast.SortedMap (List UInt64 × ℕ) LeanVM.Extraction.Fast.Hits)
    (π : Proof) (h : Salted.IsListIndex (Salted.keyedAnswers G.program seed) L D idx) :
    (NodeExtractor.nodeProgramOf G.program).outputWithinBudget
        (NodeExtractor.nodeBudget G.program D (Cost.encodeValue π).size)
        (Salted.nodeExtractorInput seed d idx π) =
      some (Cost.encodeValue (Salted.nodeExtractionAt G seed d L π)) :=
  NodeExtractor.nodeProgram_output G seed d L D idx π h

/-- **The node extractor extracts for `G`**: `nodeExtractorOf G S` (the program `nodeProgramOf`,
its price `nodeBudget`, its accepted price the price at the size `S`, its accepted size `S`) is a
`NodeExtractor` that `Extracts G`, the proofs the deferring verifier accepts having size at most
`S`. -/
theorem nodeExtractorExtracts (G : Salted.SaltedGuest) (S : ℕ)
    (hS : NodeExtractor.AcceptedWithin G S) :
    (NodeExtractor.nodeExtractorOf G S).Extracts G ∧
      (NodeExtractor.nodeExtractorOf G S).program = NodeExtractor.nodeProgramOf G.program ∧
      (∀ D size, (NodeExtractor.nodeExtractorOf G S).price D size =
        NodeExtractor.nodeBudget G.program D size) ∧
      (∀ D, (NodeExtractor.nodeExtractorOf G S).acceptedPrice D =
        NodeExtractor.nodeBudget G.program D S) ∧
      (NodeExtractor.nodeExtractorOf G S).acceptedSize = S :=
  ⟨NodeExtractor.nodeExtractorOf_extracts G S hS, NodeExtractor.nodeExtractorOf_program G S,
    NodeExtractor.nodeExtractorOf_price G S, NodeExtractor.nodeExtractorOf_acceptedPrice G S,
    NodeExtractor.nodeExtractorOf_acceptedSize G S⟩

/-- **Soundness of salted aggregation with the tree extractor and node extractor programs**, at a
bound on the size of the proofs the deferring verifier accepts: `saltedTreeExtractorSoundness` at
`nodeExtractorOf G S`, with no hypothesis on a program. -/
theorem saltedNodeExtractorSoundness : NodeExtractor.SaltedAggregationSoundnessOfAcceptedSize :=
  NodeExtractor.saltedAggregationSoundnessOfAcceptedSize

open LeanVM.Semantics in
/-- **The node extractor's price, evaluated**: at an index of at most `51` levels, the price at a
proof's size `s` is at most `nodeConst + 1589 · s`, and `nodeConst + 1589 · 2^20 ≤ 2^54`. -/
theorem nodeExtractorPriceFigure (prog : LeanIsaProgram) (D : ℕ) (hD : D ≤ 51) (s : ℕ) :
    NodeExtractor.nodeBudget prog D s ≤ NodeExtractor.nodeConst + 1589 * s ∧
      NodeExtractor.nodeConst + 1589 * 2 ^ 20 ≤ 2 ^ 54 :=
  ⟨NodeExtractor.nodeBudget_le prog hD s, NodeExtractor.nodeConst_le⟩

/-- **The figures at the node extractor**: at most `2^-63` for trees of `40` distinct nodes on
outputs of size at most `2^45`, `2^-60` for `273` on `2^48`, `2^-58` for `1,300` on `2^50`, at
`nodeExtractorOf G S` for a bound `S ≤ 2^20` on the accepted proofs' size. -/
theorem saltedNodeExtractorFigures : NodeExtractor.SaltedNodeFigures :=
  NodeExtractor.saltedNodeFigures

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier in
/-- **The verifiers with a second public digest accept only proofs of the accepted shape**: over
any hash and permutation, from any seed, a proof the deferring verifier (for any claim) or the full
verifier accepts has a stream of at most `8192` scalars and at most `8` phases of openings, each of
at most `256` openings with a leaf of at most `64` words, a path of at most `32` siblings and a
position below `2^32`. -/
theorem acceptedProofShape (H : Bytes → Id Digest) (F : KeccakState → Id KeccakState)
    (claim : BytecodeClaim) (bytecode : List K) (publicInput second : Digest) (seed : KeccakState)
    (π : Proof) :
    (runProofWithHash H F (SecondDigest.deferringVerifierProgram₂ claim bytecode publicInput second)
        seed π = true → NodeExtractor.AcceptedShape π) ∧
      (runProofWithHash H F (SecondDigest.leanVmVerifierProgram₂ bytecode publicInput second) seed
        π = true → NodeExtractor.AcceptedShape π) :=
  ⟨NodeExtractor.deferred₂_shape H F claim bytecode publicInput second seed π,
    NodeExtractor.verifier₂_shape H F bytecode publicInput second seed π⟩

open LeanVM.Protocol.Compile in
/-- **The size of a proof of the accepted shape**: at most `acceptedProofSize = 706579 ≤ 2^20`. -/
theorem acceptedProofSizeFigure :
    (∀ π : Proof, NodeExtractor.AcceptedShape π →
      (Cost.encodeValue π).size ≤ NodeExtractor.acceptedProofSize) ∧
      NodeExtractor.acceptedProofSize = 706579 ∧ NodeExtractor.acceptedProofSize ≤ 2 ^ 20 :=
  ⟨fun _ h ↦ NodeExtractor.size_le_of_acceptedShape h, NodeExtractor.acceptedProofSize_eq,
    NodeExtractor.acceptedProofSize_le⟩

/-- **The proofs the deferring verifier accepts have size at most `acceptedProofSize`**: under a
seed's keyed hash, for any statement digest and claim on the bytecode, for every salted guest. -/
theorem acceptedProofsWithin (G : Salted.SaltedGuest) :
    NodeExtractor.AcceptedWithin G NodeExtractor.acceptedProofSize :=
  NodeExtractor.acceptedWithin G

/-- **Soundness of salted aggregation with the tree extractor and node extractor programs**:
`saltedTreeExtractorSoundness` at `nodeExtractorOf G acceptedProofSize`, with no hypothesis on a
program besides the guest's. -/
theorem saltedNodeProgramSoundness : NodeExtractor.SaltedAggregationSoundnessOfNodeProgram :=
  NodeExtractor.saltedAggregationSoundnessOfNodeProgram

/-- **The figures at the node extractor program**: at most `2^-63` for trees of `40` distinct nodes
on outputs of size at most `2^45`, `2^-60` for `273` on `2^48`, `2^-58` for `1,300` on `2^50`, at
`nodeExtractorOf G acceptedProofSize`. -/
theorem saltedNodeProgramFigures : NodeExtractor.SaltedNodeProgramFigures :=
  NodeExtractor.saltedNodeProgramFigures

end NodeExtractorPins

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier in
/-- **The stack's commitment, compiled**: on a state whose sponge has at most four pending lanes
and word-sized tags, the compiled function computes `commitStackS` at a price of at most
`commitPrice r + 4000` for the state's `r` roots; and `commitStackS` is the run of the verifier's
commitment to the stack. -/
theorem commitStackCompiled (P : Cost.MachineProgram)
    (hP : Cost.Includes P NodeExtractor.commitStackSC.costDeps) (H : Bytes → Option Digest)
    (logN R : ℕ) (s : VerifierProgramState) (hN : logN < 2 ^ 63) (hR : R < 2 ^ 60)
    (h : NodeExtractor.StateOk s) :
    Cost.RunsBody P NodeExtractor.commitStackSC.costIdx
        [Cost.encodeValue logN, Cost.encodeValue R, Cost.encodeValue s]
        (Cost.encodeValue (NodeExtractor.commitStackS logN R s))
        (Cost.machineCost P NodeExtractor.commitStackSC.costIdx
          [Cost.encodeValue logN, Cost.encodeValue R, Cost.encodeValue s]) ∧
      Cost.machineCost P NodeExtractor.commitStackSC.costIdx
          [Cost.encodeValue logN, Cost.encodeValue R, Cost.encodeValue s] ≤
        NodeExtractor.commitPrice s.roots.length + 4000 ∧
      NodeExtractor.vrun H keccakPermAnswers (commitStack logN R) s =
        (NodeExtractor.commitStackS logN R s).map ((), ·) :=
  ⟨NodeExtractor.commitStackSC.costSpec P hP logN R s,
    NodeExtractor.commitStackSC_cost P hP logN R s hN hR h,
    NodeExtractor.vrun_commitStack H logN R s⟩

end
end Recursion

/-- info: 'Recursion.Salted.saltedAggregationSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Salted.saltedAggregationSoundness

/-- info: 'Recursion.Salted.saltedReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Salted.saltedReduction

/-- info: 'Recursion.Salted.saltedTreeRecordsWin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Salted.saltedTreeRecordsWin

/-- info: 'Recursion.Salted.recordsCheckWithinEvaluations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Salted.recordsCheckWithinEvaluations

/-- info: 'Recursion.Salted.bitLength_reductionProgram_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Salted.bitLength_reductionProgram_le

/-- info: 'Recursion.Salted.tree_soundAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Salted.tree_soundAt

/-- info: 'Recursion.singleProofCoreWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.singleProofCoreWith

/-- info: 'Recursion.aggregationSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.aggregationSoundness

/-- info: 'Recursion.compiledGuestKnowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.compiledGuestKnowledgeSoundness

/-- info: 'Recursion.nodeExtractionComputed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.nodeExtractionComputed

/-- info: 'Recursion.extractorRunningTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.extractorRunningTime

/-- info: 'Recursion.treeExtractorRunningTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.treeExtractorRunningTime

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

/-- info: 'Recursion.xmss_claim_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.xmss_claim_event

/-- info: 'Recursion.sphincs_claim_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.sphincs_claim_event

/-- info: 'Recursion.roundError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.roundError_le

/-- info: 'Recursion.batchingError_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.batchingError_eq

/-- info: 'Recursion.da_digest_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.da_digest_event

/-- info: 'Recursion.membershipError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.membershipError_le

/-- info: 'Recursion.batching_add_membership_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.batching_add_membership_le

/-- info: 'Recursion.escapeInBadChallenges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.escapeInBadChallenges

/-- info: 'Recursion.badChallengesDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.badChallengesDensity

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

/-- info: 'Recursion.erasureExtractorValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureExtractorValid

/-- info: 'Recursion.badGroupOnLargerList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.badGroupOnLargerList

/-- info: 'Recursion.queryPassDensityAtLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.queryPassDensityAtLevel

/-- info: 'Recursion.queryPassDensityAtLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.queryPassDensityAtLast

/-- info: 'Recursion.queryGroupNeverBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.queryGroupNeverBad

/-- info: 'Recursion.deployedThresholdsSeparate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.deployedThresholdsSeparate

/-- info: 'Recursion.erasureStatementAboutOneProof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureStatementAboutOneProof

/-- info: 'Recursion.queryPassCompleteOnLargerList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.queryPassCompleteOnLargerList

/-- info: 'Recursion.replayHistory_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.replayHistory_eq

/-- info: 'Recursion.cert_D_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.cert_D_opening

/-- info: 'Recursion.extractE_eq_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.extractE_eq_backward

/-- info: 'Recursion.interpolate_enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.interpolate_enc

/-- info: 'Recursion.secondDigestCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.secondDigestCertificate

/-- info: 'Recursion.SecondDigest.leanVmCert₂_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.SecondDigest.leanVmCert₂_bound

/-- info: 'Recursion.SecondDigest.doomed_of_not_extracted₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.SecondDigest.doomed_of_not_extracted₂

/-- info: 'Recursion.secondDigestStatementAboutOneProof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.secondDigestStatementAboutOneProof

/-- info: 'Recursion.secondDigestEscapeInBadChallenges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.secondDigestEscapeInBadChallenges

/-- info: 'Recursion.secondDigestBadGroupOnLargerList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.secondDigestBadGroupOnLargerList

/-- info: 'Recursion.secondDigestQueryPassOnLargerList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.secondDigestQueryPassOnLargerList

/-- info: 'Recursion.secondDigestQueryGroupNeverBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.secondDigestQueryGroupNeverBad

/-- info: 'Recursion.secondDigestBadChallengesDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.secondDigestBadChallengesDensity

/-- info: 'Recursion.erasureDecoderCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureDecoderCorrect

/-- info: 'Recursion.erasureDecoderIsInterpolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureDecoderIsInterpolation

/-- info: 'Recursion.erasureLevelDecodeCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureLevelDecodeCompiled

/-- info: 'Recursion.erasureDecoderFigures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureDecoderFigures

/-- info: 'Recursion.ErasureCost.locatorC_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.locatorC_cost

/-- info: 'Recursion.ErasureCost.decodeLimbMC_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.decodeLimbMC_cost

/-- info: 'Recursion.ErasureCost.decodeMC_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.decodeMC_cost

/-- info: 'Recursion.ErasureCost.levelDecodeMC_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.levelDecodeMC_cost

/-- info: 'Recursion.ErasureCost.planFwdQ_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.planFwdQ_cost

/-- info: 'Recursion.ErasureCost.planInvQ_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.planInvQ_cost

/-- info: 'Recursion.ErasureCost.decodeLimbM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.decodeLimbM_eq

/-- info: 'Recursion.erasureMarkedInversionCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureMarkedInversionCompiled

/-- info: 'Recursion.erasureMarkedFigures' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.erasureMarkedFigures

/-- info: 'Recursion.ErasureCost.preimageIndex_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.preimageIndex_good

/-- info: 'Recursion.ErasureCost.preimageIndex_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.preimageIndex_keys

/-- info: 'Recursion.ErasureCost.preimageLookup_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.preimageLookup_cost

/-- info: 'Recursion.ErasureCost.markedLeavesInC_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.markedLeavesInC_cost

/-- info: 'Recursion.erasureListIndexCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureListIndexCompiled

/-- info: 'Recursion.ErasureCost.listedIndexPrice_39' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.listedIndexPrice_39

/-- info: 'Recursion.ErasureCost.listedIndexLookup_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.listedIndexLookup_cost

/-- info: 'Recursion.erasureBackwardCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureBackwardCompiled

/-- info: 'Recursion.erasureBackwardFigures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.erasureBackwardFigures

/-- info: 'Recursion.ErasureCost.backwardM_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.backwardM_rel

/-- info: 'Recursion.ErasureCost.backwardMC_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.backwardMC_cost

/-- info: 'Recursion.ErasureCost.levelMC_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ErasureCost.levelMC_cost

/-- info: 'Recursion.saltedTreeExtractorSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedTreeExtractorSoundness

/-- info: 'Recursion.saltedTreeExtractorExtracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedTreeExtractorExtracts

/-- info: 'Recursion.keyedIndexCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.keyedIndexCompiled

/-- info: 'Recursion.nodeTableDistinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.nodeTableDistinct

/-- info: 'Recursion.secondDigestExtractorValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.secondDigestExtractorValid

/-- info: 'Recursion.saltedTreeExtractorBudgetFigures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedTreeExtractorBudgetFigures

/-- info: 'Recursion.saltedTreeExtractorFigures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedTreeExtractorFigures

/-- info: 'Recursion.whirOpeningCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.whirOpeningCompiled

/-- info: 'Recursion.whirOpeningValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.whirOpeningValues

/-- info: 'Recursion.whirOpeningFigure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.whirOpeningFigure

/-- info: 'Recursion.sumcheckCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.sumcheckCompiled

/-- info: 'Recursion.gkrWalkCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.gkrWalkCompiled

/-- info: 'Recursion.gkrWalkFigure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.gkrWalkFigure

/-- info: 'Recursion.tablePhaseCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.tablePhaseCompiled

/-- info: 'Recursion.tablePhaseFigure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.tablePhaseFigure

/-- info: 'Recursion.keccakPhaseCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.keccakPhaseCompiled

/-- info: 'Recursion.keccakPhaseFigure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.keccakPhaseFigure

/-- info: 'Recursion.publicPhaseCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.publicPhaseCompiled

/-- info: 'Recursion.publicPhaseFigure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.publicPhaseFigure

/-- info: 'Recursion.ringSwitchCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.ringSwitchCompiled

/-- info: 'Recursion.ringSwitchFigure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.ringSwitchFigure

/-- info: 'Recursion.busCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.busCompiled

/-- info: 'Recursion.busFigure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.busFigure

/-- info: 'Recursion.readSizesCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.readSizesCompiled

/-- info: 'Recursion.readSizesFigure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.readSizesFigure

/-- info: 'Recursion.commitStackCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.commitStackCompiled

/-- info: 'Recursion.frontRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.frontRun

/-- info: 'Recursion.frontCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.frontCompiled

/-- info: 'Recursion.frontFigure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Recursion.frontFigure

/-- info: 'Recursion.nodeReplayView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.nodeReplayView

/-- info: 'Recursion.nodeExtractionData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.nodeExtractionData

/-- info: 'Recursion.nodeShapeFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.nodeShapeFacts

/-- info: 'Recursion.nodeExtractorOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.nodeExtractorOutput

/-- info: 'Recursion.nodeExtractorExtracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.nodeExtractorExtracts

/-- info: 'Recursion.saltedNodeExtractorSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedNodeExtractorSoundness

/-- info: 'Recursion.nodeExtractorPriceFigure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.nodeExtractorPriceFigure

/-- info: 'Recursion.saltedNodeExtractorFigures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedNodeExtractorFigures

/-- info: 'Recursion.acceptedProofShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.acceptedProofShape

/-- info: 'Recursion.acceptedProofSizeFigure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.acceptedProofSizeFigure

/-- info: 'Recursion.acceptedProofsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.acceptedProofsWithin

/-- info: 'Recursion.saltedNodeProgramSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedNodeProgramSoundness

/-- info: 'Recursion.saltedNodeProgramFigures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.saltedNodeProgramFigures
