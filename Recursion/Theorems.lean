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
