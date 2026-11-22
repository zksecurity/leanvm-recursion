/-
  RecursionStatement.Salted.Statement

  The end statements of the salted leanVM: the tree's records, the reduction, and soundness of
  aggregation for a salt under a hypothesis on Keccak on the local games.
-/

module

public import RecursionStatement.Salted.Program
public import RecursionStatement.Salted.Event
public import RecursionStatement.Salted.Densities

/-!
# Soundness of salted aggregation

The salt is drawn uniformly after the adversary's program is fixed. `Pr[salt | E]` is the
probability that a uniformly random salt has the property `E` (`uniformProbability`). A program of
leanVM's cost machine is run on the salt and its seed (`saltInput`); the adversary's output is
parsed as a tree output (`treeOutput`), a player's output as records (`recordsOutput`).

**The bad event** for an adversary's output `o`, a salt, a depth and a number of nodes: the outer
verifier accepts the root for the salt (`SaltedRootAccepted`), the tree extracted under the salt's
seed does not hold a claim of the root (`ClaimsHeldAt`), awareness is not broken
(`BreaksAwarenessAt`), and the tree has at most that many distinct nodes (`AtMostDistinctNodes`).

**The records of a list of nodes** (`treeRecords o nodes`), one part for each local game: for the
collision game the listed inputs, the DA root's derived claim, and at every node its statement and,
decoded, its decoded statement and the DA claim its matrix opens; for the proof game the list and
every node's statement and proof; for the batching game every decoded node's children and hints; for
the membership game every decoded node's DA root and matrix.

The three statements, each for a salted guest `G` that is knowledge sound (`G.KnowledgeSound`):

1. **`SaltedTreeRecordsWin`**, with no probability in it: for every salt and output, on the event
   without the bound on the nodes, the records of every list of the extracted tree's distinct nodes
   win a local game (`WinsLocalGame`).
2. **`SaltedReduction`**: for a tree extractor `T` that is a program of the cost machine with its
   budget, a function of the depth, of a number of nodes and of the size of the adversary's output,
   under its specification (`T.Extracts G`: run on the seed, the depth and an output that parses
   as `o` whose tree has at most `nodes` distinct nodes, within its budget at the depth, `nodes`
   and the output's size, it outputs a list of the distinct nodes of the tree extracted with the
   erasure-decoding extractor, `saltedTree`), and for every adversary program `A`, the reduction
   program (`reductionProgram A T depth`: run `A`, run `T`, write the records with
   `recordsWriter`) runs within the reduction's budget (`reductionBudget`: the adversary's budget,
   the most the extractor's budget at the depth and `nodes` is on the adversary's outputs, the
   writer's at `nodes` and the entry's), and the bad event's probability is at most the sum of the
   reduction program's winning probabilities in the four local games. A batching record that wins
   comes from an explained node whose deferred claim holds with the bytecode's shape: its children
   have the bytecode's shape, and its batching defers that claim, so the hints have
   `log₂ |bytecode|` rounds.
3. **`SaltedAggregationSoundness`**: under the same two hypotheses and a hypothesis on Keccak,
   written out, on the local games only, the bad event has probability at most the bound with the
   numbers `2^-128` (`proofError`) and `2^-177`, at `S` the adversary's bit length and the bits the reduction adds
   to it (`reductionBits`), and at the reduction program's budget. The reduction program's bit
   length is at most `S`; the hypothesis is applied at it, and the bound grows with `S`.

**The hypothesis on Keccak** for a step count `keccakCost` (`τ`): for every program `P` and budget,
with `S` the bit length of `P` and `e` the budget over `keccakCost` plus the most evaluations of
Keccak-f[1600] that checking `P`'s records takes over the salts (`checkEvaluations`), each local
game is won with probability at most its bound at `(S, e)`: `collisionBound` for the collision game
and `zeroTestBound` at the game's density for the other three, the densities being `proofError` for
a proof's challenge groups, `batchingError` and `membershipError`. `proofError` is `2^-128`, the
bound, at a group of a proof's challenges discounted by the proof of work before it, of the share of
challenges bad on its boundary (`BadChallengesDensity`) and of the share at which an unsupported
member or residual passes a query group (`QueryPassDensity`, `QueryPassDensityLast`); a query
group's challenges are never bad on its boundary (`QueryGroupNotBad`). The bounds are those
`notes/salted-spec.md` (section 3.3) derives on paper for the ideal model with `S` bits of advice,
`adviceBound` the term of the transfer from preset edges to advice, except that the collision
bound's main term is `2e²·2^-256`, twice the specification's, the factor of that transfer. For an
ideal permutation and adversaries without advice, `RecursionStatement/Salted/Ideal.lean` states the
hypothesis at the four games (`SaltedLocalGamesRpm`). For an ideal permutation of which the
adversary has fixed a list of edges, `RecursionStatement/Salted/Preset.lean` states the collision,
batching, membership and proof games (`SaltedLocalGamesPreset`), and that their bounds, transferred
to advice by the theorem of Coretti, Dodis and Guo (`AdviceTransfer`,
`RecursionStatement/Advice.lean`), are within `collisionBound` and `zeroTestBound`
(`PresetBoundsWithinHypothesis`). For an ideal permutation of which the adversary holds `S` bits of
advice, `RecursionStatement/Salted/Advice.lean` states that the collision, batching, membership and
proof games are within these bounds (`SaltedLocalGamesAdvice`). At `keccakCost = 1` the hypothesis
counts one evaluation per step; a larger value asserts that no program evaluates Keccak-f in fewer
steps.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Cost
open scoped ENNReal

@[expose] public section

variable (G : SaltedGuest)

/-! ## The players -/

/-- **A player's input** for a salt: the salt and its seed. -/
def saltInput (salt : Salt) : Salt × Digest := (salt, seedOfSalt G.program salt)

/-- **A player's records** for a salt: the program's output on the salt and its seed within the
budget, parsed as records. -/
def _root_.LeanVM.Cost.MachineProgram.recordsOutput (P : MachineProgram) (budget : ℕ)
    (salt : Salt) : Option Records :=
  (P.outputWithinBudget budget (encodeValue (saltInput G salt))).bind decodeValue

/-- **A program's output** on a salt within a budget: the program run on the salt and its seed
(`saltInput`), its output if the run's price is at most the budget, parsed. The run's fuel, a bound
on its nested calls, is the budget, as each call costs at least `1`. -/
def _root_.LeanVM.Cost.MachineProgram.output {α : Type} [MachineDecoding α] (P : MachineProgram)
    (salt : Salt) (budget : ℕ) : Option α := do
  let input := encodeValue (saltInput G salt)
  let (value, price) ← runMachineProgram P budget input
  guard (price ≤ budget)
  decodeValue value

/-- **The most evaluations of checking a program's records**, over the salts: of Keccak-f[1600],
counted by `Records.evaluations`; `0` at a salt without records. -/
noncomputable def checkEvaluations (P : MachineProgram) (budget : ℕ) : ℕ :=
  Finset.univ.sup fun salt : Salt ↦
    let records : Option Records := P.output G salt budget
    (records.map (·.evaluations G)).getD 0

/-- **The Keccak-f evaluations in play for a program** within a budget, one evaluation of
Keccak-f[1600] costing `keccakCost` steps of the cost machine: those its budget pays for,
`budget / keccakCost`, and the most that checking its output takes over the salts
(`checkEvaluations`). -/
noncomputable def _root_.LeanVM.Cost.MachineProgram.keccakEvaluations (P : MachineProgram)
    (keccakCost budget : ℕ) : ℝ≥0∞ :=
  let paid : ℝ≥0∞ := (budget : ℝ≥0∞) / keccakCost
  let checking : ℝ≥0∞ := checkEvaluations G P budget
  paid + checking

/-! ## The local games together -/

/-- **The records win a local game** for a salt. -/
def WinsLocalGame (salt : Salt) (r : Records) : Prop :=
  WinsCollision G salt r.collisions ∨ WinsProof G salt r.proofs ∨ WinsBatching G salt r.batchings ∨
    WinsMembership G salt r.matrices

/-! ## The records of the extracted tree -/

/-- **A node's collision records**: its statement; decoded, the decoded statement and the DA claim
its matrix opens, if any. -/
def nodeCollisionRecords (n : TreeNode) : List CollisionRecord :=
  .statement n.statement ::
    match n.decoding with
    | none => []
    | some d => .statement d.statement ::
      match d.witness.daMatrix with
      | none => []
      | some (claim, _) => [.daClaim claim]

/-- **A node's batching record**: decoded, its witness's children and hints. -/
def nodeBatchings (n : TreeNode) : List BatchingRecord :=
  match n.decoding with
  | none => []
  | some d => [⟨d.witness.children, d.witness.batchingHints⟩]

/-- **A node's matrix record**: decoded with a matrix, the root of the DA claim it opens and the
matrix. -/
def nodeMatrices (n : TreeNode) : List MatrixRecord :=
  match n.decoding with
  | none => []
  | some d =>
    match d.witness.daMatrix with
    | none => []
    | some (claim, matrix) => [⟨claim.daRoot, matrix⟩]

/-- **The records of a tree output and a list of nodes**: for the collision game the listed inputs,
the DA root's derived claim and the nodes' collision records; the list with the nodes' statements
and proofs; the nodes' batching records; the nodes' matrix records. -/
def treeRecords (o : TreeOutput) (tree : List TreeNode) : Records :=
  let derived : List CollisionRecord := match o.daRoot with
    | none => []
    | some root => [.derivedDaClaim root]
  { collisions := .payloads o.list :: derived ++ tree.flatMap nodeCollisionRecords
    proofs := ⟨o.list, tree.map fun n ↦ (n.statement, n.proof)⟩
    batchings := tree.flatMap nodeBatchings
    matrices := tree.flatMap nodeMatrices }

/-! ## The tree extractor as a program -/

/-- **A tree extractor**: a program of leanVM's cost machine and its budget, a function of the
depth, of a number of nodes and of the size of the adversary's output (`MachineValue.size`: one for
each constructor, array and closure, and a number's limbs of `64` bits), growing with the number of
nodes. The depth is an argument because the machine prices an operation on a number by its limbs,
so a program that reads the depth pays at least its limbs. -/
structure TreeExtractor where
  /-- The program. -/
  program : MachineProgram
  /-- Its budget at a depth, for a tree of at most a number of distinct nodes, on an output of a
  size. -/
  budget : ℕ → ℕ → ℕ → ℕ
  /-- The budget grows with the number of nodes. -/
  budget_mono : ∀ depth size, Monotone fun nodes ↦ budget depth nodes size

/-- **The tree extractor's input**: the seed, the depth and the adversary's output. -/
def treeExtractorInput (seed : Digest) (depth : ℕ) (output : MachineValue) : MachineValue :=
  .constructor 0 [encodeValue seed, encodeValue depth, output]

/-- **The tree extractor extracts the salted tree's distinct nodes**: for every seed, depth, number
of nodes and output that parses as a tree output `o` whose tree under the seed (`saltedTree`, every
node extracted with the erasure-decoding extractor `extractE`) has at most that many distinct
nodes, the program run on the seed, the depth and the output, within its budget at the depth, the
number of nodes and the output's size, outputs a list of the tree's distinct nodes. -/
def TreeExtractor.Extracts (T : TreeExtractor) : Prop :=
  ∀ (seed : Digest) (depth nodes : ℕ) (output : MachineValue) (o : TreeOutput),
    decodeValue output = some o →
    let tree := saltedTree G seed depth o
    AtMostDistinctNodes nodes tree →
    let run := T.program.outputWithinBudget (T.budget depth nodes output.size)
      (treeExtractorInput seed depth output)
    ∃ distinct, run.bind decodeTree = some distinct ∧ DistinctNodes tree distinct

/-! ## The reduction -/

/-- **The reduction's entry**, on a salt and its seed (position `0`), with the records writer at
`writerIndex`, the extractor's program at `extractorIndex` and the adversary's at
`adversaryIndex`: the adversary's output, then the extractor's on the seed (field `1` of the input),
the depth and that output, then the writer's on the two. -/
def reductionEntry (depth writerIndex extractorIndex adversaryIndex : ℕ) : Term :=
  .letIn (.call adversaryIndex [.position 0])
    (.letIn (.call extractorIndex
        [.constructor 0 [.field 1 (.position 1), .literal (.nat depth), .position 0]])
      (.call writerIndex [.position 1, .position 0]))

/-- **The reduction program** for an adversary program `A`, a tree extractor program and a depth:
the entry at index `0`, then the records writer, the extractor and `A`, each shifted to its place.
It runs `A` on the salt and its seed, runs the extractor on the seed, the depth and `A`'s output,
and writes the records of the extractor's list of nodes. -/
def reductionProgram (A extractor : MachineProgram) (depth : ℕ) : MachineProgram :=
  let writerIndex := 1
  let extractorIndex := writerIndex + recordsWriter.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  #[reductionEntry depth writerIndex extractorIndex adversaryIndex] ++
    recordsWriter.shift writerIndex ++ extractor.shift extractorIndex ++ A.shift adversaryIndex

/-- **The bits the reduction adds to the adversary's program**: the extractor's and the records
writer's bit lengths, the code of the reduction's entry, and twice the binary digits of the index
`8 + |extractor|` at which the adversary's program is placed, by which the code of the count of
functions grows. -/
def reductionBits (extractor : MachineProgram) (depth : ℕ) : ℕ :=
  let writerIndex := 1
  let extractorIndex := writerIndex + recordsWriter.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  let entry := reductionEntry depth writerIndex extractorIndex adversaryIndex
  extractor.bits + recordsWriter.bits + (termCode 0 entry).length +
    2 * adversaryIndex.bits.length

/-- **The most the extractor's budget is on the adversary's outputs**, over the salts: at the depth,
`nodes` and the size of `A`'s output within its budget; `0` at a salt without output. -/
noncomputable def extractorBudgetOn (A : MachineProgram) (T : TreeExtractor)
    (depth nodes budget : ℕ) : ℕ :=
  Finset.univ.sup fun salt : Salt ↦
    ((A.outputWithinBudget budget (encodeValue (saltInput G salt))).map fun output ↦
      T.budget depth nodes output.size).getD 0

/-- **The reduction's budget** at a depth, for trees of at most `nodes` distinct nodes: the
adversary's budget, the most the extractor's budget at the depth and `nodes` is on the adversary's
outputs, the writer's budget at `nodes`, and `16` for the entry. -/
noncomputable def reductionBudget (A : MachineProgram) (T : TreeExtractor) (depth nodes budget : ℕ) :
    ℕ :=
  budget + extractorBudgetOn G A T depth nodes budget + writerBudget nodes + 16

/-! ## The bounded reduction -/

/-- **The bounded reduction's entry**, on a salt and its seed (position `0`), with the records
writer at `writerIndex`, the records checker at `checkerIndex`, the extractor's program at
`extractorIndex` and the adversary's at `adversaryIndex`: the adversary's output, then the
extractor's on the seed (field `1` of the input), the depth and that output, then the writer's on
the two, then the checker's on the records and the bound. -/
def boundedReductionEntry (depth bound writerIndex checkerIndex extractorIndex adversaryIndex : ℕ) :
    Term :=
  .letIn (.call adversaryIndex [.position 0])
    (.letIn (.call extractorIndex
        [.constructor 0 [.field 1 (.position 1), .literal (.nat depth), .position 0]])
      (.letIn (.call writerIndex [.position 1, .position 0])
        (.call checkerIndex [.position 0, .literal (.nat bound)])))

/-- **The bounded reduction program** for an adversary program `A`, a tree extractor program, a
depth and a bound on the records' weight: the entry at index `0`, then the records writer, the
records checker, the extractor and `A`, each shifted to its place. It runs `A` on the salt and its
seed, runs the extractor on the seed, the depth and `A`'s output, writes the records of the
extractor's list of nodes, and outputs them if their weight (`Records.weight`) is at most the
bound. -/
def boundedReductionProgram (A extractor : MachineProgram) (depth bound : ℕ) : MachineProgram :=
  let writerIndex := 1
  let checkerIndex := writerIndex + recordsWriter.toList.length
  let extractorIndex := checkerIndex + recordsChecker.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  #[boundedReductionEntry depth bound writerIndex checkerIndex extractorIndex adversaryIndex] ++
    recordsWriter.shift writerIndex ++ recordsChecker.shift checkerIndex ++
    extractor.shift extractorIndex ++ A.shift adversaryIndex

/-- **The bits the bounded reduction adds to the adversary's program**, besides its depth and its
bound: the extractor's, the records writer's and the records checker's bit lengths, the code of the
reduction's entry at depth and bound `0`, and twice the binary digits of the index at which the
adversary's program is placed, by which the code of the count of functions grows. The depth and the
bound add twice their binary digits. -/
def boundedReductionBits (extractor : MachineProgram) : ℕ :=
  let writerIndex := 1
  let checkerIndex := writerIndex + recordsWriter.toList.length
  let extractorIndex := checkerIndex + recordsChecker.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  let entry := boundedReductionEntry 0 0 writerIndex checkerIndex extractorIndex adversaryIndex
  extractor.bits + recordsWriter.bits + recordsChecker.bits + (termCode 0 entry).length +
    2 * adversaryIndex.bits.length

/-! ## The oracle reduction -/

/-- **The oracle reduction's entry**, on a salt and its seed (position `0`), with the adversary's
program at `adversaryIndex`, the resumption at `resumeIndex` and the finish at `finishIndex`: the
adversary's first round; on its result, the finish on the result and the input, as the reduction's
result; on a call, the same query with the resumption as its continuation, capturing the
adversary's continuation and the input. -/
def forwardEntry (finishIndex resumeIndex adversaryIndex : ℕ) : Term :=
  .case (.call adversaryIndex [.position 0])
    [.constructor 0 [.call finishIndex [.position 0, .position 1]],
     .constructor 1 [.position 0, .closure resumeIndex [.position 1, .position 2]]]

/-- **The oracle reduction's resumption**, on the adversary's continuation (position `0`), the
input (position `1`) and the permutation's answer (position `2`): the adversary's continuation
applied to the answer; on its result, the finish on the result and the input, as the reduction's
result; on a call, the same query with the resumption as its continuation, capturing the
adversary's new continuation and the input. -/
def forwardResume (finishIndex resumeIndex : ℕ) : Term :=
  .case (.applyClosure (.position 0) [.position 2])
    [.constructor 0 [.call finishIndex [.position 0, .position 2]],
     .constructor 1 [.position 0, .closure resumeIndex [.position 1, .position 3]]]

/-- **The oracle reduction's finish**, on the adversary's output (position `0`) and the input, a
salt and its seed (position `1`), with the records writer at `writerIndex`, the records checker at
`checkerIndex` and the extractor's program at `extractorIndex`: the extractor's output on the seed
(field `1` of the input), the depth and the adversary's output, then the writer's on the two, then
the checker's on the records and the bound. -/
def reductionFinish (depth bound writerIndex checkerIndex extractorIndex : ℕ) : Term :=
  .letIn (.call extractorIndex
      [.constructor 0 [.field 1 (.position 1), .literal (.nat depth), .position 0]])
    (.letIn (.call writerIndex [.position 1, .position 0])
      (.call checkerIndex [.position 0, .literal (.nat bound)]))

/-- **The oracle reduction** for an adversary `A`, a tree extractor program, a depth and a bound on
the records' weight: an oracle program that runs `A` on the salt and its seed, passing each of
`A`'s calls for the permutation on to its own caller, then runs the extractor on the seed, the depth
and `A`'s output, writes the records of the extractor's list of nodes, and outputs them if their
weight (`Records.weight`) is at most the bound. Its functions: the entry (`forwardEntry`) at `0`,
the resumption (`forwardResume`) at `1`, the finish (`reductionFinish`) at `2`, then the records
writer, the records checker, the extractor and `A`, each shifted to its place. -/
def oracleReductionProgram (A extractor : MachineProgram) (depth bound : ℕ) : MachineProgram :=
  let writerIndex := 3
  let checkerIndex := writerIndex + recordsWriter.toList.length
  let extractorIndex := checkerIndex + recordsChecker.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  #[forwardEntry 2 1 adversaryIndex, forwardResume 2 1,
      reductionFinish depth bound writerIndex checkerIndex extractorIndex] ++
    recordsWriter.shift writerIndex ++ recordsChecker.shift checkerIndex ++
    extractor.shift extractorIndex ++ A.shift adversaryIndex

/-- **The bits the oracle reduction adds to the adversary's program**, besides its depth and its
bound: the extractor's, the records writer's and the records checker's bit lengths, the code of the
entry, the resumption and the finish at depth and bound `0`, and twice the binary digits of the
index at which the adversary's program is placed, by which the code of the count of functions
grows. The depth and the bound add twice their binary digits. -/
def oracleReductionBits (extractor : MachineProgram) : ℕ :=
  let writerIndex := 3
  let checkerIndex := writerIndex + recordsWriter.toList.length
  let extractorIndex := checkerIndex + recordsChecker.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  extractor.bits + recordsWriter.bits + recordsChecker.bits +
    (termCode 0 (forwardEntry 2 1 adversaryIndex)).length + (termCode 1 (forwardResume 2 1)).length +
    (termCode 2 (reductionFinish 0 0 writerIndex checkerIndex extractorIndex)).length +
    2 * adversaryIndex.bits.length

/-! ## The bounds -/

/-- **The birthday term** at `evaluations` evaluations of Keccak-f[1600]:
`evaluations² · (2^-256 + 2^-508)`, a bound on the chance that among them two outputs agree on the
`256` bits of a digest (`2^-256` a pair), or two states agree on the `512` bits of the state a
digest does not show, the part of the state a sponge carries from one call to the next
(`2^-508` a pair, the inverse permutation counted). -/
noncomputable def birthday (evaluations : ℝ≥0∞) : ℝ≥0∞ :=
  evaluations ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 508)

/-- **The stored-data term** for `bits` bits of data computed before the salt was drawn, at
`evaluations` evaluations of Keccak-f[1600]: `24 · (bits + 512) · evaluations · 2^-256`, what the
data can add to a game's chance. It is the price of the transfer of Coretti, Dodis and Guo from
`bits` bits of data about the permutation to values of it fixed in advance, which one of the
evaluations meets with chance about `2^-256` each. -/
noncomputable def storedData (bits : ℕ) (evaluations : ℝ≥0∞) : ℝ≥0∞ :=
  24 * (bits + 512) * evaluations * 2⁻¹ ^ 256

/-- **The density of a proof's challenge groups**: `2^-128`. At every group of a proof's challenges,
discounted by the proof of work before it, the share of challenges bad on the group's boundary
(`BadChallengesDensity`) and the share at which an unsupported member or residual passes a query
group (`QueryPassDensity`, `QueryPassDensityLast`) are at most `2^-128`, and a query group's
challenges are never bad on its boundary (`QueryGroupNotBad`). -/
noncomputable def proofError : ℝ≥0∞ := 2⁻¹ ^ 128

/-- **The advice term** at `S` bits of advice and `e` evaluations:
`(24(S+512)e + 6)·2^-256 + (24(S+512) + 16)e²·2^-512`, the price of the transfer from preset edges
to `S` bits of advice. -/
noncomputable def adviceBound (S : ℕ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  (24 * (S + 512) * e + 6) * 2⁻¹ ^ 256 + (24 * (S + 512) + 16) * e ^ 2 * 2⁻¹ ^ 512

/-- **The collision bound**: `2e²·2^-256 + 2e²·2^-508` and the advice term. -/
noncomputable def collisionBound (S : ℕ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  2 * e ^ 2 * 2⁻¹ ^ 256 + 2 * e ^ 2 * 2⁻¹ ^ 508 + adviceBound S e

/-- **The zero-testing bound** at the density `δ` of a game's bad challenges:
`2eδ + 14e²·2^-256 + 2e²·2^-508` and the advice term. -/
noncomputable def zeroTestBound (δ : ℝ≥0∞) (S : ℕ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  2 * e * δ + 14 * e ^ 2 * 2⁻¹ ^ 256 + 2 * e ^ 2 * 2⁻¹ ^ 508 + adviceBound S e

/-! ## The statements -/

/-- **The tree's records win on a bad event**: for a knowledge-sound salted guest, every salt, depth
and tree output, if the outer verifier accepts the root for the salt, a claim of the root is not
held by the tree extracted under the salt's seed, and awareness is not broken, then the records of
the output and of every list of that tree's distinct nodes win a local game. -/
def SaltedTreeRecordsWin : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound →
    ∀ (salt : Salt) (depth : ℕ) (o : TreeOutput),
      SaltedRootAccepted G salt o → ¬ ClaimsHeldAt G salt depth o →
      ¬ BreaksAwarenessAt G salt depth o →
      let tree := saltedTree G (seedOfSalt G.program salt) depth o
      ∀ distinct, DistinctNodes tree distinct → WinsLocalGame G salt (treeRecords o distinct)

/-- **The reduction**: for a knowledge-sound salted guest and a tree extractor that extracts its
tree's distinct nodes, every adversary program, depth, number of nodes and budget, the probability
over the salt that the root is accepted, a claim is not held, awareness is not broken and the tree
has at most that many distinct nodes is at most the sum of the reduction program's probabilities,
within the reduction's budget, of winning the four local games. An output whose tree has more
distinct nodes is not in the event; a distinct node is a distinct triple of level, statement and
proof. -/
def SaltedReduction : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ T : TreeExtractor, T.Extracts G →
    ∀ (A : MachineProgram) (depth nodes budget : ℕ),
      let B := reductionProgram A T.program depth
      let budget' := reductionBudget G A T depth nodes budget
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o ∧
          AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o)] ≤
        Pr[salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsCollision G salt r.collisions] +
          Pr[salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsProof G salt r.proofs] +
          Pr[salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsBatching G salt r.batchings] +
          Pr[salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsMembership G salt r.matrices]

/-- **Soundness of salted aggregation**: for a knowledge-sound salted guest and a tree extractor
that extracts its tree's distinct nodes, if one Keccak-f evaluation takes `keccakCost` steps of the
cost machine and for every program and budget each local game is won with probability at most its
bound at the program's bit length and at the budget over `keccakCost` plus the most evaluations of
checking the program's records, then for every adversary program, depth, number of nodes and
budget the root is accepted, a claim is not held, awareness is not broken and the tree has at most
that many distinct nodes with probability at most
`2e(2^-128 + 2^-177) + 44e²·2^-256 + 8e²·2^-508` and four advice terms,
where `S` is the adversary's bit length and the bits the reduction adds to it, and `e` the
reduction's budget over `keccakCost` plus the most evaluations of checking the reduction program's
records. An output whose tree has more distinct nodes is not in the event; a distinct node is a
distinct triple of level, statement and proof. -/
def SaltedAggregationSoundness : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ T : TreeExtractor, T.Extracts G →
    ∀ keccakCost : ℕ,
    (∀ (P : MachineProgram) (budget : ℕ),
      let S := P.bits
      let e := (budget : ℝ≥0∞) / keccakCost + checkEvaluations G P budget
      Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsCollision G salt r.collisions] ≤
          collisionBound S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsProof G salt r.proofs] ≤
          zeroTestBound proofError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsBatching G salt r.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsMembership G salt r.matrices] ≤
          zeroTestBound membershipError S e) →
    ∀ (A : MachineProgram) (depth nodes budget : ℕ),
      let B := reductionProgram A T.program depth
      let budget' := reductionBudget G A T depth nodes budget
      let S := A.bits + reductionBits T.program depth
      let e := (budget' : ℝ≥0∞) / keccakCost + checkEvaluations G B budget'
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o ∧
          AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o)] ≤
        2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
          4 * adviceBound S e

end
end Recursion.Salted
