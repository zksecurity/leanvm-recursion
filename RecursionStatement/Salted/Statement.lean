/-
  RecursionStatement.Salted.Statement

  Parts of the proof of the end statement: the tree's records, the oracle reduction, and the bounds
  of the ideal model.
-/

module

public import RecursionStatement.Salted.Program
public import RecursionStatement.Salted.Event
public import RecursionStatement.Salted.BatchingRound
public import LeanVM.Protocol.Extraction.Fast.Lookup
public import LeanVM.Cost.FastLib

/-!
# The tree's records, the reduction and the bounds

**The records of a list of nodes** (`treeRecords o nodes`), one part for each local game: for the
collision game the listed inputs, the DA root's derived claim, and at every node its statement and,
decoded, its decoded statement and the DA claim its matrix opens; for the proof game the list and
every node's statement and proof; for the batching game every decoded node's children and hints; for
the membership game every decoded node's DA root and matrix.

**An index of a list** (`IsListIndex H L D idx`) is a sorted map of one level of at most `2^D − 2`
entries that answers as the list's index under the answers `H` at the lengths a Merkle inversion
reads. **The prepared output** (`preparedOutput seed o idx`) is what the tree extractor reads of a
tree output `o` under the seed: the root statement and proof, the key's state of the keyed hash, an
index of the list, and the root statement's digest. The oracle reduction computes the key's state
and the root statement's digest with calls for the permutation (the preparation,
`Recursion/Prepare/`), and the list and its index from the record of the adversary's calls (the
record reader, `Recursion/Record/`).

**A tree extractor** (`TreeExtractor`) is a program of the cost machine with its budget, a function
of the depth, of a number of nodes, of the levels of the index and of the size of the root statement
and proof; under its specification (`T.Extracts G`) it outputs, on the seed, the depth and a
prepared output whose tree has at most `nodes` distinct nodes, a list of the distinct nodes of the
tree extracted with the erasure-decoding extractor (`saltedTree`), within its budget.

**The oracle reduction** (`oracleReductionProgram A E Q T depth part`) runs the adversary `A`,
passing each of its calls for the permutation on to its own caller and recording it with its
answer; then the preparation `E` on the adversary's output, whose calls for the permutation are the
reduction's own; then the record reader `Q` on the prepared root and the record, which reads the
list off the record and builds its index; then the tree extractor `T` on the prepared output; and
it outputs the part for one game (field `part` of `Records`) of the records of the extracted nodes,
written by `recordsWriter`. `oracleReductionBits E Q T` is the bits it adds to the adversary's
program.

**The bounds.** `birthday e` and `storedData S e` are the terms of the four games' ideal bounds at
`e` evaluations and `S` stored bits; `adviceBound`, `collisionBound` and `zeroTestBound` are the
bounds the experiments with stored bits are proved within (`SaltedLocalGamesAdvice`,
`RecursionStatement/Salted/Advice.lean`), with `proofError = 2^-128` for a proof's challenge groups.

**`SaltedTreeRecordsWin`**, with no probability in it: for a knowledge-sound guest, every salt and
output, if the root is accepted, a claim of the root is not held by the tree extracted to a depth
and awareness is not broken, the records of every list of that tree's distinct nodes win a local
game (`WinsLocalGame`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Cost
open scoped ENNReal

@[expose] public section

attribute [local instance] lexOrd

variable (G : SaltedGuest)

/-! ## The players -/

/-- **A player's input** for a salt: the salt and its seed. -/
def saltInput (salt : Salt) : Salt × Digest := (salt, seedOfSalt G.program salt)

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

/-- **An index of the list `L` under the answers `H`** of at most `2^D − 2` entries: a sorted map of
one level, keyed by a digest's four words and a length below `2^64`, that answers as the list's
index at the lengths a Merkle inversion of the verifier reads, a node's `64` bytes and a leaf's `384`
or `512`. -/
def IsListIndex (H : Bytes → Option Digest) (L : List Bytes) (D : ℕ)
    (idx : Extraction.Fast.SortedMap (List UInt64 × ℕ) Extraction.Fast.Hits) : Prop :=
  idx.levels.length ≤ 1 ∧ (∀ l ∈ idx.levels, l.entries.size + 2 ≤ 2 ^ D) ∧
    (∀ l ∈ idx.levels, ∀ e ∈ l.entries, e.1.1.length = 4 ∧ e.1.2 < 2 ^ 64) ∧
    ∀ d len, (len = 64 ∨ len = 384 ∨ len = 512) →
      Extraction.Fast.preimageIn idx d len = listIndex H L d len

/-- **A tree extractor**: a program of leanVM's cost machine and its budget, a function of the
depth, of a number of nodes, of the levels `D` of an index of at most `2^D` entries and of the size
of the root statement and proof (`MachineValue.size` of their encodings: one for each constructor,
array and closure, and a number's limbs of `64` bits), growing with the number of nodes. The depth
is an argument because the machine prices an operation on a number by its limbs, so a program that
reads the depth pays at least its limbs. -/
structure TreeExtractor where
  /-- The program. -/
  program : MachineProgram
  /-- Its budget at a depth, for a tree of at most a number of distinct nodes, at an index of at
  most `2^D` entries and a root statement and proof of a size. -/
  budget : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The budget grows with the number of nodes. -/
  budget_mono : ∀ depth D size, Monotone fun nodes ↦ budget depth nodes D size

/-! ## The prepared output -/

/-- **A prepared root**: the root statement and proof, the key's state and the root statement's
digest. -/
abbrev PreparedRoot : Type := NodeStatement × Proof × KeccakState × Digest

/-- **The prepared root of `o` under `seed`**: the root statement and proof, the key's state and
the root statement's digest under `seed`. -/
def preparedRoot (seed : Digest) (o : RootOutput) : PreparedRoot :=
  (o.statement, o.proof, keyStateUnder seed, saltedStatementDigest seed o.statement)

/-- **A prepared output**: the root statement and proof, the key's state, an index of the list and
the root statement's digest. -/
abbrev PreparedOutput : Type :=
  NodeStatement × Proof × KeccakState ×
    Extraction.Fast.SortedMap (List UInt64 × ℕ) Extraction.Fast.Hits × Digest

/-- **The prepared output of `o` under `seed` with the index `idx`**: the root statement and proof;
the key's state; the index; and the root statement's digest under `seed`. -/
def preparedOutput (seed : Digest) (o : TreeOutput)
    (idx : Extraction.Fast.SortedMap (List UInt64 × ℕ) Extraction.Fast.Hits) : PreparedOutput :=
  (o.statement, o.proof, keyStateUnder seed, idx, saltedStatementDigest seed o.statement)

/-- **The tree extractor's input**: the seed, the depth and the prepared output. -/
def treeExtractorInput (seed : Digest) (depth : ℕ) (prepared : PreparedOutput) : MachineValue :=
  .constructor 0 [encodeValue seed, encodeValue depth, encodeValue prepared]

/-- **The tree extractor extracts the salted tree's distinct nodes**: for every seed, depth, number
of nodes, levels `D` and size, and tree output `o` whose root statement and proof have at most that
size and whose tree under the seed (`saltedTree`, every node extracted with the erasure-decoding
extractor `extractE`) has at most that many distinct nodes, and every index of `o`'s list of at most
`2^D` entries, the program run on the seed, the depth and the prepared output of `o` with the index,
within its budget, outputs a list of the tree's distinct nodes. -/
def TreeExtractor.Extracts (T : TreeExtractor) : Prop :=
  ∀ (seed : Digest) (depth nodes D size : ℕ) (o : TreeOutput)
    (idx : Extraction.Fast.SortedMap (List UInt64 × ℕ) Extraction.Fast.Hits),
    IsListIndex (keyedAnswers G.program seed) o.list D idx →
    (encodeValue o.statement).size + (encodeValue o.proof).size ≤ size →
    let tree := saltedTree G seed depth o
    AtMostDistinctNodes nodes tree →
    let run := T.program.outputWithinBudget (T.budget depth nodes D size)
      (treeExtractorInput seed depth (preparedOutput seed o idx))
    ∃ distinct, run.bind decodeTree = some distinct ∧ DistinctNodes tree distinct

/-! ## The oracle reduction -/

/-- **The oracle reduction's entry**, on a salt and its seed (position `0`), with the adversary's
program at `adversaryIndex`, the resumption at `resumeIndex` and the finish at `finishIndex`: the
adversary's first round; on its result, the finish on the result, the input and the empty record,
whose value ends the round; on a call, the same query with the resumption as its continuation,
capturing the adversary's continuation, the input, the query and the empty record. -/
def forwardEntry (finishIndex resumeIndex adversaryIndex : ℕ) : Term :=
  .case (.call adversaryIndex [.position 0])
    [.call finishIndex [.position 0, .position 1, nilTerm],
     .constructor 1 [.position 0,
       .closure resumeIndex [.position 1, .position 2, .position 0, nilTerm]]]

/-- **The oracle reduction's resumption**, on the adversary's continuation (position `0`), the
input (position `1`), the query (position `2`), the record (position `3`) and the permutation's
answer (position `4`): the query and the answer put in front of the record; the adversary's
continuation applied to the answer; on its result, the finish on the result, the input and the
record, whose value ends the round; on a call, the same query with the resumption as its
continuation, capturing the adversary's new continuation, the input, the new query and the
record. -/
def forwardResume (finishIndex resumeIndex : ℕ) : Term :=
  .letIn (consTerm (.constructor 0 [.position 2, .position 4]) (.position 3))
    (.case (.applyClosure (.position 1) [.position 5])
      [.call finishIndex [.position 0, .position 3, .position 1],
       .constructor 1 [.position 0,
         .closure resumeIndex [.position 1, .position 4, .position 0, .position 2]]])

/-- **The oracle reduction's finish**, on the adversary's output (position `0`), the input, a salt
and its seed (position `1`), and the record of the adversary's calls (position `2`), with the
preparation's function `0` at `preparationIndex` and the rest of the finish at `restIndex`: the
preparation on a continuation, the rest of the finish capturing the output, the input and the
record, the seed (field `1` of the input) and the output. The preparation's rounds end with its
calls for the permutation, and its last round applies the continuation to the prepared root. -/
def reductionFinish (preparationIndex restIndex : ℕ) : Term :=
  .call preparationIndex
    [.closure restIndex [.position 0, .position 1, .position 2], .field 1 (.position 1),
      .position 0]

/-- **The rest of the oracle reduction's finish**, on the adversary's output (position `0`), the
input (position `1`), the record (position `2`) and the prepared root (position `3`), with the
records writer at `writerIndex`, the record reader at `readerIndex` and the extractor's program at
`extractorIndex`: the reader's output on the prepared root and the record, the prepared output and
the list; the extractor's output on the seed, the depth and the prepared output; then the writer's
on the tree output of the adversary's root statement, root proof and DA root with the list, and the
extractor's output; and of the records the field `part`, as the reduction's result. -/
def reductionRest (depth part writerIndex readerIndex extractorIndex : ℕ) : Term :=
  .letIn (.call readerIndex [.position 3, .position 2])
    (.letIn (.call extractorIndex
        [.constructor 0 [.field 1 (.position 2), .literal (.nat depth), .field 0 (.position 0)]])
      (.constructor 0 [.field part (.call writerIndex
        [.constructor 0 [.field 0 (.position 2), .field 1 (.position 2), .field 1 (.position 1),
          .field 2 (.position 2)], .position 0])]))

/-- **The oracle reduction** for an adversary `A`, a preparation program, a record reader program,
a tree extractor program, a depth and a part of the records: an oracle program that runs `A` on the
salt and its seed, passing each of `A`'s calls for the permutation on to its own caller and
recording each with its answer; runs the preparation (its function `0`) on the seed and `A`'s
output, its calls for the permutation the reduction's own, with a continuation that runs the record
reader on the prepared root and the record, then the extractor on the seed, the depth and the
prepared output, writes the records of the extractor's list of nodes, and outputs their field
`part`: the collision records at `0`, the proof records at `1`, the batching records at `2`, the
matrix records at `3`. Its functions: the entry (`forwardEntry`) at `0`, the resumption
(`forwardResume`) at `1`, the finish (`reductionFinish`) at `2`, the rest of the finish
(`reductionRest`) at `3`, then the records writer, the preparation, the record reader, the
extractor and `A`, each shifted to its place. -/
def oracleReductionProgram (A preparation reader extractor : MachineProgram) (depth part : ℕ) :
    MachineProgram :=
  let writerIndex := 4
  let preparationIndex := writerIndex + recordsWriter.toList.length
  let readerIndex := preparationIndex + preparation.toList.length
  let extractorIndex := readerIndex + reader.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  #[forwardEntry 2 1 adversaryIndex, forwardResume 2 1,
      reductionFinish preparationIndex 3,
      reductionRest depth part writerIndex readerIndex extractorIndex] ++
    recordsWriter.shift writerIndex ++ preparation.shift preparationIndex ++
    reader.shift readerIndex ++ extractor.shift extractorIndex ++ A.shift adversaryIndex

/-- **The bits the oracle reduction adds to the adversary's program**, besides its depth: the
preparation's, the record reader's, the extractor's and the records writer's bit lengths, the code
of the entry, the resumption, the finish, and its rest at depth `0` and at the part `3`, whose code
is the longest of the four parts, and twice the binary digits of the index at which the adversary's
program is placed, by which the code of the count of functions grows. The depth adds twice its
binary digits. -/
def oracleReductionBits (preparation reader extractor : MachineProgram) : ℕ :=
  let writerIndex := 4
  let preparationIndex := writerIndex + recordsWriter.toList.length
  let readerIndex := preparationIndex + preparation.toList.length
  let extractorIndex := readerIndex + reader.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  preparation.bits + reader.bits + extractor.bits + recordsWriter.bits +
    (termCode 0 (forwardEntry 2 1 adversaryIndex)).length + (termCode 1 (forwardResume 2 1)).length +
    (termCode 2 (reductionFinish preparationIndex 3)).length +
    (termCode 3 (reductionRest 0 3 writerIndex readerIndex extractorIndex)).length +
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
`evaluations` evaluations of Keccak-f[1600]: `25 · (bits + 512) · evaluations · 2^-256`, what the
data can add to a game's chance. It is the price of the transfer of Coretti, Dodis and Guo from
`bits` bits of data about the permutation to values of it fixed in advance, which one of the
evaluations meets with chance about `2^-256` each. -/
noncomputable def storedData (bits : ℕ) (evaluations : ℝ≥0∞) : ℝ≥0∞ :=
  25 * (bits + 512) * evaluations * 2⁻¹ ^ 256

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

end
end Recursion.Salted
