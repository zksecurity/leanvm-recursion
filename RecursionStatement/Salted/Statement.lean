/-
  RecursionStatement.Salted.Statement

  Parts of the proof of the end statement: the tree's records, the oracle reduction, and the bounds
  of the ideal model.
-/

module

public import RecursionStatement.Salted.Program
public import RecursionStatement.Salted.Event
public import RecursionStatement.Salted.BatchingRound

/-!
# The tree's records, the reduction and the bounds

**The records of a list of nodes** (`treeRecords o nodes`), one part for each local game: for the
collision game the listed inputs, the DA root's derived claim, and at every node its statement with
its node count and, decoded, its decoded statement with the decoded node count and the DA claim its
matrix opens; for the proof game the list and every node's statement, node count and proof; for the
batching game every decoded node's children, their node counts and the hints; for the membership
game every decoded node's DA root and matrix.

**The prepared output** (`preparedOutput seed o`) is what the tree extractor reads of an output `o`
under the seed: the root statement, its node count and the root proof, the key's state of the keyed
hash, the listed inputs of the lengths a Merkle inversion reads with their keyed digests, and the
digest of the root statement with its count. Its hashing grows with the output's size; the oracle
reduction computes it with calls for the permutation (the preparation, `Recursion/Prepare/`).

**A tree extractor** (`TreeExtractor`) is a program of the cost machine with its budget, a function
of a number of nodes and of the size of the adversary's output; under its specification
(`T.Extracts G`) it outputs, on the seed, a number of nodes `nodes` and the prepared output of an
output, the first `nodes` nodes of the tree extracted with the erasure-decoding extractor
(`saltedTree`) to depth `nodes`, within its budget.

**The oracle reduction** (`oracleReductionProgram A E T nodes bound part`) runs the adversary
`A`, passing each of its calls for the permutation on to its own caller, then the preparation `E`
on the adversary's output, whose calls for the permutation are the reduction's own, then the tree
extractor `T` on the prepared output, writes the records of the extracted nodes with
`recordsWriter`, and, if their weight is at most the bound (`recordsChecker`), outputs the part of
the records for one game (field `part` of `Records`). `oracleReductionBits E T` is the bits it adds
to the adversary's program.

**The bounds.** `birthday e` and `storedData S e` are the terms of the games' ideal bounds at `e`
evaluations and `S` stored bits; `adviceBound`, `collisionBound` and `zeroTestBound` are the bounds
the experiments with stored bits are proved within (`SaltedLocalGamesAdvice`,
`RecursionStatement/Salted/Advice.lean`, and awareness), with `proofError = 2^-128` for a proof's
challenge groups.

**`SaltedTreeRecordsWin`**, with no probability in it: for a knowledge-sound guest, every salt,
number of nodes and output whose root's node count is below the number of nodes and below
`2^64 - 1`, if the root is accepted, a claim of the root is not held by the tree extracted to depth
`nodes` (`ClaimsHeldIn`) and awareness is not broken, the records of the first `nodes` nodes of that
tree win a local game (`WinsLocalGame`).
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

/-! ## The local games together -/

/-- **The records win a local game** for a salt. -/
def WinsLocalGame (salt : Salt) (r : Records) : Prop :=
  WinsCollision G salt r.collisions ∨ WinsProof G salt r.proofs ∨ WinsBatching G salt r.batchings ∨
    WinsMembership G salt r.matrices

/-! ## The records of the extracted tree -/

/-- **A node's collision records**: its statement with its node count; decoded, the decoded
statement with the decoded node count and the DA claim its matrix opens, if any. -/
def nodeCollisionRecords (n : TreeNode) : List CollisionRecord :=
  .statement n.statement n.nodeCount ::
    match n.decoding with
    | none => []
    | some d => .statement d.statement d.nodeCount ::
      match d.witness.daMatrix with
      | none => []
      | some (claim, _) => [.daClaim claim]

/-- **A node's batching record**: decoded, its witness's children, their node counts and the
witness's hints. -/
def nodeBatchings (n : TreeNode) : List BatchingRecord :=
  match n.decoding with
  | none => []
  | some d => [⟨d.witness.children, d.childCounts, d.witness.batchingHints⟩]

/-- **A node's matrix record**: decoded with a matrix, the root of the DA claim it opens and the
matrix. -/
def nodeMatrices (n : TreeNode) : List MatrixRecord :=
  match n.decoding with
  | none => []
  | some d =>
    match d.witness.daMatrix with
    | none => []
    | some (claim, matrix) => [⟨claim.daRoot, matrix⟩]

/-- **The opening hash inputs of a list of nodes** under `seed`: the inputs evaluated by the
openings of each node's proof (`proofInputs`), concatenated. -/
def treeProofInputs (seed : Digest) (tree : List TreeNode) : List Bytes :=
  tree.flatMap fun n ↦ proofInputs seed n.proof

/-- **The records of a tree output and a list of nodes** under `seed`: the extended list (the
nodes' opening inputs before the output's list), the DA root's derived claim and the nodes'
collision records; the extended list with the nodes' statements, node counts and proofs; the nodes'
batching records; the nodes' matrix records. -/
def treeRecords (seed : Digest) (o : TreeOutput) (tree : List TreeNode) : Records :=
  let allList := treeProofInputs seed tree ++ o.list
  let derived : List CollisionRecord := match o.daRoot with
    | none => []
    | some root => [.derivedDaClaim root]
  { collisions := .payloads allList :: derived ++ tree.flatMap nodeCollisionRecords
    proofs := ⟨allList, tree.map fun n ↦ (n.statement, n.nodeCount, n.proof)⟩
    batchings := tree.flatMap nodeBatchings
    matrices := tree.flatMap nodeMatrices }

/-! ## The tree extractor as a program -/

/-- **A tree extractor**: a program of leanVM's cost machine and its budget, a function of a number
of nodes and of the size of the adversary's output (`MachineValue.size`: one for each constructor,
array and closure, and a number's limbs of `64` bits), growing with the number of nodes. -/
structure TreeExtractor where
  /-- The program. -/
  program : MachineProgram
  /-- Its budget for a number of nodes, on an output of a size. -/
  budget : ℕ → ℕ → ℕ
  /-- The budget grows with the number of nodes. -/
  budget_mono : ∀ size, Monotone fun nodes ↦ budget nodes size

/-! ## The prepared output -/

/-- **The key's state under `seed`**: the keyed hash's two key blocks, the seed's `32` bytes and
`104` zeros, then `136` zeros, each absorbed by Keccak-f[1600] from the zero state. Every keyed
digest continues from it. -/
def keyStateUnder (seed : Digest) : KeccakState :=
  let permute : KeccakState → Id KeccakState := fun s ↦ pure (keccakF1600 s)
  Id.run (absorbBlockWith permute (Id.run (absorbBlockWith permute (Vector.replicate 25 0)
    (digestBytes seed ++ List.replicate 104 0))) (List.replicate 136 0))

/-- **A prepared output**: the root statement, its node count and the root proof, the key's
state, the listed inputs of the lengths a Merkle inversion reads with their keyed digests, and the
digest of the root statement with its count. -/
abbrev PreparedOutput : Type :=
  NodeStatement × ℕ × Proof × KeccakState × List (Bytes × Digest) × Digest

/-- **The prepared output of `o` under `seed`**: the root statement, its node count and the root
proof; the key's state; the listed inputs of `64`, `384` or `512` bytes, in the list's order, each
with its keyed digest under `seed`; and the digest under `seed` of the root statement with its
count. -/
def preparedOutput (seed : Digest) (o : TreeOutput) : PreparedOutput :=
  (o.statement, o.nodeCount, o.proof, keyStateUnder seed,
    (o.list.filter fun x ↦ x.length = 64 ∨ x.length = 384 ∨ x.length = 512).map
      fun x ↦ (x, keyedHash seed x),
    saltedStatementDigest seed o.statement o.nodeCount)

/-- **The tree extractor's input**: the seed, a number of nodes and the prepared output. -/
def treeExtractorInput (seed : Digest) (nodes : ℕ) (prepared : PreparedOutput) : MachineValue :=
  .constructor 0 [encodeValue seed, encodeValue nodes, encodeValue prepared]

/-- **The tree extractor extracts the salted tree's first nodes and their opening inputs**: for
every seed, number of nodes `nodes` and output that parses as a tree output `o`, the program run on
the seed, `nodes` and the prepared output of `o`, within its budget at `nodes` and the output's
size, outputs the first `nodes` nodes of the tree under the seed to depth `nodes` (`saltedTree`,
every node extracted with the erasure-decoding extractor `extractE`) paired with their opening hash
inputs (`treeProofInputs`). -/
def TreeExtractor.Extracts (T : TreeExtractor) : Prop :=
  ∀ (seed : Digest) (nodes : ℕ) (output : MachineValue) (o : TreeOutput),
    decodeValue output = some o →
    let run := T.program.outputWithinBudget (T.budget nodes output.size)
      (treeExtractorInput seed nodes (preparedOutput seed o))
    let tree := (saltedTree G seed nodes o).take nodes
    run.bind (decodeValue (α := List TreeNode × List Bytes)) =
      some (tree, treeProofInputs seed tree)

/-! ## The oracle reduction -/

/-- **The oracle reduction's entry**, on a salt and its seed (position `0`), with the adversary's
program at `adversaryIndex`, the resumption at `resumeIndex` and the finish at `finishIndex`: the
adversary's first round; on its result, the finish on the result and the input, whose value ends
the round; on a call, the same query with the resumption as its continuation, capturing the
adversary's continuation and the input. -/
def forwardEntry (finishIndex resumeIndex adversaryIndex : ℕ) : Term :=
  .case (.call adversaryIndex [.position 0])
    [.call finishIndex [.position 0, .position 1],
     .constructor 1 [.position 0, .closure resumeIndex [.position 1, .position 2]]]

/-- **The oracle reduction's resumption**, on the adversary's continuation (position `0`), the
input (position `1`) and the permutation's answer (position `2`): the adversary's continuation
applied to the answer; on its result, the finish on the result and the input, whose value ends the
round; on a call, the same query with the resumption as its continuation, capturing the
adversary's new continuation and the input. -/
def forwardResume (finishIndex resumeIndex : ℕ) : Term :=
  .case (.applyClosure (.position 0) [.position 2])
    [.call finishIndex [.position 0, .position 2],
     .constructor 1 [.position 0, .closure resumeIndex [.position 1, .position 3]]]

/-- **The oracle reduction's finish**, on the adversary's output (position `0`) and the input, a
salt and its seed (position `1`), with the preparation's function `0` at `preparationIndex` and the
rest of the finish at `restIndex`: the preparation on a continuation, the rest of the finish
capturing the output and the input, the seed (field `1` of the input) and the output. The
preparation's rounds end with its calls for the permutation, and its last round applies the
continuation to the prepared output. -/
def reductionFinish (preparationIndex restIndex : ℕ) : Term :=
  .call preparationIndex
    [.closure restIndex [.position 0, .position 1], .field 1 (.position 1), .position 0]

/-- **The rest of the oracle reduction's finish**, on the adversary's output (position `0`), the
input (position `1`) and the prepared output (position `2`), with the records writer at
`writerIndex`, the records checker at `checkerIndex` and the extractor's program at
`extractorIndex`: the extractor's output on the seed, the number of nodes and the prepared output,
then the writer's on the adversary's output and the extractor's, then the checker's on the records
and the bound, and of the checked records the field `part`, as the reduction's result. -/
def reductionRest (nodes bound part writerIndex checkerIndex extractorIndex : ℕ) : Term :=
  .letIn (.call extractorIndex
      [.constructor 0 [.field 1 (.position 1), .literal (.nat nodes), .position 2]])
    (.letIn (.call writerIndex [.position 1, .position 0])
      (.constructor 0 [.field part (.call checkerIndex [.position 0, .literal (.nat bound)])]))

/-- **The oracle reduction** for an adversary `A`, a preparation program, a tree extractor program,
a number of nodes, a bound on the records' weight and a part of the records: an oracle program that
runs `A` on the salt and its seed, passing each of `A`'s calls for the permutation on to its own
caller; runs the preparation (its function `0`) on the seed and `A`'s output, its calls for the
permutation the reduction's own, with a continuation that runs the extractor on the seed, the number
of nodes and the prepared output, writes the records of the extractor's list of nodes, and, if their
weight (`Records.weight`) is at most the bound, outputs their field `part`: the collision records at
`0`, the proof records at `1`, the batching records at `2`, the matrix records at `3`. Its
functions: the entry (`forwardEntry`) at `0`, the resumption (`forwardResume`) at `1`, the finish
(`reductionFinish`) at `2`, the rest of the finish (`reductionRest`) at `3`, then the records
writer, the records checker, the preparation, the extractor and `A`, each shifted to its place. -/
def oracleReductionProgram (A preparation extractor : MachineProgram) (nodes bound part : ℕ) :
    MachineProgram :=
  let writerIndex := 4
  let checkerIndex := writerIndex + recordsWriter.toList.length
  let preparationIndex := checkerIndex + recordsChecker.toList.length
  let extractorIndex := preparationIndex + preparation.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  #[forwardEntry 2 1 adversaryIndex, forwardResume 2 1,
      reductionFinish preparationIndex 3,
      reductionRest nodes bound part writerIndex checkerIndex extractorIndex] ++
    recordsWriter.shift writerIndex ++ recordsChecker.shift checkerIndex ++
    preparation.shift preparationIndex ++ extractor.shift extractorIndex ++
    A.shift adversaryIndex

/-- **The bits the oracle reduction adds to the adversary's program**, besides its number of nodes
and its bound: the preparation's, the extractor's, the records writer's and the records checker's
bit lengths, the code of the entry, the resumption, the finish, and its rest at a number of nodes
and a bound of `0` and at the part `3`, whose code is the longest of the four parts, and twice the
binary digits of the index at which the adversary's program is placed, by which the code of the
count of functions grows. The number of nodes and the bound add twice their binary digits. -/
def oracleReductionBits (preparation extractor : MachineProgram) : ℕ :=
  let writerIndex := 4
  let checkerIndex := writerIndex + recordsWriter.toList.length
  let preparationIndex := checkerIndex + recordsChecker.toList.length
  let extractorIndex := preparationIndex + preparation.toList.length
  let adversaryIndex := extractorIndex + extractor.toList.length
  preparation.bits + extractor.bits + recordsWriter.bits + recordsChecker.bits +
    (termCode 0 (forwardEntry 2 1 adversaryIndex)).length + (termCode 1 (forwardResume 2 1)).length +
    (termCode 2 (reductionFinish preparationIndex 3)).length +
    (termCode 3 (reductionRest 0 0 3 writerIndex checkerIndex extractorIndex)).length +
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

/-- **The tree's records win on a bad event**: for a knowledge-sound salted guest, every salt,
number of nodes `nodes` and tree output whose root's node count is at most `nodes` and below
`2^64 - 1`, if the outer verifier accepts the root for the salt, a claim of the root is not held by
the tree extracted under the salt's seed to depth `nodes`, and awareness is not broken, then the
records of the output and of the first `nodes` nodes of that tree win a local game. -/
def SaltedTreeRecordsWin : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound →
    ∀ (salt : Salt) (nodes : ℕ) (o : TreeOutput), o.nodeCount ≤ nodes →
      o.nodeCount < 2 ^ 64 - 1 →
      let seed := seedOfSalt G.program salt
      let tree := saltedTree G seed nodes o
      SaltedRootAccepted G salt o → ¬ ClaimsHeldIn seed o tree →
      ¬ BreaksAwarenessAt G salt nodes o →
      WinsLocalGame G salt (treeRecords seed o (tree.take nodes))

end
end Recursion.Salted
