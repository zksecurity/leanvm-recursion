/-
  RecursionStatement.Salted.Statement

  The end statements of the salted leanVM: the tree's records, the reduction, and soundness of
  aggregation for a salt under a hypothesis on Keccak on the local games.
-/

module

public import RecursionStatement.Salted.Program

/-!
# Soundness of salted aggregation

The salt is drawn uniformly after the adversary's program is fixed. `Pr[salt | E]` is the
probability that a uniformly random salt has the property `E` (`uniformProbability`). A program of
leanVM's cost machine is run on the salt and its seed (`saltInput`); the adversary's output is
parsed as a tree output (`treeOutput`), a player's output as records (`recordsOutput`).

**The bad event** for an adversary's output `o`, a salt and a depth: the outer verifier accepts the
root for the salt (`SaltedRootAccepted`), the tree extracted under the salt's seed does not hold a
claim of the root (`ClaimsHeldAt`), and awareness is not broken (`BreaksAwarenessAt`).

**The records of the extracted tree** (`treeRecords o tree`), one part for each local game: for the
collision game the listed inputs, the DA root's derived claim, and at every node its statement and,
decoded, its decoded statement and the DA claim its matrix opens; for the seed-link game every
decoded node's statement, decoded seed and decoded statement; for the proof game the list and every
node's statement and proof; for the batching game every decoded node's children and hints; for the
membership game every decoded node's DA root and matrix.

The three statements, each for a salted guest `G` that is knowledge sound (`G.KnowledgeSound`):

1. **`SaltedTreeRecordsWin`**, with no probability in it: for every salt and output, a bad event
   makes the records of the extracted tree win a local game (`WinsLocalGame`).
2. **`SaltedReduction`**: for a tree extractor `T` that is a program of the cost machine with its
   budget, under its specification (`T.Extracts G`: run on the seed, the depth and an output that
   parses as `o`, within its budget at the depth and the output's size, it outputs the tree
   extracted from `o`), and for every adversary program `A`, the reduction program
   (`reductionProgram A T depth`: run `A`, run `T`, write the records with `recordsWriter`) runs
   within the reduction's budget (`reductionBudget`: the adversary's budget, the most the
   extractor's budget is on the adversary's outputs, the writer's and the entry's), and the bad
   event's probability is at most the sum of the reduction program's winning probabilities in the
   five local games. A batching record that wins comes from an explained node whose deferred claim
   holds with the bytecode's shape: its children have the bytecode's shape, and its batching defers
   that claim, so the hints have `log₂ |bytecode|` rounds.
3. **`SaltedAggregationSoundness`**: under the same two hypotheses and a hypothesis on Keccak,
   written out, on the local games only, the bad event has probability at most the bound with the
   numbers `2^-128` and `2^-177`, at the reduction program's bit length and budget.

**The hypothesis on Keccak** for a step count `keccakCost` (`τ`): for every program `P` and budget,
with `S` the bit length of `P` and `e` the budget over `keccakCost` plus the most evaluations of
Keccak-f[1600] that checking `P`'s records takes over the salts (`checkEvaluations`), each local
game is won with probability at most its bound at `(S, e)`: `collisionBound` for the collision
game, `seedLinkBound` for the seed link, and `zeroTestBound` at the game's density for the other
three, the densities being `roundError` at the guest program, `batchingError` and
`membershipError`. The bounds are those `notes/salted-spec.md` (section 3.3) derives on paper for
the ideal model with `S` bits of advice, `adviceBound` the term of the transfer from preset edges
to advice; no theorem here proves them. At `keccakCost = 1` the hypothesis counts
one evaluation per step; a larger value asserts that no program evaluates Keccak-f in fewer steps.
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

/-- **The most evaluations of checking a program's records**, over the salts: of Keccak-f[1600],
counted by `Records.evaluations`; `0` at a salt without records. -/
noncomputable def checkEvaluations (P : MachineProgram) (budget : ℕ) : ℕ :=
  Finset.univ.sup fun salt : Salt ↦ ((P.recordsOutput G budget salt).map (·.evaluations G)).getD 0

/-! ## The local games together -/

/-- **The records win a local game** for a salt. -/
def WinsLocalGame (salt : Salt) (r : Records) : Prop :=
  WinsCollision G salt r.collisions ∨ WinsSeedLink G salt r.seedLinks ∨
    WinsProof G salt r.proofs ∨ WinsBatching G salt r.batchings ∨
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

/-- **A node's seed link**: decoded, its statement, the decoded seed and the decoded statement. -/
def nodeSeedLinks (n : TreeNode) : List SeedLinkRecord :=
  match n.decoding with
  | none => []
  | some d => [⟨n.statement, d.seed, d.statement⟩]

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

/-- **The records of a tree output and a tree**: for the collision game the listed inputs, the DA
root's derived claim and the nodes' collision records; the nodes' seed links; the list with the
nodes' statements and proofs; the nodes' batching records; the nodes' matrix records. -/
def treeRecords (o : TreeOutput) (tree : List TreeNode) : Records :=
  let derived : List CollisionRecord := match o.daRoot with
    | none => []
    | some root => [.derivedDaClaim root]
  { collisions := .payloads o.list :: derived ++ tree.flatMap nodeCollisionRecords
    seedLinks := tree.flatMap nodeSeedLinks
    proofs := ⟨o.list, tree.map fun n ↦ (n.statement, n.proof)⟩
    batchings := tree.flatMap nodeBatchings
    matrices := tree.flatMap nodeMatrices }

/-! ## The tree extractor as a program -/

/-- **A tree extractor**: a program of leanVM's cost machine and its budget, a function of the depth
and of the size of the adversary's output (`MachineValue.size`: one for each constructor, array and
closure, and a number's limbs of `64` bits). -/
structure TreeExtractor where
  /-- The program. -/
  program : MachineProgram
  /-- Its budget at a depth, on an output of a size. -/
  budget : ℕ → ℕ → ℕ

/-- **The tree extractor's input**: the seed, the depth and the adversary's output. -/
def treeExtractorInput (seed : Digest) (depth : ℕ) (output : MachineValue) : MachineValue :=
  .constructor 0 [encodeValue seed, encodeValue depth, output]

/-- **The tree extractor extracts the salted tree**: for every seed, depth and output that parses
as a tree output `o`, the program run on the seed, the depth and the output, within its budget at
the depth and the output's size, outputs the tree extracted from `o` under the seed
(`saltedTree`). -/
def TreeExtractor.Extracts (T : TreeExtractor) : Prop :=
  ∀ (seed : Digest) (depth : ℕ) (output : MachineValue) (o : TreeOutput),
    decodeValue output = some o →
    let run := T.program.outputWithinBudget (T.budget depth output.size)
      (treeExtractorInput seed depth output)
    run.bind decodeTree = some (saltedTree G seed depth o)

/-! ## The reduction -/

/-- **The reduction's entry**, on a salt and its seed (position `0`), with the adversary's program
at index `1`, the extractor's at `extractorIndex` and the writer's at `writerIndex`: the adversary's
output, then the extractor's on the seed (field `1` of the input), the depth and that output, then
the writer's on the two. -/
def reductionEntry (depth extractorIndex writerIndex : ℕ) : Term :=
  .letIn (.call 1 [.position 0])
    (.letIn (.call extractorIndex
        [.constructor 0 [.field 1 (.position 1), .literal (.nat depth), .position 0]])
      (.call writerIndex [.position 1, .position 0]))

/-- **The reduction program** for an adversary program `A`, a tree extractor program and a depth:
the entry at index `0`, then `A`, the extractor and the records writer, each shifted to its
place. It runs `A` on the salt and its seed, runs the extractor on the seed, the depth and `A`'s
output, and writes the records of the tree. -/
def reductionProgram (A extractor : MachineProgram) (depth : ℕ) : MachineProgram :=
  let extractorIndex := 1 + A.toList.length
  let writerIndex := extractorIndex + extractor.toList.length
  #[reductionEntry depth extractorIndex writerIndex] ++ A.shift 1 ++
    extractor.shift extractorIndex ++ recordsWriter.shift writerIndex

/-- **The most the extractor's budget is on the adversary's outputs**, over the salts: at the depth
and the size of `A`'s output within its budget; `0` at a salt without output. -/
noncomputable def extractorBudgetOn (A : MachineProgram) (T : TreeExtractor) (depth budget : ℕ) :
    ℕ :=
  Finset.univ.sup fun salt : Salt ↦
    ((A.outputWithinBudget budget (encodeValue (saltInput G salt))).map fun output ↦
      T.budget depth output.size).getD 0

/-- **The reduction's budget**: the adversary's budget, the most the extractor's budget is on the
adversary's outputs, the writer's budget, and `16` for the entry. -/
noncomputable def reductionBudget (A : MachineProgram) (T : TreeExtractor) (depth budget : ℕ) : ℕ :=
  budget + extractorBudgetOn G A T depth budget + writerBudget depth + 16

/-! ## The bounds -/

/-- **The advice term** at `S` bits of advice and `e` evaluations:
`(24(S+512)e + 6)·2^-256 + (24(S+512) + 16)e²·2^-512`, the price of the transfer from preset edges
to `S` bits of advice. -/
noncomputable def adviceBound (S : ℕ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  (24 * (S + 512) * e + 6) * 2⁻¹ ^ 256 + (24 * (S + 512) + 16) * e ^ 2 * 2⁻¹ ^ 512

/-- **The collision bound**: `e²·2^-256 + 2e²·2^-508` and the advice term. -/
noncomputable def collisionBound (S : ℕ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  e ^ 2 * 2⁻¹ ^ 256 + 2 * e ^ 2 * 2⁻¹ ^ 508 + adviceBound S e

/-- **The seed-link bound**: `(12(S+512) + 2)e²·2^-256` and the advice term. -/
noncomputable def seedLinkBound (S : ℕ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  (12 * (S + 512) + 2) * e ^ 2 * 2⁻¹ ^ 256 + adviceBound S e

/-- **The zero-testing bound** at the density `δ` of a game's bad challenges:
`2eδ + 14e²·2^-256 + 2e²·2^-508` and the advice term. -/
noncomputable def zeroTestBound (δ : ℝ≥0∞) (S : ℕ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  2 * e * δ + 14 * e ^ 2 * 2⁻¹ ^ 256 + 2 * e ^ 2 * 2⁻¹ ^ 508 + adviceBound S e

/-! ## The statements -/

/-- **The tree's records win on a bad event**: for a knowledge-sound salted guest, every salt, depth
and tree output, if the outer verifier accepts the root for the salt, a claim of the root is not
held by the tree extracted under the salt's seed, and awareness is not broken, then the records of
the output and that tree win a local game. -/
def SaltedTreeRecordsWin : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound →
    ∀ (salt : Salt) (depth : ℕ) (o : TreeOutput),
      SaltedRootAccepted G salt o → ¬ ClaimsHeldAt G salt depth o →
      ¬ BreaksAwarenessAt G salt depth o →
      WinsLocalGame G salt (treeRecords o (saltedTree G (seedOfSalt G.program salt) depth o))

/-- **The reduction**: for a knowledge-sound salted guest and a tree extractor that extracts its
tree, every adversary program, depth and budget, the probability over the salt that the root is
accepted, a claim is not held and awareness is not broken is at most the sum of the reduction
program's probabilities, within the reduction's budget, of winning the five local games. -/
def SaltedReduction : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ T : TreeExtractor, T.Extracts G →
    ∀ (A : MachineProgram) (depth budget : ℕ),
      let B := reductionProgram A T.program depth
      let budget' := reductionBudget G A T depth budget
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o] ≤
        Pr[salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsCollision G salt r.collisions] +
          Pr[salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsSeedLink G salt r.seedLinks] +
          Pr[salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsProof G salt r.proofs] +
          Pr[salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsBatching G salt r.batchings] +
          Pr[salt | ∃ r ∈ B.recordsOutput G budget' salt, WinsMembership G salt r.matrices]

/-- **Soundness of salted aggregation**: for a knowledge-sound salted guest and a tree extractor
that extracts its tree, if one Keccak-f evaluation takes `keccakCost` steps of the cost machine and
for every program and budget each local game is won with probability at most its bound at the
program's bit length and at the budget over `keccakCost` plus the most evaluations of checking the
program's records, then for every adversary program, depth and budget the root is accepted, a claim
is not held and awareness is not broken with probability at most
`2e(2^-128 + 2^-177) + 43e²·2^-256 + (12(S+512) + 2)e²·2^-256 + 8e²·2^-508` and five advice terms,
where `S` is the bit length of the reduction program and `e` its budget over `keccakCost` plus the
most evaluations of checking its records. -/
def SaltedAggregationSoundness : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ T : TreeExtractor, T.Extracts G →
    ∀ keccakCost : ℕ,
    (∀ (P : MachineProgram) (budget : ℕ),
      let S := P.bitLength
      let e := (budget : ℝ≥0∞) / keccakCost + checkEvaluations G P budget
      Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsCollision G salt r.collisions] ≤
          collisionBound S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsSeedLink G salt r.seedLinks] ≤
          seedLinkBound S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsProof G salt r.proofs] ≤
          zeroTestBound (roundError G.program) S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsBatching G salt r.batchings] ≤
          zeroTestBound batchingError S e ∧
        Pr[salt | ∃ r ∈ P.recordsOutput G budget salt, WinsMembership G salt r.matrices] ≤
          zeroTestBound membershipError S e) →
    ∀ (A : MachineProgram) (depth budget : ℕ),
      let B := reductionProgram A T.program depth
      let budget' := reductionBudget G A T depth budget
      let S := B.bitLength
      let e := (budget' : ℝ≥0∞) / keccakCost + checkEvaluations G B budget'
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o] ≤
        2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 43 * e ^ 2 * 2⁻¹ ^ 256 +
          (12 * (S + 512) + 2) * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 + 5 * adviceBound S e

end
end Recursion.Salted
