/-
  RecursionStatement.Salted.TreeProgram

  The salted tree extractor as one program: what it rests on, a node extractor and the guest
  decoder's bounds, and its budget.
-/

module

public import RecursionStatement.Salted.Statement
public import RecursionStatement.Salted.ExtractorCost
public import LeanVM.Protocol.Extraction.Fast.Lookup

/-!
# The salted tree extractor as one program

The tree extractor program of `Recursion/ErasureTree/` computes, for a seed, a depth and an
adversary's output, the distinct nodes of the salted tree (`saltedTree`). Once for the tree it
normalizes the output, computes the key's state and the index of the list under the keyed hash;
then it walks the tree with a table of the nodes met so far. At a node it computes the statement's
digest under the seed, runs a **node extractor** on the seed, the digest, the index and the proof,
and, on the execution it returns, the guest's decoder.

**The node extractor** (`NodeExtractor`) is a program of the cost machine with a price. It extracts
for a salted guest `G` (`NodeExtractor.Extracts`) when, on the seed, a statement digest `d`, an
index `idx` of a list `L` under the seed's answers (`IsListIndex`: leanVM's preimage index of at
most `2^D − 2` pairs of inputs below `2^64` bytes that answers as the list's index at the lengths a
Merkle inversion of the verifier reads, `64`, `384` and `512` bytes) and a proof `π`, it outputs the erasure-decoding extractor's execution of
the verifier with a second public digest at the public input `(d, seed)` (`nodeExtractionAt`),
within `price D` at the proof's size; and within `acceptedPrice D`, on a proof of size at most
`acceptedSize`, when the deferring verifier with a second public digest accepts the proof under
the keyed hash.

**The guest decoder's bounds** (`SaltedGuest.DecodesWithin G B C`): on every valid execution for a
public input of two digests (every execution a node's extraction returns is one, of at most
`extractedStepCap = 2^30` steps), the decoder's budget is at most `B` where the execution has at
most `extractedStepCap` steps, and the decoding's statement and its children's statements have at
most `C` signature claims each.

**The guest's correctness** (`SaltedGuest.Correct`): knowledge sound, and on every valid
execution of at most `extractedStepCap` steps its decoder within `decoderBound = 2^52` steps, on
every valid execution its decoded statements and decoded children of at most `2^20` signature
claims, its batching hints of at most `log₂ |bytecode|` rounds, and its decoder program of at most
`2^64` bits.

**The budget** (`saltedTreeBudget G X B C depth nodes size`), for a tree of at most `nodes`
distinct nodes, the depth `depth` and an output of size `size`: once for the tree the
normalization, the key's state and the index of the list (`keyedIndexPrice`, at the index's levels
`indexLevels size`); then the walk. A node enters the table after its children's subtrees, so the
table holds only nodes below the root while it is searched, of statements and proofs of size at
most a child's (`childKeySize`). A visit costs the table's test and the bookkeeping
(`visitPrice`); the root's decoding (`rootDecodingPrice`: the statement's digest, the node
extractor at the output's size, the decoder's bound `B`) is paid once, and every other node entered
pays its decoding (`childDecodingPrice`: the node extractor's accepted price) and `16` visits of its
children.

**The end statement** (`SaltedAggregationSoundnessOfNodeExtractor`): `SaltedAggregationSoundness`
with the tree extractor this program is, so without a hypothesis on a tree extractor. For a
knowledge-sound salted guest whose decoder decodes within `B` and `C` and a node extractor that
extracts for it there is a program of the cost machine at which, under the hypothesis on Keccak,
the bad event's probability is at most the bound, at the reduction's budget with the salted tree
extractor's budget formula (`saltedReductionBudget`) and at the bits the reduction adds with that
program.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Cost LeanVM.Extraction
open LeanVM.Extraction.Fast Recursion.ErasureCost
open scoped ENNReal

@[expose] public section

attribute [local instance] lexOrd

variable (G : SaltedGuest)

/-! ## The node extractor -/

/-- **A node's extraction under `seed` at the statement digest `d`**: the erasure-decoding
extractor of the verifier with a second public digest at the public input `(d, seed)`, on the
answers under `seed`, the index of the list `L` under them and Keccak-f[1600]'s answers. At a
statement's digest under `seed` it is the node's execution (`nodeExecutionAt`). -/
def nodeExtractionAt (seed d : Digest) (L : List Bytes) (π : Proof) : Option (Execution G.program) :=
  let answers := keyedAnswers G.program seed
  extractE (SecondDigest.seededSecondDigest G.program
      ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩) answers (listIndex answers L)
    keccakPermAnswers π

/-- **An index of the list `L` under the answers `H`** with `D` levels: leanVM's preimage index
of at most `2^D − 2` pairs of inputs below `2^64` bytes that answers as the list's index at the
lengths a Merkle inversion of the verifier reads, a node's `64` bytes and a leaf's `384` or `512`. -/
def IsListIndex (H : Bytes → Option Digest) (L : List Bytes) (D : ℕ)
    (idx : SortedMap (List UInt64 × ℕ) Hits) : Prop :=
  ∃ pairs : List (Bytes × Digest), idx = preimageIndex pairs ∧ pairs.length + 2 ≤ 2 ^ D ∧
    (∀ p ∈ pairs, p.1.length < 2 ^ 64) ∧
    ∀ d len, (len = 64 ∨ len = 384 ∨ len = 512) → preimageIn idx d len = listIndex H L d len

/-- **The node extractor's input**: the seed, the statement digest, the index and the proof. -/
def nodeExtractorInput (seed d : Digest) (idx : SortedMap (List UInt64 × ℕ) Hits) (π : Proof) :
    MachineValue :=
  .constructor 0 [encodeValue seed, encodeValue d, encodeValue idx, encodeValue π]

/-- **A node extractor**: a program of the cost machine, its price at an index of `D` levels and a
proof's size, growing with both, and its price and the bound on the proof's size where the
deferring verifier accepts the proof. -/
structure NodeExtractor where
  /-- The program. -/
  program : MachineProgram
  /-- Its price at an index of `D` levels and a proof of a size. -/
  price : ℕ → ℕ → ℕ
  /-- The price grows with the levels and the proof's size. -/
  price_mono : Monotone fun p : ℕ × ℕ ↦ price p.1 p.2
  /-- Its price at an index of `D` levels on a proof the deferring verifier accepts. -/
  acceptedPrice : ℕ → ℕ
  /-- The accepted price grows with the levels. -/
  acceptedPrice_mono : Monotone acceptedPrice
  /-- The size of a proof the deferring verifier accepts. -/
  acceptedSize : ℕ

/-- **The node extractor extracts for the salted guest `G`**: on the seed, a statement digest `d`,
an index of a list `L` under the seed's answers with `D` levels and a proof `π`, it outputs a node's
extraction under the seed at `d` within its price at `D` and the proof's size; and where the
deferring verifier with a second public digest, with the IV `seed` and the keyed hash, accepts `π`
for `(d, seed)`, within its accepted price at `D`, the proof's size being at most `acceptedSize`. -/
def NodeExtractor.Extracts (X : NodeExtractor) : Prop :=
  ∀ (seed d : Digest) (L : List Bytes) (D : ℕ) (idx : SortedMap (List UInt64 × ℕ) Hits)
    (π : Proof), IsListIndex (keyedAnswers G.program seed) L D idx →
    X.program.outputWithinBudget (X.price D (encodeValue π).size)
        (nodeExtractorInput seed d idx π) = some (encodeValue (nodeExtractionAt G seed d L π)) ∧
      ∀ claim : BytecodeClaim,
        Id.run (SecondDigest.verifyDeferredWithHash₂ (m := Id) keccakF1600 (keyedHash seed)
          G.bytecode seed d seed claim π) = true →
        X.program.outputWithinBudget (X.acceptedPrice D) (nodeExtractorInput seed d idx π) =
            some (encodeValue (nodeExtractionAt G seed d L π)) ∧
          (encodeValue π).size ≤ X.acceptedSize

/-! ## The guest decoder's bounds -/

/-- **The step cap of an extracted execution**: every execution the erasure-decoding extractor
returns takes at most `2^30` steps. The extractor's halting search stops within the step cap of the
layout the verifier admits, which counts the rows of the opcode tables, the memory's words and the
bytecode's slots, at most the stack's `2^30` cells. -/
def extractedStepCap : ℕ := 2 ^ 30

/-- **The guest decoder's step bound** on the executions the extractor returns: `2^52`. -/
def decoderBound : ℕ := 2 ^ 52

/-- **The guest's decoder decodes within `B` and `C`**: on every valid execution of the guest for
a public input of two digests (`ValidExecution₂`, the executions knowledge soundness speaks of), the
decoder's budget is at most `B` where the execution takes at most `extractedStepCap` steps, and the
statement of a decoding the decoder outputs there and the statement of each of its children have at
most `C` signature claims. -/
def SaltedGuest.DecodesWithin (B C : ℕ) : Prop :=
  ∀ (input : SecondDigest.PublicInput₂) (execution : Execution G.program),
    SecondDigest.ValidExecution₂ G.program input execution →
    (execution.stepCount ≤ extractedStepCap → G.decoderBudget execution ≤ B) ∧
      ∀ dec : SeedStatementAndWitness,
        Cost.outputWithin G.decoder G.decoderSizeBound (G.decoderBudget execution)
            (Cost.encodeGuestWitnessDecoderInput G.program execution) = some (encodeValue dec) →
          dec.statement.claims.xmss.length + dec.statement.claims.sphincs.length ≤ C ∧
            ∀ child ∈ dec.witness.children,
              child.statement.claims.xmss.length + child.statement.claims.sphincs.length ≤ C

/-- **The decoder's batching hints have at most `log₂ |bytecode|` rounds**: on every valid execution
of the guest for a public input of two digests, the batching hints of a decoding the decoder outputs
have at most `log₂ |bytecode|` sumcheck messages. The node relation fixes the count for a node with
children; for a node without children it leaves the hints free. -/
def SaltedGuest.HintsWithinRounds : Prop :=
  ∀ (input : SecondDigest.PublicInput₂) (execution : Execution G.program),
    SecondDigest.ValidExecution₂ G.program input execution → ∀ dec : SeedStatementAndWitness,
      Cost.outputWithin G.decoder G.decoderSizeBound (G.decoderBudget execution)
          (Cost.encodeGuestWitnessDecoderInput G.program execution) = some (encodeValue dec) →
        dec.witness.batchingHints.sumcheckMessages.length ≤ Nat.log2 G.bytecode.length

/-- **The salted guest is correct**: it is knowledge sound (`SaltedGuest.KnowledgeSound`: on every
valid execution its decoder outputs a decoding that explains the public input); on every valid
execution of at most `extractedStepCap` steps its decoder runs within `decoderBound` steps, a
decoding's statement and its children's statements have at most `2^20` signature claims each
(`SaltedGuest.DecodesWithin`), its batching hints have at most `log₂ |bytecode|` rounds
(`SaltedGuest.HintsWithinRounds`), and its decoder program has at most `2^64` bits. The rest of
what the end statement needs of a decoding follows from the node relation: at most `16` children,
whose proofs the verifier accepts, and a matrix of `1` to `1024` rows of `2^logM` entries. -/
structure SaltedGuest.Correct : Prop where
  /-- The guest is knowledge sound. -/
  knowledgeSound : G.KnowledgeSound
  /-- Its decoder runs within `decoderBound` steps on an execution of at most `extractedStepCap`
  steps, and a decoded statement and a decoded child have at most `2^20` claims. -/
  decodesWithin : G.DecodesWithin decoderBound (2 ^ 20)
  /-- Its decoder's batching hints have at most `log₂ |bytecode|` rounds. -/
  hintsWithinRounds : G.HintsWithinRounds
  /-- Its decoder program has at most `2^64` bits. -/
  decoderBits : G.decoder.bits ≤ 2 ^ 64

/-! ## The budget -/

/-- **The levels of the index** of the list of an output of size `size`: `⌊log₂(size + 2)⌋ + 1`, so
that the list's at most `size` inputs and two more fit in `2^D`. -/
def indexLevels (size : ℕ) : ℕ := Nat.log2 (size + 2) + 1

/-- **The limbs of a position** in a sorted map of `D` levels: `⌊(D + 1)/64⌋ + 1`. -/
def indexLimbs (D : ℕ) : ℕ := (D + 1) / 64 + 1

/-- **The size of a child's statement and proof**: a statement of at most `C` signature claims and
a point of `log₂ |bytecode|` coordinates (`11` a claim, `5` a coordinate and `15`), and a proof
the deferring verifier accepts. -/
def childKeySize (X : NodeExtractor) (C : ℕ) : ℕ :=
  11 * C + 5 * Nat.log2 G.bytecode.length + 15 + X.acceptedSize

/-- **The root's decoding**: the statement's digest under the seed (a claim's encoding has size at
least `6` and a cell's `5` in the list, so at most `size/6` claims and `size/5 + 1` cells), the node
extractor at the output's size, the guest decoder's bound `B`, and `43`. -/
def rootDecodingPrice (X : NodeExtractor) (B size : ℕ) : ℕ :=
  statementDigestBudget (size / 6) (size / 5 + 1) + X.price (indexLevels size) size + B + 43

/-- **A child's decoding**: the statement's digest under the seed (at most `C` claims and
`log₂ |bytecode| + 1` cells), the node extractor on an accepted proof, the guest decoder's bound
`B`, and `43`. -/
def childDecodingPrice (X : NodeExtractor) (B C size : ℕ) : ℕ :=
  statementDigestBudget C (Nat.log2 G.bytecode.length + 1) + X.acceptedPrice (indexLevels size) +
    B + 43

/-- **The salted tree extractor's budget** at the depth `depth`, for a tree of at most `nodes`
distinct nodes, on an output of size `size`: the normalization (`250` per size), the key's state,
the index of the list and `19` once; the walk: the root's decoding, a visit's table test and
bookkeeping (`visitPrice`, a table of at most `nodes` entries of children's statements and proofs,
levels of at most the depth's limbs) `17` times and, for each of at most `nodes` nodes entered, its
decoding and `16` visits; and `108` for the entry and the walk's own steps. -/
def saltedTreeBudget (X : NodeExtractor) (B C depth nodes size : ℕ) : ℕ :=
  250 * size + 2 * keccakBlockBudget +
    keyedIndexPrice size (indexLevels size) (indexLimbs (indexLevels size)) + 19 +
    rootDecodingPrice X B size + 17 * visitPrice nodes (childKeySize G X C) (limbCount depth) +
    (16 * visitPrice nodes (childKeySize G X C) (limbCount depth) +
      childDecodingPrice G X B C size) * nodes + 108

/-! ## The end statement -/

/-- **The most the salted tree extractor's budget is on the adversary's outputs**, over the salts:
at the depth, `nodes` and the size of `A`'s output within its budget; `0` at a salt without
output. -/
noncomputable def saltedExtractorBudgetOn (X : NodeExtractor) (B C : ℕ) (A : MachineProgram)
    (depth nodes budget : ℕ) : ℕ :=
  Finset.univ.sup fun salt : Salt ↦
    ((A.outputWithinBudget budget (encodeValue (saltInput G salt))).map fun output ↦
      saltedTreeBudget G X B C depth nodes output.size).getD 0

/-- **The reduction's budget with the salted tree extractor**, at the depth, for trees of at most
`nodes` distinct nodes: the adversary's budget, the most the salted tree extractor's budget is on
the adversary's outputs, the writer's budget at `nodes`, and `16` for the entry. -/
noncomputable def saltedReductionBudget (X : NodeExtractor) (B C : ℕ) (A : MachineProgram)
    (depth nodes budget : ℕ) : ℕ :=
  budget + saltedExtractorBudgetOn G X B C A depth nodes budget + writerBudget nodes + 16

/-- **Soundness of salted aggregation with the salted tree extractor program**: for a
knowledge-sound salted guest whose decoder decodes within `B` and `C` and a node extractor that
extracts for it, there is a program of the cost machine such that, if one Keccak-f evaluation takes
`keccakCost` steps and for every program and budget each local game is won with probability at
most its bound, then for every adversary program, depth, number of nodes and budget the root is
accepted, a claim is not held, awareness is not broken and the tree has at most that many distinct
nodes with probability at most `2e(2^-128 + 2^-177) + 44e²·2^-256 + 8e²·2^-508` and four advice
terms, where `S` is the adversary's bit length and the bits the reduction with that program adds,
and `e` the reduction's budget with the salted tree extractor's budget formula
(`saltedReductionBudget`) over `keccakCost` plus the most evaluations of checking the reduction
program's records. -/
def SaltedAggregationSoundnessOfNodeExtractor : Prop :=
  ∀ G : SaltedGuest, G.KnowledgeSound → ∀ B C : ℕ, G.DecodesWithin B C →
    ∀ X : NodeExtractor, X.Extracts G → ∃ extractor : MachineProgram,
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
      let P := reductionProgram A extractor depth
      let budget' := saltedReductionBudget G X B C A depth nodes budget
      let S := A.bits + reductionBits extractor depth
      let e := (budget' : ℝ≥0∞) / keccakCost + checkEvaluations G P budget'
      Pr[salt | ∃ o ∈ A.treeOutput budget (saltInput G salt), SaltedRootAccepted G salt o ∧
          ¬ ClaimsHeldAt G salt depth o ∧ ¬ BreaksAwarenessAt G salt depth o ∧
          AtMostDistinctNodes nodes (saltedTree G (seedOfSalt G.program salt) depth o)] ≤
        2 * e * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) + 44 * e ^ 2 * 2⁻¹ ^ 256 + 8 * e ^ 2 * 2⁻¹ ^ 508 +
          4 * adviceBound S e

end
end Recursion.Salted
