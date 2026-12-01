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

The tree extractor program of `Recursion/ErasureTree/` computes, for a seed, a number of nodes
`nodes` and the prepared output of an adversary's output (`preparedOutput`: the root statement, its
node count and the root proof, the key's state, the listed pairs and the root statement's digest),
the first `nodes` nodes of the salted tree (`saltedTree`). Once for the tree it builds the index of
the listed pairs; then it walks the tree root first, each node before the nodes below it, and stops
after `nodes` nodes. At a node it computes the digest under the seed of the statement with the node
count its parent gives it (at the root, the prepared output holds it), runs a **node extractor** on
the seed, the digest, the index and the proof, and, on the execution it returns, the guest's
decoder.

**The node extractor** (`NodeExtractor`) is a program of the cost machine with a price. It extracts
for a salted guest `G` (`NodeExtractor.Extracts`) when, on the seed, a statement digest `d`, an
index `idx` of a list `L` under the seed's answers (`IsListIndex`: a sorted map of one level of at
most `2^D − 2` entries, keyed by a digest's four words and a length below `2^64`, that answers as
the list's index at the lengths a Merkle inversion of the verifier reads, `64`, `384` and `512`
bytes) and a proof `π`, it outputs the erasure-decoding extractor's execution of the verifier with
a second public digest at the public input `(d, seed)` (`nodeExtractionAt`), within `price D` at
the proof's size; and within `acceptedPrice D`, on a proof of size at most
`acceptedSize`, when the deferring verifier with a second public digest accepts the proof under
the keyed hash.

**The guest decoder's bounds** (`SaltedGuest.DecodesWithin G B C`): on every valid execution for a
public input of two digests (every execution a node's extraction returns is one, of at most
`extractedStepCap = 2^30` steps), the decoder's budget is at most `B` where the execution has at
most `extractedStepCap` steps, and the decoding's statement and its children's statements have at
most `C` signature claims each.

**The guest's correctness** (`SaltedGuest.Correct`): knowledge sound, and on every valid
execution of at most `extractedStepCap` steps its decoder within `decoderBound = 2^51` steps, on
every valid execution its decoded statements and decoded children of at most `2^20` signature
claims, its batching hints of at most `log₂ |bytecode|` rounds, and its decoder program of at most
`2^26` bits.

**The budget** (`saltedTreeBudget G X B C nodes size`), for a walk of at most `nodes` nodes on an
output of size `size`: once for the tree the index of the listed pairs (`listIndexPrice`, at the
index's levels `indexLevels size`); then the walk. The root's decoding (`rootDecodingPrice`: the
node extractor at the output's size, the decoder's bound `B`) is paid once, and every other node
the walk enters, at most `nodes − 1` of them, pays its decoding (`childDecodingPrice`: the digest of
its statement with its node count, the node extractor's accepted price, the decoder's bound); every
node entered pays a step of the walk (`walkStepPrice`: the visits of its at most `16`
children).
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
answers under `seed`, the index of the list extended with the proof's opening inputs under them and
Keccak-f[1600]'s answers. At a statement's digest under `seed` it is the node's execution
(`nodeExecutionAt`). -/
def nodeExtractionAt (seed d : Digest) (L : List Bytes) (π : Proof) : Option (Execution G.program) :=
  let answers := keyedAnswers G.program seed
  let list := L ++ proofInputs seed π
  extractE (SecondDigest.seededSecondDigest G.program
      ⟨PublicInput.ofDigest d, PublicInput.ofDigest seed⟩) answers (listIndex answers list)
    keccakPermAnswers π

/-- **An index of the list `L` under the answers `H`** of at most `2^D − 2` entries: a sorted map of
one level, keyed by a digest's four words and a length below `2^64`, whose hits agree with the
list's answered pairs at the lengths a Merkle inversion of the verifier reads, a node's `64` bytes
and a leaf's `384` or `512`. -/
def IsListIndex (H : Bytes → Option Digest) (L : List Bytes) (D : ℕ)
    (idx : SortedMap (List UInt64 × ℕ) Hits) : Prop :=
  idx.levels.length ≤ 1 ∧ (∀ l ∈ idx.levels, l.entries.size + 2 ≤ 2 ^ D) ∧
    (∀ l ∈ idx.levels, ∀ e ∈ l.entries, e.1.1.length = 4 ∧ e.1.2 < 2 ^ 64) ∧
    ∀ (d : Digest) (len : ℕ), (len = 64 ∨ len = 384 ∨ len = 512) →
      idx.getD (d.toList, len) .none = hitsOf (answerPairs H L) (d.toList, len)

/-- **The node extractor's input**: the seed, the statement digest, the index and the proof. -/
def nodeExtractorInput (seed d : Digest) (idx : SortedMap (List UInt64 × ℕ) Hits) (π : Proof) :
    MachineValue :=
  .constructor 0 [encodeValue seed, encodeValue d, encodeValue idx, encodeValue π]

/-- **A node extractor**: a program of the cost machine, its price at an index of at most `2^D` entries and a
proof's size, growing with both, and its price and the bound on the proof's size where the
deferring verifier accepts the proof. -/
structure NodeExtractor where
  /-- The program. -/
  program : MachineProgram
  /-- Its price at an index of at most `2^D` entries and a proof of a size. -/
  price : ℕ → ℕ → ℕ
  /-- The price grows with the levels and the proof's size. -/
  price_mono : Monotone fun p : ℕ × ℕ ↦ price p.1 p.2
  /-- Its price at an index of at most `2^D` entries on a proof the deferring verifier accepts. -/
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

/-- **The guest decoder's step bound** on the executions the extractor returns: `2^51`. -/
def decoderBound : ℕ := 2 ^ 51

/-- **The guest's decoder decodes within `B` and `C`**: on every valid execution of the guest for
a public input of two digests (`ValidExecution₂`, the executions knowledge soundness speaks of), the
decoder's budget is at most `B` where the execution takes at most `extractedStepCap` steps, and the
statement of a decoding the decoder outputs there and the statement of each of its children have at
most `C` signature claims. -/
def SaltedGuest.DecodesWithin (B C : ℕ) : Prop :=
  ∀ (input : SecondDigest.PublicInput₂) (execution : Execution G.program),
    SecondDigest.ValidExecution₂ G.program input execution →
    (execution.stepCount ≤ extractedStepCap → G.decoderBudget execution ≤ B) ∧
      ∀ dec : SaltedDecoding,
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
    SecondDigest.ValidExecution₂ G.program input execution → ∀ dec : SaltedDecoding,
      Cost.outputWithin G.decoder G.decoderSizeBound (G.decoderBudget execution)
          (Cost.encodeGuestWitnessDecoderInput G.program execution) = some (encodeValue dec) →
        dec.witness.batchingHints.sumcheckMessages.length ≤ Nat.log2 G.bytecode.length

/-- **The salted guest is correct**: it is knowledge sound (`SaltedGuest.KnowledgeSound`: on every
valid execution its decoder outputs a decoding that explains the public input); on every valid
execution of at most `extractedStepCap` steps its decoder runs within `decoderBound` steps, a
decoding's statement and its children's statements have at most `2^20` signature claims each
(`SaltedGuest.DecodesWithin`), its batching hints have at most `log₂ |bytecode|` rounds
(`SaltedGuest.HintsWithinRounds`), and its decoder program has at most `2^26` bits. The rest of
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
  /-- Its decoder program has at most `2^26` bits. -/
  decoderBits : G.decoder.bits ≤ 2 ^ 26

/-! ## The budget -/

/-- **The index's `D`** for the list of an output of size `size`: `⌊log₂(size + 2)⌋ + 1`, so that
the list's at most `size` inputs and two more fit in `2^D`. -/
def indexLevels (size : ℕ) : ℕ := Nat.log2 (size + 2) + 1

/-- **The limbs of a position** in a sorted map of at most `2^D` entries: `⌊(D + 1)/64⌋ + 1`. -/
def indexLimbs (D : ℕ) : ℕ := (D + 1) / 64 + 1

/-- **The root's decoding** at the root statement's digest the prepared output holds: the node
extractor at the output's size, the guest decoder's bound `B`, and `43`. -/
def rootDecodingPrice (X : NodeExtractor) (B size : ℕ) : ℕ :=
  X.price (indexLevels size) size + B + 43

/-- **A child's decoding**: the digest under the seed of the statement (at most `C` claims and
`log₂ |bytecode| + 1` cells) with its node count, the node extractor on an accepted proof, the guest
decoder's bound `B`, and `43`. -/
def childDecodingPrice (X : NodeExtractor) (B C size : ℕ) : ℕ :=
  statementDigestBudget C (Nat.log2 G.bytecode.length + 1) + X.acceptedPrice (indexLevels size) +
    B + 43

/-- **The salted tree extractor's budget** for a walk of at most `nodes` nodes, on an output of size
`size`: the index of the listed pairs once; the walk: the root's decoding, for each of at most
`nodes − 1` other nodes entered its decoding, a step for each node entered; the opening inputs of
the at most `nodes` nodes (`proofInputsNodePrice` per node and `20` per unit of size for the root's
shape check); and `200` for the entry, the setup's and the walk's own steps. -/
def saltedTreeBudget (X : NodeExtractor) (B C nodes size : ℕ) : ℕ :=
  listIndexPrice size (indexLevels size) + rootDecodingPrice X B size +
    childDecodingPrice G X B C size * (nodes - 1) + walkStepPrice nodes * nodes +
    proofInputsNodePrice * nodes + 20 * size + 200

end
end Recursion.Salted
