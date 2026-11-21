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
most `2^D − 2` pairs of inputs below `2^64` bytes that answers as the list's index at every length
of at most `512` bytes) and a proof `π`, it outputs the erasure-decoding extractor's execution of
the verifier with a second public digest at the public input `(d, seed)` (`nodeExtractionAt`),
within `price D` at the proof's size; and within `acceptedPrice D`, on a proof of size at most
`acceptedSize`, when the deferring verifier with a second public digest accepts the proof under
the keyed hash.

**The guest decoder's bounds** (`SaltedGuest.DecodesWithin G B C`): on every execution of the
guest valid for a public input of two digests, the decoder's budget is at most `B`, and every child
of the decoding it outputs has a statement of at most `C` signature claims.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Cost LeanVM.Extraction
open LeanVM.Extraction.Fast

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
of at most `2^D − 2` pairs of inputs below `2^64` bytes that answers as the list's index at every
length of at most `512` bytes. -/
def IsListIndex (H : Bytes → Option Digest) (L : List Bytes) (D : ℕ)
    (idx : SortedMap (List UInt64 × ℕ) Hits) : Prop :=
  ∃ pairs : List (Bytes × Digest), idx = preimageIndex pairs ∧ pairs.length + 2 ≤ 2 ^ D ∧
    (∀ p ∈ pairs, p.1.length < 2 ^ 64) ∧ ∀ d len, len ≤ 512 → preimageIn idx d len = listIndex H L d len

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

/-- **The guest's decoder decodes within `B` and `C`**: on every execution of the guest valid for
a public input of two digests, the decoder's budget is at most `B`, and every child of a decoding
the decoder outputs there has a statement of at most `C` signature claims. -/
def SaltedGuest.DecodesWithin (B C : ℕ) : Prop :=
  ∀ input (t : Execution G.program), SecondDigest.ValidExecution₂ G.program input t →
    G.decoderBudget t ≤ B ∧ ∀ dec : SeedStatementAndWitness,
      Cost.outputWithin G.decoder G.decoderSizeBound (G.decoderBudget t)
          (Cost.encodeGuestWitnessDecoderInput G.program t) = some (encodeValue dec) →
        ∀ child ∈ dec.witness.children,
          child.statement.claims.xmss.length + child.statement.claims.sphincs.length ≤ C

end
end Recursion.Salted
