/-
  RecursionStatement.Salted.Event

  The adversary's output with its size, the tree extracted from it until its nodes are exhausted,
  and the event the end statement bounds.
-/

module

public import RecursionStatement.Salted.Tree
public import RecursionStatement.Aggregation

/-!
# The adversary's output and the event

**The adversary's output** (`AdversaryOutput`) is the tree output its output value parses as (a
root statement, a root proof, the list of hash inputs and a DA root, if any), with the size of that
value (`MachineValue.size`).

**The tree** (`extractedTree G seed o`) is the set of nodes of the tree extracted under `seed`
(`saltedTree`) at some depth: every node reached from the root through the children of decoded
witnesses, with no depth at which extraction stops. **The number of proofs** in it
(`proofCountFor`) is the number of its distinct nodes, a node being a triple of level, statement and
proof (and its decoding, a function of them); it is infinite for an infinite tree.

**The event**, for a salt and the adversary's output, is made of four predicates on the tree
extracted under the salt's seed:

* `RootAcceptedFor`: the outer verifier accepts the root (`SaltedRootAccepted`);
* `WitnessesExtractedFor`: the extracted tree holds the witnesses of the root statement's claims:
  every leanXMSS and leanSPHINCS claim has a raw signature in the tree that verifies, and a DA root
  is opened in the tree by a matrix whose rows are codewords;
* `AwareFor`: at every node of the tree, the list explains every run of the verifier that accepts,
  and holds completely the committed word of every level at which an unsupported member or residual
  passes its query group;
* `proofCountFor`: the number of proofs in the tree.

These definitions are for a general salted guest `G`, an argument of each. The end statement's
names, without `For` and without the guest argument, are these definitions at the salted guest
(`RecursionStatement/AggregationSoundness.lean`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

/-! ## The adversary's output -/

/-- **The adversary's output**: the tree output its output value parses as, and the size of that
value (`MachineValue.size`: one for each constructor, array and closure, and a number's limbs of
`64` bits). -/
structure AdversaryOutput extends TreeOutput where
  /-- The size of the output value. -/
  size : ℕ

/-- **The adversary's output from an output value**: the value parsed as a tree output, with the
value's size. -/
instance : Cost.MachineDecoding AdversaryOutput where
  decodeValue value :=
    let tree : Option TreeOutput := Cost.decodeValue value
    tree.map fun o ↦ { o with size := value.size }

variable (G : SaltedGuest)

/-! ## The tree -/

/-- **The tree extracted under `seed`** from a tree output, until its nodes are exhausted: the nodes
of the tree extracted at some depth (`saltedTree`). -/
def extractedTree (seed : Digest) (o : TreeOutput) : Set TreeNode :=
  {node | ∃ depth, node ∈ saltedTree G seed depth o}

/-- **The number of proofs in the tree** extracted under the salt's seed from the adversary's
output: the number of its distinct nodes, infinite for an infinite tree. A node is a triple of
level, statement and proof with its decoding, so a child proof that occurs under a node sixteen
times is one node. -/
noncomputable def proofCountFor (salt : Salt) (output : AdversaryOutput) : ℕ∞ :=
  (extractedTree G (seedOfSalt G.program salt) output.toTreeOutput).encard

/-! ## The event -/

/-- **The root is accepted** for a salt: with `seed` the salt's seed, the verifier with a second
public digest, with the IV `seed` and the keyed hash, accepts the root proof for the root
statement's digest under `seed` and `seed`, the statement's deferred claim holds of the guest's
bytecode, and the statement's DA digest is the one the outer verifier expects under `seed` for the
DA root (`SaltedRootAccepted`). -/
def RootAcceptedFor (salt : Salt) (output : AdversaryOutput) : Prop :=
  SaltedRootAccepted G salt output.toTreeOutput

/-- **The witnesses are extracted** for a salt: the tree extracted under the salt's seed, which
the aggregation extractor outputs, holds the witnesses of the root statement's claims. Every
leanXMSS and every leanSPHINCS claim of the root statement has, at some node, a raw signature that
verifies; and for a DA root `R`, some node's matrix opens the claim the outer verifier derives from
`R` under the seed, and its rows are codewords of leanDA's Reed–Solomon code: the data matrix behind
the root. -/
def WitnessesExtractedFor (salt : Salt) (output : AdversaryOutput) : Prop :=
  let seed := seedOfSalt G.program salt
  let tree := extractedTree G seed output.toTreeOutput
  (∀ claim ∈ output.statement.claims.xmss, ∃ node ∈ tree, ∃ decoding,
      node.decoding = some decoding ∧ ∃ signature,
        (claim, signature) ∈ decoding.witness.xmssSignatures ∧
        LeanXmss.verifyWithKeccak claim.1 claim.2 signature = true) ∧
    (∀ claim ∈ output.statement.claims.sphincs, ∃ node ∈ tree, ∃ decoding,
      node.decoding = some decoding ∧ ∃ signature,
        (claim, signature) ∈ decoding.witness.sphincsSignatures ∧
        Sphincs.verifyWithKeccak claim.1 claim.2 signature = true) ∧
    ∀ root, output.daRoot = some root →
      let claim := derivedDaClaim seed root
      ∃ node ∈ tree, ∃ decoding, node.decoding = some decoding ∧ ∃ matrix,
        decoding.witness.daMatrix = some (claim, matrix) ∧
        OpensUnder seed root claim.membershipChallenge matrix ∧ RowsAreCodewords matrix

/-- **The adversary is aware** for a salt: at every node of the tree extracted under the salt's
seed, for the verifier with a second public digest at the node's public input under the seed, with
the answers under the seed, the list explains every run that accepts (the verifier accepts the
node's proof with the answers the list explains as well), and at every level at which an
unsupported member or residual passes the query group, the list holds the level's committed word
completely. -/
def AwareFor (salt : Salt) (output : AdversaryOutput) : Prop :=
  let seed := seedOfSalt G.program salt
  let answers := keyedAnswers G.program seed
  ∀ node ∈ extractedTree G seed output.toTreeOutput,
    let verifier := SecondDigest.seededSecondDigest G.program (nodeInputAt seed node.statement)
    (Accepted verifier answers keccakPermAnswers node.proof →
        Accepted verifier (listedTable verifier.prog answers output.list) keccakPermAnswers
          node.proof) ∧
      ∀ level, QueryPassAt verifier answers keccakPermAnswers output.list node.proof level →
        WordComplete verifier answers keccakPermAnswers output.list node.proof level

end
end Recursion.Salted
