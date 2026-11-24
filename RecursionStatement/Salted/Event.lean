/-
  RecursionStatement.Salted.Event

  The adversary's output with its size and the record of its calls, the tree extracted from it
  until its nodes are exhausted, and the event the end statement bounds.
-/

module

public import RecursionStatement.Salted.Tree
public import RecursionStatement.Salted.Record
public import RecursionStatement.Aggregation

/-!
# The adversary's output and the event

**The adversary's output** (`AdversaryOutput`) is the root output its output value parses as (a
root statement, a root proof and a DA root, if any), with the size of that value
(`MachineValue.size`) and the record of its calls to the permutation, each query with its answer
(`OracleProgram.recordedRun`). **The program's output** (`P.outputFor G callPrice f salt time`)
is the program run on the salt and its seed under `f`, its calls recorded, if the run takes at most
`time` steps.

**The list of hash inputs** is read off the record (`recordList`,
`RecursionStatement/Salted/Record.lean`); with it the output is a tree output
(`AdversaryOutput.treeOutput`).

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
* `AwareFor`: at every node of the tree, the list read off the record explains every run of the
  verifier that accepts, and holds completely the committed word of every level at which an
  unsupported member or residual passes its query group;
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

/-- **A root output**: the root statement, the root proof and a DA root, if any. -/
structure RootOutput where
  /-- The root statement. -/
  statement : NodeStatement
  /-- The root proof. -/
  proof : Proof
  /-- The DA root. -/
  daRoot : Option Digest

/-- A root output from a value: the constructor `0` with its three parts. -/
instance : Cost.MachineDecoding RootOutput where
  decodeValue
    | .constructor 0 [s, π, r] =>
      do pure ⟨← Cost.decodeValue s, ← Cost.decodeValue π, ← Cost.decodeValue r⟩
    | _ => none

/-- **The adversary's output**: the root output its output value parses as, the size of that value
(`MachineValue.size`: one for each constructor, array and closure, and a number's limbs of `64`
bits), and the record of its calls to the permutation, each query with its answer, the latest
first. -/
structure AdversaryOutput extends RootOutput where
  /-- The size of the output value. -/
  size : ℕ
  /-- The record of the calls to the permutation. -/
  calls : PermutationTranscript

/-- **The tree output** of the adversary's output under `seed`: its root statement, root proof and
DA root, with the list read off the record of its calls (`recordList`). -/
def AdversaryOutput.treeOutput (output : AdversaryOutput) (seed : Digest) : TreeOutput :=
  ⟨output.statement, output.proof, recordList seed output.calls, output.daRoot⟩

variable (G : SaltedGuest)

/-- **A program's output** on a salt against the permutation `f` within `time` steps, a call at
`callPrice` steps: the program run on the salt and its seed under `f`, its calls recorded; if the
run takes at most `time` steps, its result parsed as a root output, with the result's size and the
record. The steps that count toward `time` are the run's: its rounds' prices on leanVM's cost
machine and its calls for the permutation at `callPrice` steps each. -/
noncomputable def OracleProgram.outputFor (P : OracleProgram) (callPrice : ℕ) (f : Permutation)
    (salt : Salt) (time : ℕ) : Option AdversaryOutput := do
  let input := Cost.encodeValue (salt, seedUnder G f salt)
  let (result, steps, calls) ← P.recordedRun callPrice f time input
  guard (steps ≤ time)
  let root : RootOutput ← Cost.decodeValue result
  pure { root with size := result.size, calls }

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
  let seed := seedOfSalt G.program salt
  (extractedTree G seed (output.treeOutput seed)).encard

/-! ## The event -/

/-- **The root is accepted** for a salt: with `seed` the salt's seed, the verifier with a second
public digest, with the IV `seed` and the keyed hash, accepts the root proof for the root
statement's digest under `seed` and `seed`, the statement's deferred claim holds of the guest's
bytecode, and the statement's DA digest is the one the outer verifier expects under `seed` for the
DA root (`SaltedRootAccepted`). -/
def RootAcceptedFor (salt : Salt) (output : AdversaryOutput) : Prop :=
  SaltedRootAccepted G salt (output.treeOutput (seedOfSalt G.program salt))

/-- **The witnesses are extracted** for a salt: the tree extracted under the salt's seed, which
the aggregation extractor outputs, holds the witnesses of the root statement's claims. Every
leanXMSS and every leanSPHINCS claim of the root statement has, at some node, a raw signature that
verifies; and for a DA root `R`, some node's matrix opens the claim the outer verifier derives from
`R` under the seed, and its rows are codewords of leanDA's Reed–Solomon code: the data matrix behind
the root. -/
def WitnessesExtractedFor (salt : Salt) (output : AdversaryOutput) : Prop :=
  let seed := seedOfSalt G.program salt
  let tree := extractedTree G seed (output.treeOutput seed)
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

/-- **The adversary is aware** for a salt: with `list` the list read off the record of its calls
under the salt's seed, at every node of the tree extracted under the seed, for the verifier with a
second public digest at the node's public input under the seed, with the answers under the seed,
the list explains every run that accepts (the verifier accepts the node's proof with the answers
the list explains as well), and at every level at which an unsupported member or residual passes
the query group, the list holds the level's committed word completely. -/
def AwareFor (salt : Salt) (output : AdversaryOutput) : Prop :=
  let seed := seedOfSalt G.program salt
  let answers := keyedAnswers G.program seed
  let list := recordList seed output.calls
  ∀ node ∈ extractedTree G seed (output.treeOutput seed),
    let verifier := SecondDigest.seededSecondDigest G.program (nodeInputAt seed node.statement)
    (Accepted verifier answers keccakPermAnswers node.proof →
        Accepted verifier (listedTable verifier.prog answers list) keccakPermAnswers node.proof) ∧
      ∀ level, QueryPassAt verifier answers keccakPermAnswers list node.proof level →
        WordComplete verifier answers keccakPermAnswers list node.proof level

end
end Recursion.Salted
