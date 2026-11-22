/-
  RecursionStatement.Salted.Tree

  The salted tree: the outer verifier for a salt, the tree extractor at the salted functions, what
  the tree holds of the root's claims, and awareness.
-/

module

public import LeanVM.Salted.Node
public import RecursionStatement.Tree
public import RecursionStatement.Erasure
public import RecursionStatement.SecondDigest.Seeded

/-!
# The salted tree

Fix a salted guest `G` and a salt; `seed` is the salt's seed (`seedOfSalt`).

**The outer verifier** accepts a tree output (`TreeOutput`: a root statement, a proof, a list of
hash inputs and a DA root, if any) for the salt (`SaltedRootAccepted`) when the verifier with a
second public digest (`seededSecondDigest`), with the IV `seed` and the keyed hash, accepts the
proof for the public input of the statement's digest under `seed` and `seed` (`Accepted` at the
answers `keyedAnswers`), the statement's deferred claim holds of the guest's
bytecode, and the statement's DA digest is the one the outer verifier expects under `seed`
(`saltedDaDigestOf`).

**The tree extractor** (`saltedTree G seed depth o`) extracts every node with the erasure-decoding
extractor of that verifier (`extractE`, `RecursionStatement/Extractor.lean`): at a node with
statement `s` and proof `π`, `extractE` on the answers `keyedAnswers G.program seed`, the index of
the list under them (`listIndex`) and Keccak-f[1600]'s answers, for the public input
`nodeInputAt seed s` (`nodeExecutionAt`); the guest's decoder on the execution, within its size
bound and budget (`nodeDecodingAt`); then the children of the decoded witness, down to `depth` levels
(`extractNodes`, with the decoding as a parameter). Its nodes are the repository's `TreeNode`s. It
is a list with repetition: a child proof under a node sixteen times gives sixteen entries.

**A tree's distinct nodes** (`DistinctNodes tree nodes`) are listed by a list with the same members
as the tree and no member twice; a tree has at most `count` distinct nodes
(`AtMostDistinctNodes`) when such a list has at most `count` entries. In a tree extracted under a
seed, a node's decoding is a function of its statement and proof, so two nodes are the same when
their levels, statements and proofs are.

**What the tree holds of the root's claims** (`ClaimsHeldAt`): all of them, with no message in the
definition. Every leanXMSS and leanSPHINCS claim of the root statement has a raw signature that
verifies at some node, or sits in the list of a node at level `depth` (`SignaturesHeld`); and for a
DA root `R`, some node's matrix opens the claim the outer verifier derives from `R` under `seed`,
with rows that are codewords, or the root statement's DA digest sits at a node at level `depth`
(`DaHeldAt`).

**Awareness** (`BreaksAwarenessAt`) is what the extracted tree charges to the prover's knowledge of
its list: at some node of the tree, the run with the answers under `seed` accepts by hashing an
input outside the list (`Unlisted`), or an unsupported member or residual passes the query group of
a level whose committed word the list does not hold completely (`QueryPassIncomplete`,
`RecursionStatement/Erasure.lean`). The same event at a level whose word the list holds completely,
and a group without an opening whose challenges are bad, are charged to Keccak, in the game of a
proof's challenge groups (`WinsProof`, `RecursionStatement/Salted/Games.lean`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

variable (G : SaltedGuest)

/-! ## The outer verifier -/

/-- **The outer verifier accepts a tree output for a salt**: with `seed` the salt's seed, the
verifier with a second public digest, with the IV `seed` and the keyed hash, accepts the proof for
the statement's digest under `seed` and `seed`, the statement's deferred claim holds of the guest's
bytecode, and the statement's DA digest is the one the outer verifier expects under `seed` for the
DA root. -/
def SaltedRootAccepted (salt : Salt) (o : TreeOutput) : Prop :=
  let seed := seedOfSalt G.program salt
  let input := nodeInputAt seed o.statement
  Accepted (SecondDigest.seededSecondDigest G.program input) (keyedAnswers G.program seed)
      keccakPermAnswers o.proof ∧
    o.statement.deferredClaim.HoldsWithShape G.bytecode ∧
    o.statement.claims.daDigest = saltedDaDigestOf seed o.daRoot

/-! ## The tree extractor -/

/-- **A node's execution under `seed`**: the erasure-decoding extractor of the verifier with a
second public digest on the answers under `seed`, the index of the list under them and
Keccak-f[1600]'s answers, for the node's public input under `seed`. -/
def nodeExecutionAt (seed : Digest) (L : List Bytes) (s : NodeStatement) (π : Proof) :
    Option (Execution G.program) :=
  let answers := keyedAnswers G.program seed
  extractE (SecondDigest.seededSecondDigest G.program (nodeInputAt seed s)) answers
    (listIndex answers L) keccakPermAnswers π

/-- **A node's decoding under `seed`**: the guest's decoder on the node's execution, within its
size bound and budget, parsed. -/
def nodeDecodingAt (seed : Digest) (L : List Bytes) (s : NodeStatement) (π : Proof) :
    Option SeedStatementAndWitness :=
  (nodeExecutionAt G seed L s π).bind fun t ↦
    let input := Cost.encodeGuestWitnessDecoderInput G.program t
    (Cost.outputWithin G.decoder G.decoderSizeBound (G.decoderBudget t) input).bind
      Cost.decodeDecoded

/-- **The nodes extracted from the node `(s, π)` at `level`**, `depth` levels down, root first, a
node's decoding given by `decode`: the node, then the nodes under each child of its decoded
witness. -/
def extractNodes (decode : NodeStatement → Proof → Option SeedStatementAndWitness) :
    ℕ → ℕ → NodeStatement → Proof → List TreeNode
  | level, 0, s, π => [⟨level, s, π, decode s π⟩]
  | level, depth + 1, s, π => ⟨level, s, π, decode s π⟩ ::
      match decode s π with
      | some decoding => decoding.witness.children.flatMap fun child ↦
          extractNodes decode (level + 1) depth child.statement child.proof
      | none => []

/-- **The tree extracted under `seed`** from a tree output, down to `depth` levels below the root:
the nodes from its root statement and proof, each decoded under `seed` from the output's list. -/
def saltedTree (seed : Digest) (depth : ℕ) (o : TreeOutput) : List TreeNode :=
  extractNodes (nodeDecodingAt G seed o.list) 0 depth o.statement o.proof

/-! ## Distinct nodes -/

/-- **A list of a tree's distinct nodes**: the tree's members, none twice. -/
def DistinctNodes (tree nodes : List TreeNode) : Prop :=
  nodes.Nodup ∧ ∀ n, n ∈ nodes ↔ n ∈ tree

/-- **A tree has at most `count` distinct nodes**: a list of its distinct nodes has at most `count`
entries. -/
def AtMostDistinctNodes (count : ℕ) (tree : List TreeNode) : Prop :=
  ∃ nodes, DistinctNodes tree nodes ∧ nodes.length ≤ count

/-! ## What the tree holds -/

/-- **What the tree gives of the DA root under `seed`**: for a DA root `R`, some node's matrix opens
the claim the outer verifier derives from `R` under `seed`, and its rows are codewords; or the
statement's DA digest sits at a node at level `depth`. -/
def DaHeldAt (seed : Digest) (depth : ℕ) (daRoot : Option Digest) (s : NodeStatement)
    (nodes : List TreeNode) : Prop :=
  ∀ R, daRoot = some R →
    let claim := derivedDaClaim seed R
    (∃ n ∈ nodes, ∃ decoding, n.decoding = some decoding ∧ ∃ matrix,
        decoding.witness.daMatrix = some (claim, matrix) ∧
        OpensUnder seed R claim.membershipChallenge matrix ∧ RowsAreCodewords matrix) ∨
      ∃ n ∈ nodes, n.level = depth ∧ n.statement.claims.daDigest = s.claims.daDigest

/-- **The tree holds the root's claims** for a salt: in the tree extracted under the salt's seed
down to `depth` levels, every signature claim of the root statement is held (`SignaturesHeld`),
and the DA root is held (`DaHeldAt`). -/
def ClaimsHeldAt (salt : Salt) (depth : ℕ) (o : TreeOutput) : Prop :=
  let seed := seedOfSalt G.program salt
  let tree := saltedTree G seed depth o
  SignaturesHeld depth o.statement tree ∧ DaHeldAt seed depth o.daRoot o.statement tree

/-! ## Awareness -/

/-- **Awareness is broken** for a salt: at some node of the tree extracted under the salt's seed,
the run with the answers under the seed accepts by hashing an input outside the list, or an
unsupported member or residual passes the query group of a level whose committed word the list does
not hold completely.

It differs from awareness for leanVM's list-decoding extractor (`IncompleteQueryEscape`: a group
that opens columns leaves leanVM's doom over a word committed so far that the list leaves
incomplete) in two ways. It asks more: it does not ask the run to be doomed, so on every accepted
proof of the tree the list must hold, of each level's committed word, all columns or enough of them
for the member the later rounds determine to be supported, at least the level's threshold of
columns on which its encoding agrees with the folded word. It asks less where the level's own word
is complete and another committed word is not. -/
def BreaksAwarenessAt (salt : Salt) (depth : ℕ) (o : TreeOutput) : Prop :=
  let seed := seedOfSalt G.program salt
  let answers := keyedAnswers G.program seed
  ∃ n ∈ saltedTree G seed depth o,
    let input := nodeInputAt seed n.statement
    Unlisted (SecondDigest.seededSecondDigest G.program input) answers keccakPermAnswers o.list
        n.proof ∨
      QueryPassIncomplete (SecondDigest.seededSecondDigest G.program input) answers
        keccakPermAnswers o.list n.proof

end
end Recursion.Salted
