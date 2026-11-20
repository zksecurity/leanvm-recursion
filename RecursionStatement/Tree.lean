/-
  RecursionStatement.Tree

  The recursion tree: the tree adversary's output, the tree extractor, and what a good tree and an
  accepted root are.
-/

module

public import RecursionStatement.Events
public import Statement.Theorems
public import LeanVM.Cost.GuestDecoding
public import LeanVM.Cost.DecoderSpec
public import LeanVM.Guest.Batch.Children
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import LeanVM.Facts.DaWith
public import LeanDa.ReedSolomon
public import PqDas.Defs

/-!
# The recursion tree

A tree adversary outputs a root statement, a root proof, the list of the Keccak-256 inputs it
computed, and the DA root, if any, the root is to be accepted for (`TreeOutput`). The outer verifier
accepts when leanVM's verifier accepts the proof as a proof of the guest program on the digest of
the statement under the deployed seed, the statement's deferred claim holds, and the statement's DA
digest is the one the outer verifier derives from the DA root (`RootAccepted`): the digest of the
root with its membership challenge, which the outer verifier draws from the root (`daClaimOf`,
leanVM's `membershipChallengeOf`), or the zero digest without a DA root (`daDigestOf`).

**The tree extractor** (`extractTree L depth s π`). At a node with statement `s` and proof `π`,
leanVM's extractor on the list `L` (`nodeExecution`) gives an execution of the guest program; it
reads the node's witness out of that execution with leanVM's compiled guest witness decoder
(`Cost.compiledGuestWitnessDecoder`, a program of leanVM's cost machine), run within its size
bound and budget, whose output leanVM parses into the node's seed, statement and witness
(`nodeDecoding`). The children of the decoded witness, each with its statement and proof, are the
next nodes, down to `depth` levels below the root. The extractor is a computable function of `L`,
`depth`, `s` and `π`: no randomness and no search. Its nodes are listed root first, each with
its level (`TreeNode`).

**A good tree** (`TreeGood`): every node is explained (`Explained`): its decoding is the deployed
seed, the node's statement and a witness that satisfies leanVM's node relation (`NodeRelation`) for
that statement; the witness's children are the node's children in the tree.

**What an accepted root should give** to the application: every signature claim of the root
statement has a raw signature that verifies at some node of the tree, or sits in the claim list of a
node at level `depth`, the frontier (`SignaturesHeld`); and for the DA root `R`, some node's matrix
opens the claim the outer verifier derives from `R`, and the matrix's rows are codewords of leanDA's
Reed–Solomon code (`RowsAreCodewords`), so that `R` is the commitment to a matrix of codewords; or
the digest is passed to the frontier; or the derived claim's digest is the zero digest (`DaHeld`), a
preimage of zero under Keccak-256 that no game charges; it is in the definition because the guest
reads a zero digest as no claim. -/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## The guest program -/

/-- The guest program's bytecode, as the verifier reads it. -/
abbrev guestBytecode : List K := bytecodeWords Guest.guestProgram

/-- The guest program's deployed seed. -/
abbrev guestSeed : Digest := deployedSeed Guest.guestProgram

/-- The public input of a node: its statement's digest under the deployed seed. -/
def nodeInput (s : NodeStatement) : PublicInput :=
  PublicInput.ofDigest (statementDigest guestSeed s)

/-! ## The tree extractor -/

/-- **A node's execution**: leanVM's extractor on Keccak-256's answers at the listed inputs. -/
def nodeExecution (L : List Bytes) (s : NodeStatement) (π : Proof) :
    Option (Execution Guest.guestProgram) :=
  Extraction.extract Guest.guestProgram (nodeInput s) guestBytecode (listedAnswers keccakAnswers L)
    L π

/-- **A node's decoding**: the output of leanVM's compiled guest witness decoder on the node's
execution, within its size bound and budget, parsed. -/
def nodeDecoding (L : List Bytes) (s : NodeStatement) (π : Proof) :
    Option SeedStatementAndWitness :=
  (nodeExecution L s π).bind fun t ↦
    (Cost.outputWithin Cost.compiledGuestWitnessDecoder guestWitnessDecoderSizeBound
      (guestWitnessDecoderBudget t)
      (Cost.encodeGuestWitnessDecoderInput Guest.guestProgram t)).bind Cost.decodeDecoded

/-- A node of the extracted tree: its level, the statement and proof its parent gives it, and its
decoding. -/
structure TreeNode where
  /-- The node's level, the root's `0`. -/
  level : ℕ
  /-- The statement it is a proof of. -/
  statement : NodeStatement
  /-- Its proof. -/
  proof : Proof
  /-- Its decoding. -/
  decoding : Option SeedStatementAndWitness

/-- The nodes extracted from the node `(s, π)` at `level`, `depth` levels down, root first. -/
def treeNodes (L : List Bytes) :
    ℕ → ℕ → NodeStatement → Proof → List TreeNode
  | level, 0, s, π => [⟨level, s, π, nodeDecoding L s π⟩]
  | level, depth + 1, s, π => ⟨level, s, π, nodeDecoding L s π⟩ ::
      match nodeDecoding L s π with
      | some decoding => decoding.witness.children.flatMap fun child ↦
          treeNodes L (level + 1) depth child.statement child.proof
      | none => []

/-- **The tree extractor**: the nodes extracted from the root statement `s` and proof `π`, down to
`depth` levels below the root, reading the list `L`. -/
def extractTree (L : List Bytes) (depth : ℕ) (s : NodeStatement) (π : Proof) : List TreeNode :=
  treeNodes L 0 depth s π

/-! ## Good trees -/

/-- **A node is explained**: its decoding is the deployed seed, its statement and a witness
holding it. -/
def Explained (n : TreeNode) : Prop :=
  ∃ decoding, n.decoding = some decoding ∧ decoding.seed = guestSeed ∧
    decoding.statement = n.statement ∧
    NodeRelation guestBytecode guestSeed n.statement decoding.witness

/-- **The tree is good**: every node is explained. -/
def TreeGood (nodes : List TreeNode) : Prop := ∀ n ∈ nodes, Explained n

/-! ## The accepted root -/

/-- **The DA claim the outer verifier derives from a root**: the root, with the membership
challenge the outer verifier draws from it (leanVM's `membershipChallengeOf`, the sponge seeded
with leanDA's label and the root, squeezed once). -/
def daClaimOf (root : Digest) : DaClaim := ⟨root, Da.membershipChallengeOf root⟩

/-- **The DA digest the outer verifier expects**: the digest of the claim it derives from the DA
root, or the zero digest without one (`verifier::da::digest`). -/
def daDigestOf : Option Digest → Digest
  | none => zeroDigest
  | some root => daClaimDigest (daClaimOf root)

/-- **The outer verifier accepts** the root for the DA root `daRoot`: leanVM's verifier accepts the
proof of the guest program on the statement's digest under the deployed seed, the statement's
deferred claim holds, and the statement's DA digest is the one the outer verifier derives from
`daRoot`. -/
def RootAccepted (s : NodeStatement) (π : Proof) (daRoot : Option Digest) : Prop :=
  Id.run (leanVmVerifier keccakF1600 Guest.guestProgram (nodeInput s) π) = true ∧
    s.deferredClaim.HoldsWithShape guestBytecode ∧ s.claims.daDigest = daDigestOf daRoot

/-! ## The application -/

/-- **A leanXMSS claim has a raw signature in the tree**: one that verifies, at some node. -/
def XmssBacked (nodes : List TreeNode) (claim : LeanXmssClaim) : Prop :=
  ∃ n ∈ nodes, ∃ decoding, n.decoding = some decoding ∧ ∃ signature,
    (claim, signature) ∈ decoding.witness.xmssSignatures ∧
    LeanXmss.verifyWithKeccak claim.1 claim.2 signature = true

/-- **A leanSPHINCS claim has a raw signature in the tree**: one that verifies, at some node. -/
def SphincsBacked (nodes : List TreeNode) (claim : LeanSphincsClaim) : Prop :=
  ∃ n ∈ nodes, ∃ decoding, n.decoding = some decoding ∧ ∃ signature,
    (claim, signature) ∈ decoding.witness.sphincsSignatures ∧
    Sphincs.verifyWithKeccak claim.1 claim.2 signature = true

/-- **The frontier is closed**: every signature claim of a node at level `depth` is a raw
signature's claim at that node. -/
def FrontierClosed (depth : ℕ) (nodes : List TreeNode) : Prop :=
  ∀ n ∈ nodes, n.level = depth → ∃ decoding, n.decoding = some decoding ∧
    (∀ claim ∈ n.statement.claims.xmss, claim ∈ decoding.witness.xmssSignatures.map (·.1)) ∧
    (∀ claim ∈ n.statement.claims.sphincs, claim ∈ decoding.witness.sphincsSignatures.map (·.1))

/-- **What a good tree gives of the root's signature claims**: each has a raw signature in the
tree or sits in a frontier node's list; where the frontier is closed, each has a raw signature. -/
def SignaturesHeld (depth : ℕ) (s : NodeStatement) (nodes : List TreeNode) : Prop :=
  (∀ claim ∈ s.claims.xmss, XmssBacked nodes claim ∨
      ∃ n ∈ nodes, n.level = depth ∧ claim ∈ n.statement.claims.xmss) ∧
    (∀ claim ∈ s.claims.sphincs, SphincsBacked nodes claim ∨
      ∃ n ∈ nodes, n.level = depth ∧ claim ∈ n.statement.claims.sphincs) ∧
    (FrontierClosed depth nodes →
      (∀ claim ∈ s.claims.xmss, XmssBacked nodes claim) ∧
      ∀ claim ∈ s.claims.sphincs, SphincsBacked nodes claim)

/-- **A matrix's rows are codewords** of leanDA's Reed–Solomon code (`LeanDa.rsCode`: the
evaluations of polynomials of degree below `2^14` on the domain of `2^15` points). -/
def RowsAreCodewords (matrix : Da.MatrixWitness) : Prop :=
  ∀ row ∈ matrix.rows, (fun b : Fin (2 ^ 15) ↦ row.getD b 0) ∈ LeanDa.rsCode

/-- **What the tree gives of the DA root** `R`: some node's matrix opens the claim the outer
verifier derives from `R` and its rows are codewords, so that `R` is the commitment to a matrix of
codewords; or the root's digest sits at a frontier node; or the derived claim's digest is the zero
digest. -/
def DaHeld (depth : ℕ) (daRoot : Option Digest) (s : NodeStatement) (nodes : List TreeNode) :
    Prop :=
  ∀ R, daRoot = some R →
    (∃ n ∈ nodes, ∃ decoding, n.decoding = some decoding ∧ ∃ matrix,
        decoding.witness.daMatrix = some (daClaimOf R, matrix) ∧
        Da.MatrixWitness.Opens R (daClaimOf R).membershipChallenge matrix ∧
        RowsAreCodewords matrix) ∨
      (∃ n ∈ nodes, n.level = depth ∧ n.statement.claims.daDigest = s.claims.daDigest) ∨
      daDigestOf (some R) = zeroDigest

/-! ## The tree adversary -/

/-- What a tree adversary outputs: a root statement, a root proof, a list of hash inputs, and the
DA root, if any, the root is to be accepted for. -/
structure TreeOutput where
  /-- The root statement. -/
  statement : NodeStatement
  /-- The root proof. -/
  proof : Proof
  /-- The hash inputs it computed. -/
  list : List Bytes
  /-- The DA root. -/
  daRoot : Option Digest

/-- **The tree extracted from a tree output**, down to `depth` levels below the root. -/
def TreeOutput.tree (depth : ℕ) (o : TreeOutput) : List TreeNode :=
  extractTree o.list depth o.statement o.proof

/-- **A matrix of codewords is leanDA's encoding of a message**: the cells of a matrix whose rows
are codewords form a codeword of leanDA's erasure code, the encoding of one payload per row. -/
def DaMatrixEncodes : Prop :=
  ∀ m : Da.MatrixWitness, RowsAreCodewords m →
    LeanDa.cellsOfRows m.rows ∈ (LeanDa.leanDaErasureCode m.rows.length).code

end
end Recursion
