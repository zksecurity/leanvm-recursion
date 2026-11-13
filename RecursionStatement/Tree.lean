/-
  RecursionStatement.Tree

  The recursion tree: the tree adversary's output, the tree extractor, and what a good tree and an
  accepted root are.
-/

module

public import RecursionStatement.Events
public import Statement.Theorems
public import LeanVM.Cost.GuestDecoding
public import LeanVM.Guest.Batch.Children
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# The recursion tree

A tree adversary outputs a root statement, a root proof and the list of the Keccak-256 inputs it
computed (`TreeOutput`). The outer verifier accepts when leanVM's verifier accepts the proof as a
proof of the guest program on the digest of the statement under the deployed seed, and the
statement's deferred claim holds (`RootAccepted`).

**The tree extractor** (`extractTree D L d s π`). At a node with statement `s` and proof `π`,
leanVM's extractor on the list `L` (`nodeExecution`) gives an execution of the guest program; the
guest witness decoder program `D`, a program of leanVM's cost machine, run on it within its size
bound and budget gives an output, and leanVM's parse of that output gives the node's seed,
statement and witness (`nodeDecoding`). The children of the decoded witness, each with its
statement and proof, are the next nodes, to depth `d`. The extractor is a computable function of
`D`, `L`, `d`, `s` and `π`: no randomness and no search. Its nodes are listed root first, each with
its level (`TreeNode`).

**A good tree** (`TreeGood`): every node is explained (`Explained`): its decoding is the deployed
seed, the node's statement and a witness that satisfies leanVM's node relation (`NodeRelation`) for
that statement; the witness's children are the node's children in the tree.

**What an accepted root should give** to the application: every signature claim of the root
statement has a raw signature that verifies at some node of the tree, or sits in the claim list of
a node at depth `d`, the frontier (`SignaturesHeld`); and if the root's DA digest is the digest of
a DA claim, a node's matrix opens that claim, or the digest is passed to the frontier, or two DA
claims have one digest, or the digest is the zero digest (`DaHeld`). That the opened rows are
codewords needs the outer verifier's derivation of the membership challenge, which is not
modelled.
-/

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

/-- **A node's decoding**: the decoder program's output on the node's execution, within its size
bound and budget, parsed. -/
def nodeDecoding (D : Cost.MachineProgram) (L : List Bytes) (s : NodeStatement) (π : Proof) :
    Option SeedStatementAndWitness :=
  (nodeExecution L s π).bind fun t ↦
    (Cost.outputWithin D guestWitnessDecoderSizeBound (guestWitnessDecoderBudget t)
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
def treeNodes (D : Cost.MachineProgram) (L : List Bytes) :
    ℕ → ℕ → NodeStatement → Proof → List TreeNode
  | level, 0, s, π => [⟨level, s, π, nodeDecoding D L s π⟩]
  | level, depth + 1, s, π => ⟨level, s, π, nodeDecoding D L s π⟩ ::
      match nodeDecoding D L s π with
      | some decoding => decoding.witness.children.flatMap fun child ↦
          treeNodes D L (level + 1) depth child.statement child.proof
      | none => []

/-- **The tree extractor**: the nodes extracted from the root statement `s` and proof `π`, to
depth `d`, reading the list `L`. -/
def extractTree (D : Cost.MachineProgram) (L : List Bytes) (d : ℕ) (s : NodeStatement)
    (π : Proof) : List TreeNode :=
  treeNodes D L 0 d s π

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

/-- **The outer verifier accepts**: leanVM's verifier accepts the proof of the guest program on
the statement's digest under the deployed seed, and the statement's deferred claim holds. -/
def RootAccepted (s : NodeStatement) (π : Proof) : Prop :=
  Id.run (leanVmVerifier keccakF1600 Guest.guestProgram (nodeInput s) π) = true ∧
    s.deferredClaim.HoldsWithShape guestBytecode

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

/-- **The frontier is closed**: every signature claim of a node at depth `d` is a raw signature's
claim at that node. -/
def FrontierClosed (d : ℕ) (nodes : List TreeNode) : Prop :=
  ∀ n ∈ nodes, n.level = d → ∃ decoding, n.decoding = some decoding ∧
    (∀ claim ∈ n.statement.claims.xmss, claim ∈ decoding.witness.xmssSignatures.map (·.1)) ∧
    (∀ claim ∈ n.statement.claims.sphincs, claim ∈ decoding.witness.sphincsSignatures.map (·.1))

/-- **What a good tree gives of the root's signature claims**: each has a raw signature in the
tree or sits in a frontier node's list; where the frontier is closed, each has a raw signature. -/
def SignaturesHeld (d : ℕ) (s : NodeStatement) (nodes : List TreeNode) : Prop :=
  (∀ claim ∈ s.claims.xmss, XmssBacked nodes claim ∨
      ∃ n ∈ nodes, n.level = d ∧ claim ∈ n.statement.claims.xmss) ∧
    (∀ claim ∈ s.claims.sphincs, SphincsBacked nodes claim ∨
      ∃ n ∈ nodes, n.level = d ∧ claim ∈ n.statement.claims.sphincs) ∧
    (FrontierClosed d nodes →
      (∀ claim ∈ s.claims.xmss, XmssBacked nodes claim) ∧
      ∀ claim ∈ s.claims.sphincs, SphincsBacked nodes claim)

/-- **What a good tree gives of the root's DA digest**, if it is the digest of the DA claim `c`:
some node's matrix opens `c`'s root at `c`'s challenge, or the digest sits at a frontier node, or
another DA claim has `c`'s digest, or `c`'s digest is the zero digest. -/
def DaHeld (d : ℕ) (s : NodeStatement) (nodes : List TreeNode) : Prop :=
  ∀ c : DaClaim, s.claims.daDigest = daClaimDigest c →
    (∃ n ∈ nodes, ∃ decoding, n.decoding = some decoding ∧ ∃ matrix,
        decoding.witness.daMatrix = some (c, matrix) ∧
        Da.MatrixWitness.Opens c.daRoot c.membershipChallenge matrix) ∨
      (∃ n ∈ nodes, n.level = d ∧ n.statement.claims.daDigest = s.claims.daDigest) ∨
      (∃ c' : DaClaim, c' ≠ c ∧ daClaimDigest c' = daClaimDigest c) ∨
      daClaimDigest c = zeroDigest

/-! ## The tree adversary -/

/-- What a tree adversary outputs: a root statement, a root proof and a list of hash inputs. -/
structure TreeOutput where
  /-- The root statement. -/
  statement : NodeStatement
  /-- The root proof. -/
  proof : Proof
  /-- The hash inputs it computed. -/
  list : List Bytes

section Bound

variable {Ω : Type} (μ : PMF Ω) (A : Ω → TreeOutput) (D : Cost.MachineProgram) (d : ℕ)

/-- The tree extracted from the adversary's output on the coins `ω`. -/
def treeOf (ω : Ω) : List TreeNode :=
  extractTree D (A ω).list d (A ω).statement (A ω).proof
end Bound

end
end Recursion
