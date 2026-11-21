/-
  RecursionStatement.Tree

  The tree adversary's output, the nodes of an extracted tree, and what the nodes hold of a root's
  signature claims.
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
# The tree adversary's output and what a tree holds

A tree adversary outputs a root statement, a root proof, the list of the Keccak-256 inputs it
computed, and the DA root, if any, the root is to be accepted for (`TreeOutput`). A node of an
extracted tree is its level, the statement and proof its parent gives it, and its decoding
(`TreeNode`).

**What the nodes hold of a root's signature claims** (`SignaturesHeld`): every signature claim of
the root statement has a raw signature that verifies at some node (`XmssBacked`, `SphincsBacked`),
or sits in the claim list of a node at level `depth`, the frontier; and where every frontier node
backs its own claims (`FrontierClosed`), every claim has a raw signature. A matrix's rows are
codewords of leanDA's Reed–Solomon code (`RowsAreCodewords`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open scoped ENNReal

@[expose] public section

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

/-! ## What the nodes hold -/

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

end
end Recursion
