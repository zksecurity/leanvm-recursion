/-
  Recursion.ErasureTree.Setup

  The tree extractor's work once for the tree, compiled.
-/

module

public import Recursion.ErasureTree.Normalize
public import RecursionStatement.Salted.Statement

/-!
# Once for the tree

`setupOf p`: from a prepared output `p`, the root statement and proof, the key's state, the index
of the listed pairs (`indexOf`, leanVM's preimage index) and the root statement's digest
(`Setup`).

`walkFrom decode dec₀ depth s π`: the walk from the root `(s, π)` with its decoding `dec₀` given;
at the root's decoding it is the walk (`walkFrom_eq`).

`treeParts` names the compiled functions the tree extractor's program calls (the setup, the walk
from a decoded root and a statement's digest under the seed), so that one list of bodies holds them
all (`treePartsC.costDeps`).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Extraction.Fast LeanVM.Node Recursion.Salted

public section

attribute [local instance] lexOrd

/-- **What the tree extractor computes once**: the root statement and proof, the key's state, the
index of the listed pairs and the root statement's digest. -/
structure Setup where
  /-- The root statement. -/
  statement : NodeStatement
  /-- The root proof. -/
  proof : Proof
  /-- The key's state. -/
  state : KeccakState
  /-- The index of the listed pairs. -/
  index : SortedMap (List UInt64 × ℕ) Hits
  /-- The root statement's digest. -/
  rootDigest : Digest

cost_enc Setup

/-- **The index of the listed pairs**: leanVM's preimage index. -/
@[expose] def indexOf (pairs : List (Bytes × Digest)) : SortedMap (List UInt64 × ℕ) Hits :=
  preimageIndex pairs

/-- **Once for the tree**, from a prepared output: the root statement and proof, the key's state,
the index of the listed pairs and the root statement's digest. -/
@[expose] def setupOf (p : PreparedOutput) : Setup :=
  ⟨p.1, p.2.1, p.2.2.1, indexOf p.2.2.2.1, p.2.2.2.2⟩

/-- **The walk from a decoded root** `(s, π)`, its decoding `dec₀`, `depth` levels down: the
children's walks from level `1`, each in front of the table the walk before left, then the root
with its decoding. -/
@[expose] def walkFrom (decode : NodeStatement → Proof → Option SeedStatementAndWitness)
    (dec₀ : Option SeedStatementAndWitness) (depth : ℕ) (s : NodeStatement) (π : Proof) :
    List TreeNode :=
  let rest := match depth with
    | 0 => []
    | d' + 1 => match dec₀ with
      | some w => w.witness.children.foldl
          (fun t c ↦ visit decode 1 d' c.statement c.proof t) []
      | none => []
  ⟨0, s, π, dec₀⟩ :: rest

/-- **At the root's decoding, the walk from the decoded root is the walk.** -/
theorem walkFrom_eq (decode : NodeStatement → Proof → Option SeedStatementAndWitness) (depth : ℕ)
    (s : NodeStatement) (π : Proof) :
    walkFrom decode (decode s π) depth s π = walk decode depth s π := by
  rw [walk, visit]
  rfl

/-- The compiled functions the tree extractor's program calls, together. -/
@[expose] def treeParts (p : PreparedOutput)
    (decode : NodeStatement → Proof → Option SeedStatementAndWitness)
    (dec₀ : Option SeedStatementAndWitness) (depth : ℕ) (s : NodeStatement) (π : Proof)
    (seed : Digest) (st : KeccakState) : Setup × List TreeNode × Digest :=
  (setupOf p, walkFrom decode dec₀ depth s π, saltedDigestOf seed st s)

cost_compile indexOfC := indexOf
cost_compile setupOfC := setupOf
cost_compile walkFromC := walkFrom
cost_compile treePartsC := treeParts

end

end Recursion.ErasureTree
