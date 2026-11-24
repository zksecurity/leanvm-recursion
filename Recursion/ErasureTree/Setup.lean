/-
  Recursion.ErasureTree.Setup

  The tree extractor's work once for the tree, compiled.
-/

module

public import Recursion.ErasureTree.Normalize
public import RecursionStatement.Salted.Statement
public import Recursion.ErasureTree.Seen

/-!
# Once for the tree

`setupOf p`: from a prepared output `p`, the root statement and proof, the key's state, the index
of the listed pairs built in one go (`buildIndex`) and the root statement's digest (`Setup`).

`treeParts` names the compiled functions the tree extractor's program calls (the setup, the walk
from a decoded root with the sorted set of the nodes met, `walkFromIn`, and a statement's digest
under the seed), so that one list of bodies holds them all (`treePartsC.costDeps`).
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

/-- **Once for the tree**, from a prepared output: the root statement and proof, the key's state,
the index of the listed pairs and the root statement's digest. -/
@[expose] def setupOf (p : PreparedOutput) : Setup :=
  ⟨p.1, p.2.1, p.2.2.1, ErasureCost.buildIndex p.2.2.2.1, p.2.2.2.2⟩

/-- The compiled functions the tree extractor's program calls, together. -/
@[expose] def treeParts (p : PreparedOutput)
    (decode : NodeStatement → Proof → Option SeedStatementAndWitness)
    (dec₀ : Option SeedStatementAndWitness) (depth : ℕ) (s : NodeStatement) (π : Proof)
    (seed : Digest) (st : KeccakState) : Setup × List TreeNode × Digest :=
  (setupOf p, walkFromIn decode dec₀ depth s π, saltedDigestOf seed st s)

cost_compile setupOfC := setupOf
cost_compile treePartsC := treeParts

end

end Recursion.ErasureTree
