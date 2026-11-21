/-
  Recursion.ErasureTree.Setup

  The tree extractor's work once for the tree, compiled.
-/

module

public import Recursion.ErasureTree.Normalize

/-!
# Once for the tree

`setupOf iv seed r`: the root statement and proof of the raw output `r`, normalized, the key's
state under `seed` and the index of the normalized list under the keyed hash, the IV input being
`iv` (`Setup`).

`treeParts` names the compiled functions the tree extractor's program calls (the setup, the walk
and a statement's digest under the seed), so that one list of bodies holds them all
(`treePartsC.costDeps`).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Extraction.Fast LeanVM.Node

public section

attribute [local instance] lexOrd

/-- **What the tree extractor computes once**: the root statement and proof, the key's state and
the index of the list under the keyed hash. -/
structure Setup where
  /-- The root statement. -/
  statement : NodeStatement
  /-- The root proof. -/
  proof : Proof
  /-- The key's state. -/
  state : KeccakState
  /-- The index of the list under the keyed hash. -/
  index : SortedMap (List UInt64 × ℕ) Hits

cost_enc Setup

/-- **Once for the tree**, from the raw output `r`: the root statement and proof normalized, the
key's state under `seed` and the index of the normalized list, the IV input being `iv`. -/
@[expose] def setupOf (iv : Bytes) (seed : Digest) (r : RawOutput) : Setup :=
  ⟨normStatement r.statement, normProof r.proof, keyState seed,
    keyedIndexOf iv seed (normList r.list)⟩

/-- The compiled functions the tree extractor's program calls, together. -/
@[expose] def treeParts (iv : Bytes) (seed : Digest) (r : RawOutput)
    (decode : NodeStatement → Proof → Option SeedStatementAndWitness) (depth : ℕ)
    (s : NodeStatement) (π : Proof) (st : KeccakState) :
    Setup × List TreeNode × Digest :=
  (setupOf iv seed r, walk decode depth s π, saltedDigestOf seed st s)

cost_compile setupOfC := setupOf
cost_compile treePartsC := treeParts

end

end Recursion.ErasureTree
