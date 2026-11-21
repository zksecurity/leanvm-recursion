/-
  RecursionStatement.Salted.ExtractorCost

  The prices of the salted tree extractor's parts, in leanVM's cost model.
-/

module

public import RecursionStatement.ErasureCost

/-!
# The prices of the salted tree extractor's parts

Prices are steps of leanVM's cost machine (`Cost.machineCost`), as in
`RecursionStatement/ErasureCost.lean`. Each formula is the bound proved for a compiled function
(`Recursion/ErasureTree/`, pinned in `Recursion/Theorems.lean`); its docstring says what each term
pays for.

## The index of the list under the keyed hash

* the key's state and, per listed input, the test of its length, its comparison with the IV input,
  its keyed digest and its entry in leanVM's preimage index, built once (`keyedIndexPrice`).

## The walk with the node table

* a visit of a node, the table holding at most `N` entries of statements and proofs of size at
  most `K` together, levels of at most `Ld` limbs, the node's decoding within `Dc`
  (`visitPrice`).
-/

namespace Recursion.ErasureCost

@[expose] public section

/-- **The index of the list under the keyed hash, built once** (`keyedIndexOf`), `N` listed
inputs, `N ≤ 2^D`: the key's two blocks once (`2·keccakBlockBudget`); per input the test of its
length (`8202`), its comparison with the IV input (`7687`), at most `512` bytes its keyed digest
from the key's state (four blocks of `keccakBlockBudget`) and the list's cells (`65`), and its entry
in leanVM's preimage index (leanVM's `preimageStepPrice 512 D W` and `11`); `19` once. -/
def keyedIndexPrice (N D W : ℕ) : ℕ :=
  N * (4 * keccakBlockBudget + 15954 + LeanVM.Cost.preimageStepPrice 512 D W + 11) +
    2 * keccakBlockBudget + 19

/-- **A visit of the walk**, the table holding at most `N` entries: the table's test, `2000` per
size of the statement and proof compared and the level's limbs and `30` an entry; the node's
decoding `Dc`; the remaining depth's and the children's levels' limbs and the bookkeeping,
`18·Ld + 460`. -/
def visitPrice (N K Ld Dc : ℕ) : ℕ := N * (2000 * K + Ld + 30) + Dc + 18 * Ld + 460

end

end Recursion.ErasureCost
