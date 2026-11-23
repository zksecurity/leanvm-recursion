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

## The index of the listed pairs

* per listed input of a length the inversions read, its share of the index built in one go, per
  size of the output (`listIndexPrice`).

## The walk with the node table

* a visit of a node without its decoding, the table holding at most `N` entries of statements and
  proofs of size at most `K` together, levels of at most `Ld` limbs (`visitPrice`).
-/

namespace Recursion.ErasureCost

@[expose] public section

/-- **The index of the listed pairs, built once** (`buildIndex`), for an output of size `S` and an
index of at most `2^D` pairs: per `128` of the size, a pair's share of the index built in one go
(`buildIndexPrice`: its key, the merge sort's `240` a level of `D` levels and the merge of equal
keys' hits; one pair per `130` of the size, a node of `64` bytes, of size `130`, the smallest input
the index enters), and `90`. -/
def listIndexPrice (S D : ℕ) : ℕ := S * (240 * D + 11870) / 128 + 90

/-- **A visit of the walk without the node's decoding**, the table holding at most `N` entries:
the table's test, `2000` per size of the statement and proof compared and the level's limbs and
`30` an entry; the remaining depth's and the children's levels' limbs and the bookkeeping,
`18·Ld + 460`. -/
def visitPrice (N K Ld : ℕ) : ℕ := N * (2000 * K + Ld + 30) + 18 * Ld + 460

end

end Recursion.ErasureCost
