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

* per listed input of a length the inversions read, its entry in leanVM's preimage index, built
  once, per size of the output (`listIndexPrice`).

## The walk with the node table

* a visit of a node without its decoding, the table holding at most `N` entries of statements and
  proofs of size at most `K` together, levels of at most `Ld` limbs (`visitPrice`).
-/

namespace Recursion.ErasureCost

@[expose] public section

/-- **The index of the listed pairs, built once** (`indexOf`), for an output of size `S` and an
index of at most `2^D` pairs: per `128` of the size, a pair's entry in leanVM's preimage index
(leanVM's `preimageStepPrice 512 D W` and `11`, one pair per `130` of the size, a node of `64`
bytes, of size `130`, the smallest input the index enters), and `40`. -/
def listIndexPrice (S D W : ℕ) : ℕ := S * (LeanVM.Cost.preimageStepPrice 512 D W + 11) / 128 + 40

/-- **A visit of the walk without the node's decoding**, the table holding at most `N` entries:
the table's test, `2000` per size of the statement and proof compared and the level's limbs and
`30` an entry; the remaining depth's and the children's levels' limbs and the bookkeeping,
`18·Ld + 460`. -/
def visitPrice (N K Ld : ℕ) : ℕ := N * (2000 * K + Ld + 30) + 18 * Ld + 460

end

end Recursion.ErasureCost
