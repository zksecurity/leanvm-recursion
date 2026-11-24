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

## The walk with the sorted set of the nodes met

* a visit of a node without its decoding, the sorted set holding at most `N` keys of nodes whose
  statements and proofs have size at most `K` together and whose levels have at most `Ld` limbs
  (`visitPrice`).
-/

namespace Recursion.ErasureCost

@[expose] public section

/-- **The index of the listed pairs, built once** (`buildIndex`), for an output of size `S` and an
index of at most `2^D` pairs: per `128` of the size, a pair's share of the index built in one go
(`buildIndexPrice`: its key, the merge sort's `210` a level of `D` levels and the merge of equal
keys' hits; one pair per `130` of the size, a node of `64` bytes, of size `130`, the smallest input
the index enters), and `60`. -/
def listIndexPrice (S D : ℕ) : ℕ := S * (210 * D + 11858) / 128 + 60

/-- **The levels of the sorted set of the walk** holding at most `N` keys: `⌊log₂ N⌋ + 1`, so
that `N < 2^D`. -/
def seenLevels (N : ℕ) : ℕ := Nat.log2 N + 1

/-- **The limbs of the sorted set's positions and weights**, at most `2·2^D` for `D` levels. -/
def seenLimbs (N : ℕ) : ℕ := (seenLevels N + 1) / 64 + 1

/-- **The size of a node's key**, for a statement and a proof of size at most `K` together and a
level of at most `Ld` limbs. -/
def seenKeySize (K Ld : ℕ) : ℕ := 3 * K + Ld

/-- **A visit of the walk without the node's decoding**, the sorted set holding at most `N` keys of
nodes whose statements and proofs have size at most `K` together and whose levels have at most
`Ld` limbs; with `D = seenLevels N`, `L = seenKeySize K Ld` and `W = seenLimbs N`: the node's key,
`220·K`; the lookup, in each of at most `D` levels a binary search of `D + 2` steps of
`40 + 52·L + 9·W`; the node's insertion, amortized, `(52·L + 37)·D + (32 + 2·W)·(D + 1)`; the
remaining depth's and the children's levels' limbs and the bookkeeping, `18·Ld + 600`. -/
def visitPrice (N K Ld : ℕ) : ℕ :=
  220 * K + seenLevels N * (20 + (40 + 52 * seenKeySize K Ld + 9 * seenLimbs N) *
    (seenLevels N + 2)) + (52 * seenKeySize K Ld + 37) * seenLevels N +
    (32 + 2 * seenLimbs N) * (seenLevels N + 1) + 18 * Ld + 600

end

end Recursion.ErasureCost
