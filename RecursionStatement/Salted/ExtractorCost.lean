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

* the key's state and, per listed input, the test of its length and, at the lengths the inversions
  read, its comparison with the IV input, its keyed digest and its entry in leanVM's preimage index,
  built once, per size of the list (`keyedIndexPrice`).

## The walk with the node table

* a visit of a node without its decoding, the table holding at most `N` entries of statements and
  proofs of size at most `K` together, levels of at most `Ld` limbs (`visitPrice`).
-/

namespace Recursion.ErasureCost

@[expose] public section

/-- **The index of the list under the keyed hash, built once** (`keyedIndexOf`), a list of size `S`
(`MachineValue.size` of its encoding) of at most `2^D` inputs: per `128` of the size, the test of
an input's length and, at the lengths the inversions read, its comparison with the IV input and
its keyed digest from the key's state (`keccakBlockBudget + 26400`: a node of `64` bytes, of size
`130`, the most for its size), and its entry in leanVM's preimage index (leanVM's
`preimageStepPrice 512 D W` and `11`, one entry per `130` of the size); the key's two blocks once
(`2·keccakBlockBudget`) and `22`. -/
def keyedIndexPrice (S D W : ℕ) : ℕ :=
  S * (keccakBlockBudget + 26400) / 128 + S * (LeanVM.Cost.preimageStepPrice 512 D W + 11) / 128 +
    2 * keccakBlockBudget + 22

/-- **A visit of the walk without the node's decoding**, the table holding at most `N` entries:
the table's test, `2000` per size of the statement and proof compared and the level's limbs and
`30` an entry; the remaining depth's and the children's levels' limbs and the bookkeeping,
`18·Ld + 460`. -/
def visitPrice (N K Ld : ℕ) : ℕ := N * (2000 * K + Ld + 30) + 18 * Ld + 460

end

end Recursion.ErasureCost
