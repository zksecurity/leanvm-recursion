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

## The walk

* a step of the walk at a node it enters, without the node's decoding, in a walk of at most `N`
  nodes (`walkStepPrice`).
-/

namespace Recursion.ErasureCost

@[expose] public section

/-- **The index of the listed pairs, built once** (`buildIndex`), for an output of size `S` and an
index of at most `2^D` pairs: per `128` of the size, a pair's share of the index built in one go
(`buildIndexPrice`: its key, the merge sort's `210` a level of `D` levels and the merge of equal
keys' hits; one pair per `130` of the size, a node of `64` bytes, of size `130`, the smallest input
the index enters), and `60`. -/
def listIndexPrice (S D : ℕ) : ℕ := S * (210 * D + 11858) / 128 + 60

/-- **A step of the walk** at a node it enters, without the node's decoding, in a walk of at most
`N` nodes: the node's entry in the list, the pairing of its at most `16` children with their node
counts, and their visits, each a test of the nodes left, of at most the limbs of `N`. -/
def walkStepPrice (N : ℕ) : ℕ := 2000 + 400 * LeanVM.Cost.limbCount N

/-- **The opening inputs of a node**, for a proof whose openings have the accepted shape: at most
`8` phases of `256` openings, each a leaf of at most `64` words and a path of at most `32`
siblings, hashed from the key's state (`36` blocks of `keccakBlockBudget` per opening). -/
def proofInputsNodePrice : ℕ := 2 ^ 36

end

end Recursion.ErasureCost
