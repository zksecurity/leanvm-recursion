/-
  RecursionStatement.ErasureCost

  The prices of the erasure-decoding extractor's parts, in leanVM's cost model.
-/

module

public import RecursionStatement.ErasureDecoder
public import RecursionStatement.Cost
public import LeanVM.Cost.Prices

/-!
# The prices of the erasure extractor's parts

Prices are steps of leanVM's cost machine (`Cost.machineCost`), the same word operations as
`RecursionStatement/Cost.lean`. Each formula below is the bound proved for a compiled function
(`Recursion/ErasureCost/`, pinned in `Recursion/Theorems.lean`); its docstring says what each term
pays for. `N = 2^κ` is the number of present columns of a level, `n = 2^(κ+R)` the size of its
domain `D`.

## The erasure decoder

* the planned transforms of size `2^j` (`planFwdPrice`, `planInvPrice`), which are leanVM's
  `planFwdC_cost` and `planInvC_cost` for a plan of any twiddles, and the plans (`mkPlanPrice`,
  `cosetPlanPrice`);
* the product tree (`mulNodesPrice`, `treeStepPrice`, `treeRootPrice`), the derivative
  (`derivCoeffsPrice`), the domain's constant (`domainDerivPrice`) and the locator
  (`locatorPrice`);
* the decoding of one limb (`decodeLimbPrice`), of a word over `E` (`decodePrice`) and of a level's
  `2^ℓ` lanes (`levelDecodePrice`), with `Y` the price of reading one value of the word.

## The marked inversion

* a lookup in leanVM's preimage index of at most `2^D − 2` pairs (`lookupPrice`);
* the marked leaves of a tree through the index (`markedLeavesPrice`).

## The index of the list

* the digests of the listed inputs and leanVM's preimage index of them, built once
  (`listedIndexPrice`).
-/

namespace Recursion.ErasureCost

open Finset

@[expose] public section

/-! ## The transforms and the plans -/

/-- **A forward transform by a plan of size `2^j`**: `j` stages of `129` per entry and `59`, the
`2^j` entries copied in, and the loop over the stages. -/
def planFwdPrice (j : ℕ) : ℕ := 129 * (2 ^ j * j) + 23 * 2 ^ j + 97 * j + 33

/-- **An inverse transform by a plan of size `2^j`**: `j` stages of `87` per entry and `34`, and the
loop over the stages. -/
def planInvPrice (j : ℕ) : ℕ := 87 * (2 ^ j * j) + 72 * j + 17

/-- **leanVM's plan of size `2^j`** (`mkPlanC_cost`): the twiddles by subset sums, `28` per entry,
and the conversion tables, `O(j³)`. -/
def mkPlanPrice (j : ℕ) : ℕ := 28 * 2 ^ j + 76 * (j * j * j) + 276 * (j * j) + 468 * j + 2934

/-- **The plan over the coset `s + U_κ`** (`cosetPlan`): leanVM's plan of size `2^κ`; at stage
`i < κ` the shift `Ŵ_i(s)` (two subspace polynomials of `2^i` factors and an inverse, `94·2^i +
2885`) added to the stage's `2^(κ−i−1)` twiddles, `27` each. -/
def cosetPlanPrice (κ : ℕ) : ℕ :=
  149 * 2 ^ κ + 76 * (κ * κ * κ) + 276 * (κ * κ) + 3408 * κ + 2973

/-! ## The locator -/

/-- **The product of two nodes of height `j`** (`mulNodes`): the two low parts padded to `2^(j+1)`
entries (`33` each), two forward transforms and one inverse transform of size `2^(j+1)`, and the
`2^(j+1)` pointwise products (`55` each). -/
def mulNodesPrice (j : ℕ) : ℕ :=
  345 * (2 ^ (j + 1) * (j + 1)) + 167 * 2 ^ (j + 1) + 266 * (j + 1) + 159

/-- **Height `j` of the product tree of `2^κ` leaves**: `2^(κ−j−1)` products of nodes of height
`j`, `27` each for the closure and the pairing, leanVM's plan of size `2^(j+1)`, `γ_j` (a subspace
polynomial of `2^j` factors, `47` each) and `43`. -/
def treeStepPrice (κ j : ℕ) : ℕ :=
  (mulNodesPrice j + 27) * 2 ^ (κ - (j + 1)) + mkPlanPrice (j + 1) + 47 * 2 ^ j + 43

/-- **The product tree** (`treeRoot`): its `κ` heights, `11` each for the fold, the leaves
`[x_v]` (`22` each) and the loop. -/
def treeRootPrice (κ : ℕ) : ℕ :=
  (∑ j ∈ range κ, (treeStepPrice κ j + 11)) + 22 * 2 ^ κ + 15 * κ + 23

/-- **The derivative's coefficients** (`derivCoeffs`): the `κ` constants `Ŵ_i'` (each a product of
`i` of the `γ_t` and an inverse, `94·2^i + 89·κ + 2912`), and per coefficient `98` per variable and
`48`. -/
def derivCoeffsPrice (κ : ℕ) : ℕ := (98 * κ + 143) * 2 ^ κ + 89 * (κ * κ) + 2913 * κ + 31

/-- **`c_D = ∏_{0<u<n} x_u`** (`domainDeriv`): `73` per factor and `23`. -/
def domainDerivPrice (n : ℕ) : ℕ := 73 * n + 23

/-- **The locator of `2^κ` present columns** (`locator`), `N = 2^κ`, `n = 2^(κ+R)`: the plans of
`D` and of the coset, the product tree, the derivative's coefficients and their forward transform
on `D`, `Z_T^♭`'s forward transform over the coset; the subspace polynomials `W_κ(x_n)`,
`W_{κ+R}(x_n)` (`47·N`, `47·n`), `c_D`, the `θ_m` (`spanProd`, `94·n + 2929·R + 54·2^R`); the
derivative's values at the present columns, their batched inverses (`104` each, one inversion),
the weights, and the coset's `N` values (`58` each). -/
def locatorPrice (κ R : ℕ) : ℕ :=
  mkPlanPrice (κ + R) + cosetPlanPrice κ + treeRootPrice κ + derivCoeffsPrice κ +
    planFwdPrice (κ + R) + planFwdPrice κ + domainDerivPrice (2 ^ (κ + R)) +
    141 * 2 ^ (κ + R) + 54 * 2 ^ R + 2929 * R + 305 * 2 ^ κ + 89 * κ + 5876

/-! ## The decoding -/

/-- **The decoding of one limb** (`decodeLimbM`), `N = 2^κ`, `n = 2^(κ+R)`, without the reading of
the word's values: the weighted values placed on `D` (`52` per present column, `32` per entry of
`D`), the inverse transform on `D`, the fold with the `θ_m` (`88` per entry of `D`, `53` per
coefficient), the forward and inverse transforms over the coset and the products with the
coset's values (`59` per coefficient). -/
def decodeLimbPrice (κ R : ℕ) : ℕ :=
  planInvPrice (κ + R) + planFwdPrice κ + planInvPrice κ + 120 * 2 ^ (κ + R) + 164 * 2 ^ κ + 83

/-- **The decoding of a word over `E`** (`decodeM`), each value read at most `Y`: three limbs, `5`
per read for the limb's closure, and the `2^κ` coefficients joined (`37` each). -/
def decodePrice (κ R Y : ℕ) : ℕ := 3 * (decodeLimbPrice κ R + (Y + 5) * 2 ^ κ) + 37 * 2 ^ κ + 44

/-- **The decoding of a level's `2^ℓ` lanes** (`levelDecodeM`), each value read at most `Y`: the
locator once, and every lane decoded with it, `6` per read for the lane's closure and `31` per
lane. -/
def levelDecodePrice (κ R ℓ Y : ℕ) : ℕ :=
  locatorPrice κ R + 2 ^ ℓ * (decodePrice κ R (Y + 6) + 31) + 27

/-! ## The marked inversion -/

/-- **A lookup in leanVM's preimage index** of at most `2^D − 2` pairs (`preimageIn`): a binary
search in each of its at most `D` levels, of at most `D + 2` probes of `162 + 9·W` each and `20`,
`W` the limbs of a position, and `42`. -/
def lookupPrice (D W : ℕ) : ℕ := D * (20 + (162 + 9 * W) * (D + 2)) + 42

/-- **The marked inversion of a tree of height `h`** (`markedLeavesIn`), leaves of `w` words, a
lookup at most `L`: per leaf a lookup at the leaf and one at the node above it (`L` each), the
leaf's `w` words read off its bytes (`453` each), the node's two children's digests read off its
bytes and the rest of the node (`30770`), and `1` per level for the copies of the leaves. -/
def markedLeavesPrice (L w h : ℕ) : ℕ := 2 ^ h * (2 * L + 453 * w + 30770 + h)

/-! ## The index of the list -/

/-- **The index of the list, built once** (`listedIndexOf`), `N` listed inputs, `N ≤ 2^D`: per
input the test of its length and, at most `512` bytes, its Keccak-256 digest, four blocks of
`keccakBlockBudget` and `8286` (`listedEvaluationsBudget`), and its entry in leanVM's preimage index
(leanVM's `preimageStepPrice 512 D W` and `11`: its key, a lookup and an amortized insertion);
`15` once. -/
def listedIndexPrice (N D W : ℕ) : ℕ :=
  N * (4 * keccakBlockBudget + 8286 + LeanVM.Cost.preimageStepPrice 512 D W + 11) + 15

end

end Recursion.ErasureCost
