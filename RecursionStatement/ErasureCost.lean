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

* a lookup in an index of one level of at most `2^D − 2` entries (`lookupPrice`);
* the marked leaves of a tree through the index (`markedLeavesPrice`).

## The index of the list

* the digests of the listed inputs and the index of them, built once (`listedIndexPrice`);
* an index of `N` pairs built in one go, sorted by key (`buildIndexPrice`).

## The backward pass

* a level: its columns' lanes (`laneTablePrice`), the folds of a column's lanes
  (`foldLanesPrice`), the agreeing columns (`agreePrice`) and the lanes decoded (`levelPrice`);
* the lanes joined into the message of the level before (`joinPrice`);
* the levels from the last to the first (`backwardPrice`), a formula in the ladder's folds and
  rate exponents, the committed words' widths and the residual's length.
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

/-- **A lookup in an index of one level** of at most `2^D − 2` entries (`preimageIn`): a binary
search of at most `D + 2` probes of `162 + 9·W` each, `W` the limbs of a position, and `100`. -/
def lookupPrice (D W : ℕ) : ℕ := (162 + 9 * W) * (D + 2) + 100

/-- **The marked inversion of a tree of height `h`** (`markedLeavesIn`), leaves of `w` words, a
lookup at most `L`: per leaf a lookup at the leaf and one at the node above it (`L` each), the
leaf's `w` words read off its bytes (`453` each), the node's two children's digests read off its
bytes and the rest of the node (`30770`), and `1` per level for the copies of the leaves. -/
def markedLeavesPrice (L w h : ℕ) : ℕ := 2 ^ h * (2 * L + 453 * w + 30770 + h)

/-! ## The index of the list -/

/-- **An index of `N` pairs built in one go** (`buildIndex`), `N ≤ 2^D`, inputs of at most `512`
bytes: per pair its key (`4138`), the merge sort's `240` a level of `D` levels, and `7720` for the
merge of its hits with an equal key's; `50` once. -/
def buildIndexPrice (N D : ℕ) : ℕ := N * (240 * D + 11870) + 50

/-- **The index of the list, built once** (`listedIndexOf`), `N` listed inputs, `N ≤ 2^D`: per
input the test of its length and, at most `512` bytes, its Keccak-256 digest, four blocks of
`keccakBlockBudget` and `8286` (`TreeProgram.listedEvaluationsOf_cost`); the index of the pairs
built in one go (`buildIndexPrice`); `15` once. -/
def listedIndexPrice (N D : ℕ) : ℕ :=
  N * (4 * keccakBlockBudget + 8286) + buildIndexPrice N D + 15

/-! ## The backward pass -/

/-- **The lanes of a level's `n` columns** (`laneTable`), leaves of at most `w` words: per column
its leaf's lanes (`lanesOf`, `31` a word) as an array, `32` a word and `59`. -/
def laneTablePrice (n w : ℕ) : ℕ := (32 * w + 59) * n + 18

/-- **The folds of a column's `s` lanes** with `m` challenges (`foldLanesM`): each fold halves the
lanes, `408` per lane it outputs (a product in `E` and two additions) and `33`. -/
def foldLanesPrice (s m : ℕ) : ℕ := 408 * (s + m) + 33 * m + 16

/-- **The agreeing columns of a level** (`agreeingM`), `n = 2^(κ+R)`, a message of `g`
coefficients, leaves of `w` words, `ℓ` fold challenges: the message's three limbs (`19` a
coefficient each) and their encodings on the `n` columns by leanVM's `novelFwd` (`κ` stages of `171`
per entry and `2924`, and `28` per entry); per column the test of its leaf's width (`8` a word), the
folds of its lanes, the comparison with the encoding and the loop (`129`). -/
def agreePrice (κ R ℓ w g : ℕ) : ℕ :=
  3 * (κ * (171 * 2 ^ (κ + R) + 2924) + 28 * 2 ^ (κ + R) + 37) +
    (foldLanesPrice w ℓ + 8 * w + 129) * 2 ^ (κ + R) + 57 * g + 72

/-- **A level** (`levelM`), `n = 2^(κ+R)`, leaves of `w` words, `ℓ` lane bits, a message of `g`
coefficients: the columns' lanes, the agreeing columns, their count (`8` each) and the first `2^κ`
of them (`19` each), and the lanes decoded with a reader of `15` a value. -/
def levelPrice (κ R ℓ w g : ℕ) : ℕ :=
  laneTablePrice (2 ^ (κ + R)) w + agreePrice κ R ℓ w g + 8 * 2 ^ (κ + R) + 19 * 2 ^ κ +
    levelDecodePrice κ R ℓ 15 + 54

/-- **The lanes joined into a message of `2^κ` coefficients** (`joinM`): `42` a coefficient. -/
def joinPrice (κ : ℕ) : ℕ := 42 * 2 ^ κ + 18

/-- **The backward pass** (`backwardM`) of a stack of `2^μ` rows from level `i` on, after `pre`
fold variables: for the levels' folds and rate exponents `(f, r)`, the committed words' widths `ws`
and a residual of `g` coefficients, every level's price at its code `(μ − (pre + f), r)`, the lanes
joined into the message of every level but the last, `97` a level and `39` at the last. -/
def backwardPrice (μ : ℕ) : ℕ → List (ℕ × ℕ) → List ℕ → ℕ → ℕ
  | pre, [(f, r)], ws, g => levelPrice (μ - (pre + f)) r f (ws.headD 0) g + g + 39
  | pre, (f, r) :: (f', r') :: rest, ws, g =>
    backwardPrice μ (pre + f) ((f', r') :: rest) ws.tail g + joinPrice (μ - (pre + f)) +
      levelPrice (μ - (pre + f)) r f (ws.headD 0) (2 ^ (μ - (pre + f))) + 97
  | _, _, _, _ => 10

/-- **The committed words' inversions** through the index (`leavesOfRoots`), a lookup at most
`L`: for each root of height `h` and width `w` its marked inversion (`markedLeavesPrice L w h`) and
`36`, and `8`. -/
def inversionsPrice (L : ℕ) (hw : List (ℕ × ℕ)) : ℕ :=
  (hw.map fun x ↦ markedLeavesPrice L x.2 x.1 + 36).sum + 8

/-- **The backward pass from the roots** (`backwardTop`) of a stack of `2^μ` rows, a lookup at most
`L`, the levels' folds and rate exponents `shape`, the roots' heights and widths `hw` and a
residual of `g` coefficients: the inversions, the levels and `10`. -/
def backwardTopPrice (μ L : ℕ) (shape hw : List (ℕ × ℕ)) (g : ℕ) : ℕ :=
  inversionsPrice L hw + backwardPrice μ 0 shape (hw.map (·.2)) g + 10

end

end Recursion.ErasureCost
