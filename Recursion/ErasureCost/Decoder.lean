/-
  Recursion.ErasureCost.Decoder

  The erasure decoder compiled to leanVM's cost machine.
-/

module

public import RecursionStatement.ErasureDecoder
public import Recursion.TreeProgram.Digest
public import RecursionStatement.Cost
public import Recursion.Tree
public import LeanVM.Cost.EvaluationsExtractor
public import LeanVM.Cost.Bounds.Guest.Budget

/-!
# The erasure decoder, compiled

The functions of the erasure decoder (`RecursionStatement/ErasureDecoder.lean`) compiled with
leanVM's compiler, on the chain after the tree extractor's program (`Recursion/TreeProgram/`), so
that their indices follow its bodies. The planned transforms, the plans of `U_j`, the subspace
polynomials and the inverse are leanVM's compiled bodies (`planFwdC`, `planInvC`, `mkPlanC`,
`subspacePoly`, `invItohTsujii`).

Three functions are written for the machine, which copies an array on every write
(`setIfInBounds` costs the array's size):

* `scatterFrom k v ps`: the values of the pairs `ps` at the columns `v, …, v + k − 1`, `0` where no
  pair is, by one pass over the pairs in increasing order of their columns; it replaces the fold of
  writes in `decodeLimb`, `2^κ` writes into an array of `2^(κ+R)` entries;
* `decodeLimbM`: `decodeLimb` with that scatter;
* `decodeM`: the message of a word over `E` as an array, `2^κ` coefficients, limb by limb;
* `levelDecodeM`: the locator of the columns `T` once and the message of every lane `u < 2^ℓ`.

Their equalities with the decoder's functions are `Recursion/ErasureCost/DecoderEq.lean`.
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast.FFT
open Recursion.Decoder

public section

/-- **The scatter of a list of pairs** `(column, value)` with increasing columns: the values at the
`k` columns `v, …, v + k − 1`, `0` at a column no pair has. -/
@[expose] def scatterFrom : ℕ → ℕ → List (ℕ × K) → List K
  | 0, _, _ => []
  | k + 1, v, [] => 0 :: scatterFrom k (v + 1) []
  | k + 1, v, p :: ps =>
    if p.1 = v then p.2 :: scatterFrom k (v + 1) ps else 0 :: scatterFrom k (v + 1) (p :: ps)

/-- **The decoder on one limb**, steps 1 to 5 of `decodeLimb`, the weighted values placed on `D` by
one pass over the present columns (`scatterFrom`). -/
@[expose] def decodeLimbM (κ R : ℕ) (loc : Locator) (y : ℕ → K) : Array K :=
  let A := (scatterFrom (2 ^ (κ + R)) 0 (loc.weights.map fun p ↦ (p.1, y p.1 * p.2))).toArray
  let h := planInv loc.planD A
  let e := Array.ofFn fun j : Fin (2 ^ κ) ↦
    ((List.range (2 ^ R)).map fun m ↦ loc.theta.getD m 0 * h.getD (j.val + 2 ^ κ * m) 0).sum
  let g := planFwd loc.planC e
  planInv loc.planC (Array.ofFn fun j : Fin (2 ^ κ) ↦ g.getD j.val 0 * loc.coset.getD j.val 0)

/-- **The message of a word over `E`**, `2^κ` coefficients, decoded limb by limb. -/
@[expose] def decodeM (κ R : ℕ) (loc : Locator) (y : ℕ → E) : Array E :=
  let c0 := decodeLimbM κ R loc fun v ↦ (y v).limb 0
  let c1 := decodeLimbM κ R loc fun v ↦ (y v).limb 1
  let c2 := decodeLimbM κ R loc fun v ↦ (y v).limb 2
  Array.ofFn fun j : Fin (2 ^ κ) ↦ E.ofLimbs (c0.getD j.val 0) (c1.getD j.val 0) (c2.getD j.val 0)

/-- **A level's lanes**: the locator of the present columns `T` once, and the message of each of the
`2^ℓ` lanes `Y u` with it. -/
@[expose] def levelDecodeM (κ R ℓ : ℕ) (T : List ℕ) (Y : ℕ → ℕ → E) : Array (Array E) :=
  let loc := locator κ R T
  Array.ofFn fun u : Fin (2 ^ ℓ) ↦ decodeM κ R loc (Y u.val)

cost_enc Recursion.Decoder.Locator

cost_compile sumKC := @List.sum K _ _
cost_compile prodKC := @List.prod K _ _
cost_compile normSubspacePolyC := normSubspacePoly
cost_compile batchInvC := batchInv
cost_compile spanProdC measure fun _ r ↦ r := spanProd
cost_compile cosetPlanC := cosetPlan
cost_compile gammaAtC := gammaAt
cost_compile padNodeC := padNode
cost_compile mulNodesC := mulNodes
cost_compile pairNodesC measure fun _ l ↦ l.length := pairNodes
cost_compile treeRootC := treeRoot
cost_compile normDerivC := normDeriv
cost_compile derivCoeffsC := derivCoeffs
cost_compile domainDerivC := domainDeriv
cost_compile locatorC := locator
cost_compile scatterFromC measure fun k _ _ ↦ k := scatterFrom
cost_compile decodeLimbMC := decodeLimbM
cost_compile decodeMC := decodeM
cost_compile levelDecodeMC := levelDecodeM

end

end Recursion.ErasureCost
