/-
  RecursionStatement.ErasureDecoder

  The erasure decoder of the Reed–Solomon codes of leanVM's WHIR: from a word's values on `2^κ`
  present columns of the domain `U_{κ+R}`, the novel-basis coefficients of the polynomial of degree
  below `2^κ` that takes them, by the product with the erasure locator and the division on a shifted
  coset.
-/

module

public import LeanVM.Protocol.Extraction.Fast.FFT.Plan
public import LeanVM.Protocol.Whir.NovelBasis

/-!
# The erasure decoder

Notation: `x_v = K.ofBits v`, `U_j = {x_v | v < 2^j}`, `D = U_{κ+R}` with `n = 2^(κ+R)` points,
`X_j` the novel basis (`novelBasis`), `T` the `2^κ` present columns, `Z_T = ∏_{v ∈ T} (X + x_v)`,
`Z = ∏_{v ∈ D \ T} (X + x_v)` and `V_D = Z_T·Z = ∏_{v < n} (X + x_v)`. The word's values are `y_v`,
`v ∈ T`, and `f` is the polynomial of degree below `2^κ` with `f(x_v) = y_v` on `T`.

1. **The weights** `1 / Z_T'(x_v)`, `v ∈ T`, with `Z_T'(x_v) = ∏_{w ∈ T, w ≠ v} (x_v + x_w)`. As
   `Z(x_v)·Z_T'(x_v) = ∏_{w < n, w ≠ v} (x_v + x_w) = c_D = ∏_{0 < u < n} x_u`, the vector `A` with
   `A_v = y_v / Z_T'(x_v)` on `T` and `0` elsewhere is the vector of values on `D` of `h = f·Z / c_D`,
   of degree below `n`.
2. **One inverse transform on `D`** (leanVM's `planInv` by the plan `mkPlan (κ+R)`) gives the
   novel-basis coefficients `h_i` of `h`.
3. **The values of `h` on the coset `x_n + U_κ`**: there `X_{2^κ·m + j} = θ_m·X_j` with
   `θ_m = X_{2^κ·m}(x_n)`, so `h = Σ_{j < 2^κ} e_j·X_j` with `e_j = Σ_{m < 2^R} θ_m·h_{j + 2^κ·m}`,
   and one forward transform of size `2^κ` over the coset (`planFwd` by `cosetPlan κ x_n`, whose
   twiddles are `Ŵ_i(x_n + x_{w·2^(i+1)})`) gives `h(x_n + x_j)`.
4. **The division on the coset**: `V_D` is constant on `x_n + U_κ`, equal to `V = V_D(x_n) ≠ 0`, so
   `f = c_D·h·Z_T / V` there.
5. **One inverse transform over the coset** (`planInv` by `cosetPlan κ x_n`) gives the novel-basis
   coefficients of `f`.

The quantities that depend only on `T` (the weights, `c_D·Z_T(x_n + x_j) / V`, the `θ_m` and the
plans) form the **locator** (`Locator`), computed once and shared by all lanes and limbs of a word
(`locator`). It is computed by a **product tree** in the novel basis. With `γ_j = W_j(x_{2^j})`, so
that `γ_j·X_{2^j} = W_j`, a node of height `j` is a monic product `P` of `2^j` of the factors
`X + x_v`, stored by its low part `P − W_j`, of degree below `2^j`, by its `2^j` novel-basis
coefficients; a leaf `X + x_v` has the low part `[x_v]`. Two nodes of height `j` are multiplied by
forward transforms on `U_{j+1}` (the low part with `γ_j` at index `2^j`), pointwise products and the
inverse transform, which gives the low part of the product because `W_{j+1}` vanishes on `U_{j+1}`
(`mulNodes`, `treeRoot`). At the root `Z_T = W_κ + Z_T^♭`: on the coset `W_κ` is the constant
`W_κ(x_n)`, so one forward transform of `Z_T^♭` over the coset gives `Z_T` there; the derivative
`Z_T' = W_κ' + (Z_T^♭)'` with `W_κ' = ∏_{t<κ} γ_t` and `X_k' = Σ_{bit i of k} Ŵ_i'·X_{k−2^i}`
(`derivCoeffs`) is evaluated on `D` by one forward transform, and its values at the present columns
are inverted in one batch.

Steps 1 to 5 on one limb are `decodeLimb`; a word over `E` is decoded limb by limb (`decode`), every
step being `K`-linear in the values. `erasureDecode` takes the first `2^κ` of the present columns.

**The statement** `ErasureDecoderCorrect`: on a word that agrees with a codeword of leanVM's code
(`enc κ R g`) at every present column, the present columns distinct, below `2^(κ+R)` and at least
`2^κ` of them, with `κ + R < 64`, the decoder returns the codeword's message `g`.
-/

namespace Recursion.Decoder

open LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast.FFT LeanVM.Protocol.Whir

@[expose] public section

/-- The `2^r` products `∏_{bit t of m} c_t`, `m < 2^r`, by doubling. -/
def spanProd (c : ℕ → K) : ℕ → Array K
  | 0 => #[1]
  | r + 1 =>
    let T := spanProd c r
    let cr := c r
    T ++ Array.ofFn fun w : Fin (2 ^ r) ↦ T.getD w.val 0 * cr

/-- **The plan of the transforms over the coset `s + U_κ`**: leanVM's plan of size `2^κ` with stage
`i`'s twiddles shifted by `Ŵ_i(s)`, which makes them `Ŵ_i(s + x_{w·2^(i+1)})`. -/
def cosetPlan (κ : ℕ) (s : K) : FFTPlan :=
  let P := mkPlan κ
  { P with
    twiddles := Array.ofFn fun i : Fin κ ↦
      let tw := P.twiddles.getD i.val #[]
      let c := normSubspacePoly i.val s
      Array.ofFn fun w : Fin (2 ^ (κ - (i.val + 1))) ↦ tw.getD w.val 0 + c }

/-- **The erasure locator of a set of present columns**: what the decoder needs of the columns,
shared by every word decoded on them. -/
structure Locator where
  /-- The plan of the transforms on the domain `U_{κ+R}`. -/
  planD : FFTPlan
  /-- The plan of the transforms on the coset `x_n + U_κ`. -/
  planC : FFTPlan
  /-- `θ_m = X_{2^κ·m}(x_n)`, `m < 2^R`. -/
  theta : Array K
  /-- Every present column `v` with its weight `1 / Z_T'(x_v)`. -/
  weights : List (ℕ × K)
  /-- `c_D·Z_T(x_n + x_j) / V_D(x_n)`, `j < 2^κ`. -/
  coset : Array K

/-- `γ_j = W_j(x_{2^j})`, the leading coefficient that makes `γ_j·X_{2^j} = W_j`. -/
def gammaAt (j : ℕ) : K := subspacePoly j (K.ofBits (2 ^ j))

/-- The low part `c` of a node of height `j` with `γ` at index `2^j`, `2^(j+1)` coefficients. -/
def padNode (j : ℕ) (γ : K) (c : Array K) : Array K :=
  Array.ofFn fun p : Fin (2 ^ (j + 1)) ↦
    if p.val < 2 ^ j then c.getD p.val 0 else if p.val = 2 ^ j then γ else 0

/-- **The product of two nodes of height `j`**, given by their low parts `a` and `b`, the
coefficients of `P − W_j` and `Q − W_j` in the novel basis: the forward transforms on `U_{j+1}` of
`a` and `b` with `γ_j` at index `2^j` (the values of `P` and `Q`), their pointwise products, and the
inverse transform on `U_{j+1}`, the low part of `P·Q`. The plan is `mkPlan (j+1)`, `γ = γ_j`. -/
def mulNodes (j : ℕ) (P : FFTPlan) (γ : K) (a b : Array K) : Array K :=
  let fa := planFwd P (padNode j γ a)
  let fb := planFwd P (padNode j γ b)
  planInv P (Array.ofFn fun p : Fin (2 ^ (j + 1)) ↦ fa.getD p.val 0 * fb.getD p.val 0)

/-- The products of adjacent pairs of a list of nodes. -/
def pairNodes (f : Array K → Array K → Array K) : List (Array K) → List (Array K)
  | a :: b :: rest => f a b :: pairNodes f rest
  | _ => []

/-- **The product tree of the present columns `T`**, `2^κ` of them: the leaves `X + x_v` with the low
parts `[x_v]`, and `κ` heights of products of adjacent nodes. Its root is the low part of `Z_T`. -/
def treeRoot (κ : ℕ) (T : List ℕ) : Array K :=
  ((List.range κ).foldl
      (fun ns j ↦
        let P := mkPlan (j + 1)
        let γ := gammaAt j
        pairNodes (mulNodes j P γ) ns)
      (T.map fun v ↦ #[K.ofBits v])).headD #[]

/-- `Ŵ_i' = (∏_{t<i} γ_t)·γ_i⁻¹`, the constant derivative of `Ŵ_i`. -/
def normDeriv (i : ℕ) : K := ((List.range i).map gammaAt).prod * (gammaAt i)⁻¹

/-- **The derivative of `Σ_{k<2^κ} c_k·X_k`** in the novel basis: `X_k' = Σ_{bit i of k} Ŵ_i'·X_{k−2^i}`,
so coefficient `m` is `Σ_{i<κ, bit i of m clear} Ŵ_i'·c_{m+2^i}`. -/
def derivCoeffs (κ : ℕ) (c : Array K) : Array K :=
  let d := Array.ofFn fun i : Fin κ ↦ normDeriv i.val
  Array.ofFn fun m : Fin (2 ^ κ) ↦
    ((List.range κ).map fun i ↦
      if m.val.testBit i then 0 else d.getD i 0 * c.getD (m.val + 2 ^ i) 0).sum

/-- `c_D = ∏_{0 < u < n} x_u`. -/
def domainDeriv (n : ℕ) : K :=
  ((List.range (n - 1)).map fun u ↦ K.ofBits (u + 1)).prod

/-- **The locator of the present columns `T`**, by the product tree: the low part `Z_T^♭` of
`Z_T = W_κ + Z_T^♭` at the tree's root; the derivative `Z_T' = W_κ' + (Z_T^♭)'`, `W_κ' = ∏_{t<κ} γ_t`,
on `D` by one forward transform on `D`, read at the present columns and inverted in one batch
(leanVM's `batchInv`); `Z_T` on the coset `x_n + U_κ` by one forward transform over the coset, where
`W_κ` is the constant `W_κ(x_n)`. -/
def locator (κ R : ℕ) (T : List ℕ) : Locator :=
  let n := 2 ^ (κ + R)
  let xn := K.ofBits n
  let planD := mkPlan (κ + R)
  let planC := cosetPlan κ xn
  let low := treeRoot κ T
  let dv := planFwd planD (derivCoeffs κ low)
  let w0 := ((List.range κ).map gammaAt).prod
  let ws := batchInv (T.map fun v ↦ w0 + dv.getD v 0)
  let cz := planFwd planC low
  let wκ := subspacePoly κ xn
  let r := domainDeriv n * (subspacePoly (κ + R) xn)⁻¹
  { planD := planD
    planC := planC
    theta := spanProd (fun t ↦ normSubspacePoly (κ + t) xn) R
    weights := T.zip ws
    coset := Array.ofFn fun j : Fin (2 ^ κ) ↦ r * (wκ + cz.getD j.val 0) }

/-- **The decoder on one limb**, steps 1 to 5: the weighted values scattered on `D`, the inverse
transform on `D`, the coefficients folded to `2^κ` with the `θ_m`, the forward transform over the
coset, the products with the locator's coset values, and the inverse transform over the coset. -/
def decodeLimb (κ R : ℕ) (loc : Locator) (y : ℕ → K) : Array K :=
  let A := loc.weights.foldl (fun A p ↦ A.setIfInBounds p.1 (y p.1 * p.2))
    (Array.replicate (2 ^ (κ + R)) 0)
  let h := planInv loc.planD A
  let e := Array.ofFn fun j : Fin (2 ^ κ) ↦
    ((List.range (2 ^ R)).map fun m ↦ loc.theta.getD m 0 * h.getD (j.val + 2 ^ κ * m) 0).sum
  let g := planFwd loc.planC e
  planInv loc.planC (Array.ofFn fun j : Fin (2 ^ κ) ↦ g.getD j.val 0 * loc.coset.getD j.val 0)

/-- **The decoder over `E`**, limb by limb: coefficient `j` of the message. -/
def decode (κ R : ℕ) (loc : Locator) (y : ℕ → E) : ℕ → E :=
  let c0 := decodeLimb κ R loc fun v ↦ (y v).limb 0
  let c1 := decodeLimb κ R loc fun v ↦ (y v).limb 1
  let c2 := decodeLimb κ R loc fun v ↦ (y v).limb 2
  fun j ↦ E.ofLimbs (c0.getD j 0) (c1.getD j 0) (c2.getD j 0)

/-- **The erasure decoder**: the message of the word `y` from its values on the first `2^κ` of the
present columns. -/
def erasureDecode (κ R : ℕ) (present : List ℕ) (y : ℕ → E) : ℕ → E :=
  decode κ R (locator κ R (present.take (2 ^ κ))) y

/-- **The erasure decoder is correct**: on a word that agrees with the codeword `enc κ R g` at every
present column, the present columns distinct, below `2^(κ+R)` and at least `2^κ` of them, it returns
the codeword's message. -/
def ErasureDecoderCorrect : Prop :=
  ∀ (κ R : ℕ), κ + R < 64 → ∀ (present : List ℕ), present.Nodup →
    ∀ hlt : ∀ v ∈ present, v < 2 ^ (κ + R), 2 ^ κ ≤ present.length →
    ∀ (g : (Fin κ → Bool) → E) (y : ℕ → E), (∀ v (hv : v ∈ present), y v = enc κ R g ⟨v, hlt v hv⟩) →
      ∀ u, erasureDecode κ R present y (bitsToNat u) = g u

end
end Recursion.Decoder
