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
(`locator`). The locator's values are computed directly, as products of at most `2^κ` factors. Steps
1 to 5 on one limb are `decodeLimb`; a word over `E` is decoded limb by limb (`decode`), every step
being `K`-linear in the values. `erasureDecode` takes the first `2^κ` of the present columns.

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

/-- `Z_T'(x_v) = ∏_{w ∈ T, w ≠ v} (x_v + x_w)`. -/
def derivAt (T : List ℕ) (v : ℕ) : K :=
  ((T.filter (· ≠ v)).map fun w ↦ K.ofBits v + K.ofBits w).prod

/-- `Z_T(a) = ∏_{v ∈ T} (a + x_v)`. -/
def locAt (T : List ℕ) (a : K) : K :=
  (T.map fun v ↦ a + K.ofBits v).prod

/-- `c_D = ∏_{0 < u < n} x_u`. -/
def domainDeriv (n : ℕ) : K :=
  ((List.range (n - 1)).map fun u ↦ K.ofBits (u + 1)).prod

/-- **The locator of the present columns `T`**, computed directly: every value is a product of at
most `2^κ` factors, `2·4^κ` products in all, and `2^κ + 1` inverses. -/
def locator (κ R : ℕ) (T : List ℕ) : Locator :=
  let n := 2 ^ (κ + R)
  let xn := K.ofBits n
  let r := domainDeriv n * (subspacePoly (κ + R) xn)⁻¹
  { planD := mkPlan (κ + R)
    planC := cosetPlan κ xn
    theta := spanProd (fun t ↦ normSubspacePoly (κ + t) xn) R
    weights := T.map fun v ↦ (v, (derivAt T v)⁻¹)
    coset := Array.ofFn fun j : Fin (2 ^ κ) ↦ r * locAt T (K.ofBits (n + j.val)) }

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
