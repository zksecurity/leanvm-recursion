/-
  RecursionStatement.Count.Rel.Encode

  Reed–Solomon encodings in the novel basis, counted: a decoded stack's agreement with a committed
  word, and a decoded WHIR message's closeness and out-of-domain values.
-/

module

public import RecursionStatement.Count.Ops
public import RecursionStatement.Doom.WhirList
public import LeanVM.Protocol.Extraction.Defs
public import LeanVM.Protocol.Whir.Subspace
public import LeanVM.Protocol.Whir.Sound.Escape

/-!
# Encodings, counted

Each definition counts the function of leanVM's novel basis, encoder or WHIR soundness of the same
name:

* `vanishingAtC`, `normVanishingAtC`, `novelAtC`: the subspace polynomial `W_i(a)` (a factor per
  point of the subspace), its normalization (one inversion, `200` operations) and the novel basis
  `X_j(a)` (a factor per bit of `j`); `subspacePolyC`, `normSubspacePolyC`, `novelBasisC`: the
  extractor's copies;
* `encodeC`, `agreementC`: the encoding of a stack at a lane and a column, and the columns where a
  committed word agrees with it on every lane (`Extraction.agreement`), the word's row read a step;
* `msgC`, `encC`, `closeBC`: a decoded message's coefficient (`msgOfLanes`, its lane and
  coefficient looked up), its encoding at a column (`enc`), and two interleaved words' agreement
  on the listed columns against the threshold (`closeB`);
* `oodValC`, `msgEqC`: a message's out-of-domain value (`oodVal`, the equality weight `eqEval` at
  three operations per coordinate of the shorter point), and two messages compared at every
  point.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Verifier LeanVM.Parameters.Whir Recursion.Doom Recursion.Counted

@[expose] public section

/-! ## The novel basis -/

/-- **`vanishingAt`, counted**: a sum and a field element per point of the subspace. -/
def vanishingAtC (i : ℕ) (a : K) : Counted K :=
  prodRange (2 ^ i) fun v ↦ priced 3 (a + K.ofBits v)

/-- **`normVanishingAt`, counted.** -/
def normVanishingAtC (i : ℕ) (a : K) : Counted K := do
  let w ← vanishingAtC i a
  let b ← vanishingAtC i (basisVec i)
  priced 200 (w * b⁻¹)

/-- **`novelAt`, counted**: a factor per bit of `j`. -/
def novelAtC (j : ℕ) (a : K) : Counted K :=
  prodRange 64 fun i ↦ if j.testBit i then normVanishingAtC i a else step 1

/-- **`subspacePoly`, counted.** -/
def subspacePolyC (i : ℕ) (a : K) : Counted K :=
  prodRange (2 ^ i) fun v ↦ priced 3 (a + K.ofBits v)

/-- **`normSubspacePoly`, counted.** -/
def normSubspacePolyC (i : ℕ) (a : K) : Counted K := do
  let w ← subspacePolyC i a
  let b ← subspacePolyC i (K.ofBits (2 ^ i))
  priced 200 (w * b⁻¹)

/-- **`novelBasis`, counted.** -/
def novelBasisC (j : ℕ) (a : K) : Counted K :=
  prodRange 64 fun i ↦ if j.testBit i then normSubspacePolyC i a else step 1

/-! ## A stack's agreement with a committed word -/

/-- **`Extraction.encode`, counted.** -/
def encodeC {μ : ℕ} (q : Vector K (2 ^ μ)) (u v : ℕ) : Counted K :=
  sumRange (2 ^ (μ - initialFold)) fun j ↦ do
    let c ← priced 2 (q.getD (j + 2 ^ (μ - initialFold) * u) 0)
    let b ← novelBasisC j (K.ofBits v)
    priced 1 (c * b)

/-- **A column where a word agrees with a stack's encoding**, counted: the word's row read and
reversed, and per lane its word against the encoding. -/
def agreeColC {μ : ℕ} (W : ℕ → List K) (q : Vector K (2 ^ μ)) (v : ℕ) : Counted Bool :=
  forallFin (2 ^ initialFold) fun u ↦ do
    let row ← step (W v)
    let r ← priced (row.length + 1) row.reverse
    let x ← getD r u 0
    let e ← encodeC q u v
    step (decide (x = e))

/-- **`Extraction.agreement`, counted**: the columns listed, and each column's test. -/
def agreementC {μ : ℕ} (R : ℕ) (W : ℕ → List K) (q : Vector K (2 ^ μ)) : Counted (Finset ℕ) := do
  let vs ← Counted.range (2 ^ (μ - initialFold + R))
  let good ← Counted.filter (agreeColC W q) vs
  priced (good.length + 1) good.toFinset

/-! ## A decoded message's encoding -/

/-- **A coefficient of a decoded message** (`msgOfLanes`): its row's and coefficient's indices,
three lanes looked up among the `3·2^m`, and the limbs combined. -/
def msgC (m κ : ℕ) (cs : List (Array K)) (u : Fin m → Bool) (x : Fin κ → Bool) : Counted E :=
  priced (3 * (3 * 2 ^ m + 1) + 2 * m + 2 * κ + 20) (msgOfLanes m κ cs u x)

/-- **`enc`, counted**: per message coefficient, its index, the coefficient, `X_j` at the column
and a product. -/
def encC (κ R : ℕ) (g : (Fin κ → Bool) → Counted E) (x : Fin (2 ^ (κ + R))) : Counted E :=
  sumCube κ fun w ↦ do
    let a ← g w
    let j ← priced (2 * κ + 1) (bitsToNat w)
    let b ← novelAtC j (K.ofBits x)
    priced 2 (a * ofK b)

/-- **A listed column where two interleaved words agree**, counted: its membership in `Λ`, and the
two words' rows compared. -/
def agreeAtC {n m : ℕ} (Λ : Finset (Fin n)) (O U : (Fin m → Bool) → Fin n → Counted E)
    (x : Fin n) : Counted Bool := do
  let inΛ ← priced (n + 1) (decide (x ∈ Λ))
  if inΛ then forallCube m fun u ↦ do
    let a ← O u x
    let b ← U u x
    step (decide (a = b))
  else step false

/-- **`closeB`, counted**: the columns listed, each column's test, and the count against the
threshold. -/
def closeBC {n m : ℕ} (thr : ℕ) (Λ : Finset (Fin n)) (O U : (Fin m → Bool) → Fin n → Counted E) :
    Counted Bool := do
  let xs ← priced (n + 1) (List.finRange n)
  let ag ← Counted.filter (agreeAtC Λ O U) xs
  priced (ag.length + 1) (decide (thr ≤ ag.length))

/-- **`oodVal`, counted.** -/
def oodValC {m κ : ℕ} (z : List E) (g : (Fin m → Bool) → (Fin κ → Bool) → Counted E) : Counted E :=
  sumCube m fun u ↦ sumCube κ fun x ↦ do
    let e ← priced (3 * (m + κ) + 5) (eqEval z (bitsL u ++ bitsL x))
    let a ← g u x
    priced 2 (e * a)

/-- **Two messages equal**, counted: compared at every point. -/
def msgEqC {m κ : ℕ} (g g' : (Fin m → Bool) → (Fin κ → Bool) → Counted E) : Counted Bool :=
  forallCube m fun u ↦ forallCube κ fun x ↦ do
    let a ← g u x
    let b ← g' u x
    step (decide (a = b))

/-! ## Prices -/

/-- `normVanishingAtC` and `normSubspacePolyC` at an index below `κ`. -/
def normPrice (κ : ℕ) : ℕ := 2 * (2 ^ κ * 4 + 1) + 200

/-- `novelAtC` and `novelBasisC` at an index below `2^κ`. -/
def novelPrice (κ : ℕ) : ℕ := 64 * (normPrice κ + 1) + 1

/-- `encodeC` on a stack of `2^(κ + 6)` cells. -/
def encodePrice (κ : ℕ) : ℕ := 2 ^ κ * (2 + novelPrice κ + 1 + 1) + 1

/-- **`agreementC`** on a stack of `2^(κ + 6)` cells at `2^c` columns, rows of at most `Lw`
words. -/
def agreementPrice (κ c Lw : ℕ) : ℕ :=
  2 ^ c + 1 + (2 ^ c * (2 ^ initialFold * (1 + (Lw + 1) + (2 ^ initialFold + 1) + encodePrice κ +
    1 + 1) + 1 + 1) + 1) + (2 ^ c + 1)

/-- `msgC`. -/
def msgPrice (m κ : ℕ) : ℕ := 3 * (3 * 2 ^ m + 1) + 2 * m + 2 * κ + 20

/-- `encC` of a message on `m` rows. -/
def encPrice (m κ : ℕ) : ℕ := 2 ^ κ * (msgPrice m κ + (2 * κ + 1) + novelPrice κ + 2 + 1) + 1

/-- **`closeBC`** on `2^c` columns, `2^m` rows, an oracle of at most `B` steps an entry. -/
def closePrice (c m κ B : ℕ) : ℕ :=
  2 ^ c + 1 + (2 ^ c * (2 ^ c + 1 + (2 ^ m * (B + encPrice m κ + 1 + 1) + 1) + 1) + 1) + (2 ^ c + 1)

/-- `oodValC`. -/
def oodPrice (m κ : ℕ) : ℕ :=
  2 ^ m * (2 ^ κ * (3 * (m + κ) + 5 + msgPrice m κ + 2 + 1) + 1 + 1) + 1

/-- `msgEqC`. -/
def msgEqPrice (m κ : ℕ) : ℕ := 2 ^ m * (2 ^ κ * (2 * msgPrice m κ + 1 + 1) + 1 + 1) + 1

end
end Recursion.Steps
