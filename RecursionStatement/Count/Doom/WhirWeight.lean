/-
  RecursionStatement.Count.Doom.WhirWeight

  First-order descriptions of the weights the verifier glues into the stacked opening and the
  WHIR levels, and their counted evaluation.
-/

module

public import RecursionStatement.Count.Rel.Encode
public import RecursionStatement.Doom.Whir
public import RecursionStatement.Count.Doom.WhirList

/-!
# The WHIR weights, described

The verifier holds its weights as functions `List E → E`: the stack claims' weights, ring
switching's, the batched weight of the stacked opening, and the weights the WHIR levels glue into
the running claim (`GluedClaim.weightAt`). Each is one of finitely many shapes, described here:

* `SDesc`: a stack claim's weight, a column claim's equality weight at its point on the stack
  (`ColumnClaim.stackClaim`), or ring switching's (`ringSwitchClaim`: the placement's equality
  weight above its window times `ringWeight`); `stackClaimsD` lists the stacked opening's claims;
* `WDesc`: a glued weight, an out-of-domain point's equality weight or a level's induced query
  weight (`inducedWeight`); `GluedD s ds`: the state's glued weights are those described by `ds`;
* `batchedWC`, `runWC`: the batched weight and a level's running weight (`batchedW`, `runW`),
  counted from the descriptions; `wClaimSumC`, `tailFoldC`, `stackHoldsC`: a weight's sum against a
  message (`claimSum`), the residual folded by the tail's challenges (`tailMsg`), a stack claim on
  a candidate (`StackClaim.Holds`).

A weight's evaluation at a point is priced by its operation count: three per coordinate of the
point for an equality weight, the subspace's roots and per query and coordinate twelve for an
induced weight, per Frobenius coefficient and coordinate five for ring switching's.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd Recursion.Doom Recursion.Counted

@[expose] public section

/-! ## Stack claims -/

/-- **A stack claim's weight**, described. -/
inductive SDesc
  /-- `eq(point, ·)`, a column claim's weight at its point on the stack. -/
  | col (point : List E)
  /-- Ring switching's weight: the placement's equality weight above its window, times
  `ringWeight r · coefficients` on the window. -/
  | ring (pl : Placement) (r coefficients : List E)

/-- The weight an `SDesc` describes. -/
def SDesc.eval : SDesc → List E → E
  | .col point => fun x ↦ eqEval point x
  | .ring pl r cf => fun x ↦ pl.eqAbove x * ringWeight r (x.take pl.variableCount) cf

/-- **An `SDesc`'s weight at a point**, counted: three operations per coordinate of the point of an
equality weight; the selector bits, the equality weight above the window, and per Frobenius
coefficient five per coordinate of the window of ring switching's, its point truncated to the
window. -/
def SDesc.evalC : SDesc → List E → Counted E
  | .col point, x => priced (3 * x.length + 2) (eqEval point x)
  | .ring pl r cf, x =>
    priced (10 * x.length + 20 + cf.length * (5 * x.length + 5))
      (pl.eqAbove x * ringWeight (r.take (x.take pl.variableCount).length)
        (x.take pl.variableCount) cf)

/-- **The stacked opening's claims, described**: ring switching's, then the claims on the
stack. -/
def stackClaimsD (layout : Layout) (cl : List ColumnClaim) (target : E) (r cf : List E) :
    List (SDesc × E) :=
  (.ring (layout.placement qkeccak) r cf, target) ::
    cl.map fun c ↦ (.col ((layout.placement c.column).stackPoint c.point layout.stackLog), c.value)

/-- **The batched weight** (`batchedW`), counted from the claims' descriptions: the powers of `ρ`,
each claim's weight at the point, and the inner product. -/
def batchedWC (claims : List (SDesc × E)) (ρ : E) (x : List E) : Counted E := do
  let ps ← priced (claims.length + 1) (powers ρ claims.length)
  let vs ← Counted.map (fun c ↦ c.1.evalC x) claims
  priced (2 * claims.length + 1) (dot ps vs)

/-- **A stack claim on a candidate** (`StackClaim.Holds` of the batched claim), counted: per
position of the stack its Boolean point, the batched weight there, and a product. -/
def stackHoldsC (μ : ℕ) (claims : List (SDesc × E)) (ρ t : E) (q : Column μ) : Counted Bool := do
  let v ← sumFin (2 ^ μ) fun x ↦ do
    let b ← priced (μ + 1) (boolPoint μ x)
    let w ← batchedWC claims ρ b
    priced 3 (w * ofK (q.values.getD x 0))
  step (decide (v = t))

/-! ## Glued weights -/

/-- **A glued weight**, described. -/
inductive WDesc
  /-- `eq(z, ·)`, an out-of-domain point's weight. -/
  | eq (z : List E)
  /-- A level's induced weight on `n` message coordinates, its queries `qs` batched at `λ`. -/
  | induced (n : ℕ) (qs : List ℕ) (lam : E)

/-- The weight a `WDesc` describes. -/
def WDesc.eval : WDesc → List E → E
  | .eq z => fun x ↦ eqEval z x
  | .induced n qs lam => fun x ↦ Verifier.inducedWeight n qs (powers lam qs.length) x

/-- **The steps of an induced weight**: the subspace's `n` roots and their inverses, the powers of
`λ`, and per query and coordinate twelve operations. -/
def inducedPrice (n Q P : ℕ) : ℕ := 4 * n * n + 210 * n + 2 * Q + Q * (12 * P + 8) + 20

/-- **A `WDesc`'s weight at a point**, counted. -/
def WDesc.evalC : WDesc → List E → Counted E
  | .eq z, x => priced (3 * x.length + 2) (eqEval z x)
  | .induced n qs lam, x =>
    priced (inducedPrice n qs.length x.length)
      (Verifier.inducedWeight n qs (powers lam qs.length) x)

/-- **The glued weights of a state are those described by `ds`.** -/
def GluedD (s : WhirStateT) (ds : List WDesc) : Prop :=
  s.glued.map (·.weightAt) = ds.map WDesc.eval

/-- **A level's running weight** (`runW`), counted: the batched weight at the rotated point, and
per glued claim its weight at its point, a product and a sum. -/
def runWC (claims : List (SDesc × E)) (ρ : E) (ℓ₀ : ℕ) (s : WhirStateT) (ds : List WDesc)
    (x : List E) : Counted E := do
  let p ← priced (s.folds.length + x.length + 2) (rotL ℓ₀ (s.folds ++ x))
  let b ← batchedWC claims ρ p
  Counted.foldl (fun acc (cd : GluedClaim × WDesc) ↦ do
    let pt ← priced (s.folds.length + x.length + 2) (s.folds.drop cd.1.foldStart ++ x)
    let v ← cd.2.evalC pt
    priced 2 (acc + cd.1.scalar * v)) b (s.glued.zip ds)

/-- **The residual folded by the challenges `τ`** at an index (`tailMsg`), counted: four field
operations per fold of two halves. -/
def tailFoldC (τ res : List E) (j : ℕ) : Counted E := foldsNC τ (fun j _ ↦ getD res j 0) j 0

end
end Recursion.Steps
