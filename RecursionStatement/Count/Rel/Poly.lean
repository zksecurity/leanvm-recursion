/-
  RecursionStatement.Count.Rel.Poly

  Polynomial evaluation, counted: CompPoly's sparse multivariate polynomials at a point, and the
  multilinear extension of a table at a point.
-/

module

public import RecursionStatement.Count.Ops
public import CompPoly.Multivariate.Basic
public import CompPoly.Multilinear.Basic

/-!
# Polynomial evaluation, counted

* `evalMonomialC`: a monomial at a point (`MonoR.evalMonomial`), a variable read and its power by
  squaring per variable, a multiplication per variable;
* `eval₂C`: a sparse polynomial at a point (`CMvPolynomial.eval₂`), its terms in the order of its
  map, per term the coefficient mapped, the monomial, a multiplication and an addition; within
  `polyPrice p`;
* `evalMleValuesC`: a table on `n` variables at a point (`evalMleValues`), a layer of
  interpolation per variable, six steps per cell of the layer; within `mlePrice n`;
* `eval₂MleC`: a table mapped into another ring at a point (`eval₂Mle`): the table mapped a step
  per cell, then `evalMleValuesC`.
-/

namespace Recursion.Steps

open CPoly CompPoly CompPoly.CMlPolynomialEval Recursion.Counted

@[expose] public section

variable {n : ℕ}

/-- **A monomial at a point**: per variable its value read, its power by squaring, and a
multiplication. -/
def evalMonomialC {R : Type} [CommSemiring R] (vs : Fin n → R) (m : CMvMonomial n) :
    Counted R :=
  prodFin n fun i ↦ do
    let a ← step (vs i)
    Counted.pow a (m.get i)

/-- **A sparse polynomial at a point**, through the coefficient map `f`: per term of its map, the
monomial, the coefficient mapped, a multiplication and an addition. -/
def eval₂C {R S : Type} [Semiring R] [CommSemiring S] (f : R →+* S) (vs : Fin n → S)
    (p : CMvPolynomial n R) : Counted S :=
  Counted.foldl (fun s t ↦ do
    let e ← evalMonomialC vs t.1
    priced 3 (f t.2 * e + s)) 0 p.1.toList

/-- **The steps of a monomial at a point.** -/
def monoPrice (m : CMvMonomial n) : ℕ := ∑ i : Fin n, (powPrice (m.get i) + 2) + 1

/-- **The steps of a sparse polynomial at a point.** -/
def polyPrice {R : Type} [Zero R] (p : CMvPolynomial n R) : ℕ :=
  (p.1.toList.map fun t ↦ monoPrice t.1 + 4).sum + 1

/-- One layer of interpolation: six steps per cell (two reads, four field operations). -/
def evalMleStepC {R : Type} [CommRing R] (values : Vector R (2 ^ (n + 1))) (x0 : R) :
    Counted (Vector R (2 ^ n)) :=
  ofFn (2 ^ n) fun j ↦ priced 6 ((1 - x0) * values.get ⟨2 * j.val, by rw [Nat.pow_succ]; omega⟩ +
    x0 * values.get ⟨2 * j.val + 1, by rw [Nat.pow_succ]; omega⟩)

/-- **A table at a point** (`evalMleValues`): a layer of interpolation per variable. -/
def evalMleValuesC {R : Type} [CommRing R] : {n : ℕ} → Vector R (2 ^ n) → Vector R n → Counted R
  | 0, values, _ => step (values.get ⟨0, by norm_num⟩)
  | _ + 1, values, x => do
    let v ← evalMleStepC values x.head
    evalMleValuesC v x.tail

/-- **The steps of a table on `n` variables at a point.** -/
def mlePrice (n : ℕ) : ℕ := 7 * 2 ^ n + n + 1

/-- **A table mapped into `S` at a point** (`eval₂Mle`): the table mapped, a step per cell, and
its extension at the point. -/
def eval₂MleC {R S : Type} [CommRing R] [CommRing S] (p : CMlPolynomialEval R n) (f : R →+* S)
    (x : Vector S n) : Counted S := do
  let p' ← ofFn (2 ^ n) fun i ↦ step (f (p.get i))
  evalMleValuesC p' x

end
end Recursion.Steps
