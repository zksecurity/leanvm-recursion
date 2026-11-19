/-
  RecursionStatement.Count.Ops

  The counting model's arithmetic: sums and products over a range, tables built cell by cell,
  powers by squaring, and the list operations the relations are written with.
-/

module

public import RecursionStatement.Count
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log

/-!
# Counted arithmetic

Each definition computes the function of its docstring and counts its steps: a sum or a product
over `Fin n`, `Finset.range n` or the cube `Fin m → Bool` the terms' steps and one per term, and
one (`sumFin`, `prodFin`, `sumRange`, `prodRange`, `sumCube`), a test at every point of the cube
the tests' steps and one per point (`forallCube`); a table `Vector.ofFn f` the cells' steps and
one per cell, and one (`ofFn`); a power `a ^ e` by squaring, a step per multiplication (`pow`); a
list flattened the parts' steps and one per cell built (`flatMap`); a cell of a list at position
`i` a step per cell before it (`getD`); a test for every index or every element (`forallFin`,
`Counted.all`). A field
operation, a comparison of two scalars and a read of a table at a position are one step each
(`step`).
-/

namespace Recursion.Counted

@[expose] public section

variable {α β : Type}

/-- **`∑ i : Fin n, f i`**: the terms, an addition per term, and one. -/
def sumFin {R : Type} [AddCommMonoid R] (n : ℕ) (f : Fin n → Counted R) : Counted R :=
  ⟨∑ i, (f i).val, ∑ i, ((f i).steps + 1) + 1⟩

/-- **`∏ i : Fin n, f i`**: the factors, a multiplication per factor, and one. -/
def prodFin {R : Type} [CommMonoid R] (n : ℕ) (f : Fin n → Counted R) : Counted R :=
  ⟨∏ i, (f i).val, ∑ i, ((f i).steps + 1) + 1⟩

/-- **`∑ i ∈ Finset.range n, f i`**: the terms, an addition per term, and one. -/
def sumRange {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → Counted R) : Counted R :=
  ⟨∑ i ∈ Finset.range n, (f i).val, ∑ i ∈ Finset.range n, ((f i).steps + 1) + 1⟩

/-- **`∏ i ∈ Finset.range n, f i`**: the factors, a multiplication per factor, and one. -/
def prodRange {R : Type} [CommMonoid R] (n : ℕ) (f : ℕ → Counted R) : Counted R :=
  ⟨∏ i ∈ Finset.range n, (f i).val, ∑ i ∈ Finset.range n, ((f i).steps + 1) + 1⟩

/-- **`∑ u : Fin m → Bool, f u`**: the terms over the cube, an addition per term, and one. -/
def sumCube {R : Type} [AddCommMonoid R] (m : ℕ) (f : (Fin m → Bool) → Counted R) : Counted R :=
  ⟨∑ u, (f u).val, ∑ u, ((f u).steps + 1) + 1⟩

/-- **A test at every point of the cube**: each point's test, and one. -/
def forallCube (m : ℕ) (p : (Fin m → Bool) → Counted Bool) : Counted Bool :=
  ⟨decide (∀ u, (p u).val = true), ∑ u, ((p u).steps + 1) + 1⟩

/-- **`Vector.ofFn f`**: the cells, a step per cell, and one. -/
def ofFn (n : ℕ) (f : Fin n → Counted α) : Counted (Vector α n) :=
  ⟨Vector.ofFn fun i ↦ (f i).val, ∑ i, ((f i).steps + 1) + 1⟩

/-- **`List.ofFn f`**: the cells, a step per cell, and one. -/
def listOfFn (n : ℕ) (f : Fin n → Counted α) : Counted (List α) :=
  ⟨List.ofFn fun i ↦ (f i).val, ∑ i, ((f i).steps + 1) + 1⟩

/-- **`l.flatMap f`**: the parts, a step per cell of each part, and one per part and one. -/
def flatMap (f : α → Counted (List β)) (l : List α) : Counted (List β) :=
  ⟨l.flatMap fun a ↦ (f a).val, (l.map fun a ↦ (f a).steps + (f a).val.length + 1).sum + 1⟩

/-- **A test for every index below `n`**, stopping at the first `false`. -/
def forallFin (n : ℕ) (p : Fin n → Counted Bool) : Counted Bool := all (List.finRange n) p

/-- **`l.getD i d`**: a step per cell before position `i`, and one. -/
def getD (l : List α) (i : ℕ) (d : α) : Counted α := priced (min i l.length + 1) (l.getD i d)

/-- **`a ^ e`, by squaring**: a step per halving of the exponent, a step per multiplication. -/
def pow {M : Type} [Monoid M] : M → ℕ → Counted M
  | _, 0 => step 1
  | a, e + 1 => do
    let a2 ← step (a * a)
    let b ← pow a2 ((e + 1) / 2)
    if (e + 1) % 2 = 0 then step b else step (a * b)
decreasing_by omega

/-- **The steps of `pow a e`**: two per binary digit of `e`, and one. -/
def powPrice (e : ℕ) : ℕ := 2 * (Nat.log 2 e + 1) + 1

end
end Recursion.Counted

namespace Recursion.Steps

open Recursion.Counted (step)

@[expose] public section

/-- **`a && b`**, counted. -/
def andC (a b : Counted Bool) : Counted Bool := do
  let x ← a
  if x then b else step false

/-- **`a || b`**, counted. -/
def orC (a b : Counted Bool) : Counted Bool := do
  let x ← a
  if x then step true else b

/-- **`!a`**, counted. -/
def notC (a : Counted Bool) : Counted Bool := do
  let x ← a
  step (!x)

end
end Recursion.Steps
