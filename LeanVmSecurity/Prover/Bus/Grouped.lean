/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.Prove

/-! Quadratic forms factored into a linear column and shared-column product groups. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field

/-- A quadratic summand represented by its linear part and shared-column product groups. -/
structure Grouped where
  /-- Constant and degree-one terms, evaluated once before folding. -/
  linear : Form
  /-- Each left column multiplies the linear form on its right. -/
  groups : Array (Nat × Form)

/-- Count products containing a column when choosing a shared left factor. -/
def columnUses (source : Form) (column : Nat) : Nat :=
  (source.filter fun term => term.2.length > 1 && term.2.contains column).length

/-- Choose the most frequent factor among a monomial's own columns. -/
def sharedColumn (source : Form) (head : Nat) (tail : List Nat) : Nat :=
  tail.foldl (fun best candidate =>
    if columnUses source best < columnUses source candidate then candidate else best) head

/-- Add one weighted right factor to an existing shared-column group. -/
def insertGroup (left : Nat) (term : Term) : List (Nat × Form) → List (Nat × Form)
  | [] => [(left, [term])]
  | (column, right) :: rest =>
    if left = column then (column, term :: right) :: rest
    else (column, right) :: insertGroup left term rest

/-- Compile sparse products using shared-column groups without evaluating any rows. -/
def groupForms (source : Form) : List (Nat × Form) :=
  source.foldr (fun (weight, columns) groups =>
    match columns with
    | [] | [_] => groups
    | head :: second :: tail =>
      let left := sharedColumn source head (second :: tail)
      insertGroup left (weight, columns.erase left) groups) []

/-- Factor the quadratic expression before its table joins the sumcheck. -/
def Grouped.ofForm (source : Form) : Grouped :=
  ⟨source.filter (fun term => term.2.length ≤ 1),
    (groupForms source).toArray.map fun (left, right) => (left, normalize right)⟩

/-- Compact row width: one linear value and two values per product group. -/
def Grouped.width (form : Grouped) : Nat := 1 + 2 * form.groups.size

/-- Evaluate each linear factor once on the original base-field rows. -/
def Grouped.join (form : Grouped) (rows : Array (Array BF64.Word)) : Array (Array Scalar) :=
  let linear := form.linear.map (prepareBaseTerm rows.size)
  let groups := form.groups.map fun (left, right) => (left, right.map (prepareBaseTerm rows.size))
  rows.map fun row => Array.ofFn fun c : Fin form.width =>
    if c.val = 0 then evalPreparedBase linear (fun i => row[i]!)
    else
      let group := groups[(c.val - 1) / 2]!
      if (c.val - 1) % 2 = 0 then base row[group.1]!
      else evalPreparedBase group.2 (fun i => row[i]!)

/-- Endpoint values and quadratic slope from compact factor columns. -/
@[inline] def groupRow (count : Nat) (lo hi : Array Scalar) : Scalar × Scalar × Scalar := Id.run do
  let mut atZero := lo[0]!
  let mut atOne := hi[0]!
  let mut slope := zero
  for g in [:count] do
    let left := 1 + 2 * g
    let right := left + 1
    atZero := add atZero (mul lo[left]! lo[right]!)
    atOne := add atOne (mul hi[left]! hi[right]!)
    slope := add slope (mul (add lo[left]! hi[left]!) (add lo[right]! hi[right]!))
  return (atZero, atOne, slope)

/-- Three cofactor coefficients from compact state, with no sparse expression traversal. -/
def Grouped.round (form : Grouped) (rows : Array (Array Scalar))
    (equality : Array Scalar) : Vector Scalar 3 := Id.run do
  let half := rows.size / 2
  let mut p0 := zero
  let mut p1 := zero
  let mut p2 := zero
  for i in [:half] do
    let lo := rows[i]!
    let hi := rows[i + half]!
    let (atZero, atOne, slope) := groupRow form.groups.size lo hi
    p0 := add p0 (mul equality[i]! atZero)
    p1 := add p1 (mul equality[i]! (add (add atZero atOne) slope))
    p2 := add p2 (mul equality[i]! slope)
  return #v[p0, p1, p2]

end LeanVmSecurity.Prover.Bus
