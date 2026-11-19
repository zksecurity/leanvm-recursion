/-
  RecursionStatement.Count.Rel.M3

  The relation the oracle protocol proves knowledge of (`M3Holds`), counted, on a stack read
  through a counted reader.
-/

module

public import RecursionStatement.Count.Rel.Poly
public import LeanVM.Protocol.Spine.Instance

/-!
# `M3Holds`, counted

A stack is read through a counted reader (`CellReader I`): the cell of a column at a row, with its
steps. Each definition counts the clause of `M3Holds` of the same name, on the instance's boundary
blocks `bd` (whose known columns are tables the caller has built):

* `constraintsVanishC`: per table, constraint and row, the row read and the constraint evaluated
  (`eval₂C`), and the test;
* `balancedC`: the pushed and pulled tuples (`tuplesC`: per flush and executed row the sixteen
  polynomials on the row read, per boundary block and row its coordinates), and the permutation
  test `isPermC`, Lean's `List.isPerm` with a comparison of two tuples at `17` steps: per pushed
  tuple a pass over the pulled ones to find it and one to erase it, quadratic in the number of
  tuples;
* `countsNonzeroC`, `publicLinesHoldC`: per count cell of an executed row, per public line;
* `auxC`: per step of the Keccak region, its two states read (`stateC`) and the first segment of
  the permutation on one (`keccakSegmentC`), twelve rounds of Keccak-f[1600] at
  `keccakRoundPrice` each, the operations of `Keccak.round` on the state's `25` words.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol CPoly CompPoly Recursion.Counted

@[expose] public section

/-- **A counted reader** of a stack of the instance `I`: the cell of a column at a row. -/
abbrev CellReader (I : M3Instance) : Type := (c : I.ColumnId) → Fin (2 ^ I.κ c) → Counted K

/-- **The steps of a Keccak-f[1600] round** (`Keccak.round`): the column parities, θ, ρ and π,
χ and ι on the state's `25` words, at most `1000` word operations, reads and writes. -/
def keccakRoundPrice : ℕ := 1000

/-- **The steps of a segment** of Keccak-f[1600]: its twelve rounds, and the round constants
listed. -/
def segmentPrice : ℕ := 12 * keccakRoundPrice + 50

/-- **A segment of Keccak-f[1600]**, at `segmentPrice`. -/
def keccakSegmentC (m : ℕ) (a : KeccakState) : Counted KeccakState :=
  priced segmentPrice (keccakSegment m a)

/-- **`List.isPerm`, counted**, a comparison of two elements at `w` steps: per element of the
first list, a pass over the second to find it, and one to erase it. -/
def isPermC {α : Type} [BEq α] (w : ℕ) : List α → List α → Counted Bool
  | [], l₂ => step l₂.isEmpty
  | a :: l₁, l₂ => do
    let c ← priced (w * l₂.length + 1) (l₂.contains a)
    if c then do
      let l₂' ← priced (w * l₂.length + 1) (l₂.erase a)
      isPermC w l₁ l₂'
    else step false

/-- **A state against the first segment of another**, counted: both states, the segment, and a
comparison of the `25` words. -/
def segTestC (A B : Counted KeccakState) : Counted Bool := do
  let a ← A
  let b ← B
  let b' ← keccakSegmentC 0 b
  priced 26 (decide (a = b'))

variable (I : M3Instance) (cell : CellReader I)

/-- **Row `x` of table `j`**, a cell read per column. -/
def rowC (j : Fin I.ntab) (x : Fin (2 ^ I.τ j)) : Counted (Vector K (I.width j)) :=
  ofFn (I.width j) fun i ↦ cell ⟨j, i⟩ x

/-- A polynomial over `K` at a row. -/
def evalAtC {m : ℕ} (P : CMvPolynomial m K) (r : Vector K m) : Counted K :=
  eval₂C (RingHom.id K) (fun i ↦ r.get i) P

/-- **`ConstraintsVanish`, counted.** -/
def constraintsVanishC : Counted Bool :=
  forallFin I.ntab fun j ↦ Counted.all (I.constraints j) fun C ↦
    forallFin (2 ^ I.τ j) fun x ↦ do
      let r ← rowC I cell j x
      let v ← evalAtC C r
      step (decide (v = 0))

/-- **The executed rows of table `j`**: the rows listed, and a test per row. -/
def executedC (j : Fin I.ntab) : Counted (List (Fin (2 ^ I.τ j))) := do
  let xs ← priced (2 ^ I.τ j + 1) (List.finRange (2 ^ I.τ j))
  Counted.filter (fun x ↦ step (decide (x.val < I.rows j))) xs

/-- **The flushed tuples of one side**, counted. -/
def flushTuplesC (s : Side) : Counted (List (Vector K 16)) :=
  flatMap (fun j ↦ do
    let fs ← Counted.filter (fun f ↦ step (decide (f.1 = s))) (I.flushes j)
    let ex ← executedC I j
    flatMap (fun f ↦ Counted.map (fun x ↦ do
        let r ← rowC I cell j x
        ofFn 16 fun k ↦ evalAtC (f.2.get k) r) ex) fs) (List.finRange I.ntab)

/-- **A boundary coordinate at a row**, counted: a constant, a cell of a known table, or a cell
read off the stack. -/
def coordCellC {κ : ℕ} : Coord I.toShape κ → Fin (2 ^ κ) → Counted K
  | .const c, _ => step c
  | .known col, x => step (col.values.get x)
  | .committed c h, x => cell c (Fin.cast (congrArg (2 ^ ·) h.symm) x)

/-- **The boundary tuples of one side**, counted, on the boundary blocks `bd`. -/
def boundaryTuplesC (bd : List (BoundaryBlock I.toShape)) (s : Side) :
    Counted (List (Vector K 16)) := do
  let bs ← Counted.filter (fun b ↦ step (decide (b.side = s))) bd
  flatMap (fun b ↦ do
    let xs ← priced (2 ^ b.κ + 1) (List.finRange (2 ^ b.κ))
    Counted.map (fun x ↦ ofFn 16 fun k ↦ coordCellC I cell (b.coords.get k) x) xs) bs

/-- **The tuples of one side**, counted. -/
def tuplesC (bd : List (BoundaryBlock I.toShape)) (s : Side) : Counted (List (Vector K 16)) := do
  let a ← flushTuplesC I cell s
  let b ← boundaryTuplesC I cell bd s
  Counted.append a b

/-- **`Balanced`, counted**: the two sides' tuples, and the permutation test. -/
def balancedC (bd : List (BoundaryBlock I.toShape)) : Counted Bool := do
  let a ← tuplesC I cell bd .push
  let b ← tuplesC I cell bd .pull
  isPermC 17 a b

/-- **`CountsNonzero`, counted.** -/
def countsNonzeroC : Counted Bool :=
  forallFin I.ntab fun j ↦ Counted.all (I.counts j) fun i ↦
    forallFin (2 ^ I.τ j) fun x ↦ do
      tick 1
      if x.val < I.rows j then do
        let v ← cell ⟨j, i⟩ x
        step (decide (v ≠ 0))
      else step true

/-- **`PublicLinesHold`, counted**: the lines listed, and per line its two cells. -/
def publicLinesHoldC (input : I.Stmt) : Counted Bool := do
  let ls ← priced (I.nLines + 1) (I.publicLines input).toList
  Counted.all ls fun l ↦ do
    let a ← cell l.col ⟨0, Nat.two_pow_pos _⟩
    let b ← cell l.col ⟨1, Nat.one_lt_two_pow l.pos.ne'⟩
    step (decide (a = l.cell0 ∧ b = l.cell1))

/-- **A word of the Keccak region**, counted: the region's cell at its slot, `0` past the end. -/
def wordC (r : KeccakRegion I.toShape) (slot : ℕ) (x : Fin (2 ^ r.logSteps)) : Counted K :=
  if h : x.val + 2 ^ r.logSteps * slot < 2 ^ I.κ r.col then cell r.col ⟨_, h⟩ else step 0

/-- **The state a slot range of the Keccak region holds at a step**, counted. -/
def stateC (r : KeccakRegion I.toShape) (base : ℕ) (x : Fin (2 ^ r.logSteps)) :
    Counted KeccakState :=
  ofFn 25 fun l ↦ do
    let w ← wordC I cell r (base + l) x
    step w.lane

/-- **`KeccakRegion.Holds`, counted**: per step, the two states and the first segment. -/
def regionHoldsC (r : KeccakRegion I.toShape) : Counted Bool :=
  forallFin (2 ^ r.logSteps) fun x ↦ segTestC (stateC I cell r 25 x) (stateC I cell r 0 x)

/-- **`aux`, counted.** -/
def auxC : Counted Bool :=
  match I.keccak with
  | none => step true
  | some r => regionHoldsC I cell r

/-- **`M3Holds`, counted**, on the boundary blocks `bd`. -/
def m3HoldsC (bd : List (BoundaryBlock I.toShape)) (input : I.Stmt) : Counted Bool :=
  andC (constraintsVanishC I cell) (andC (balancedC I cell bd) (andC (countsNonzeroC I cell)
    (andC (publicLinesHoldC I cell input) (auxC I cell))))

/-! ## Prices

The prices of the counted clauses, for a reader of at most `Rc` steps a cell, tables of at most
`T` rows and `W` columns, at most `ntab` tables, `Nc` constraints of price at most `Pc`, `Nf`
flushes of coordinates of price at most `Pf` and `Nk` count columns per table, `Nb` boundary
blocks of at most `T` rows, `nL` public lines and a Keccak region of at most `T` steps. -/

section Prices

variable (Rc T W : ℕ)

/-- A row read. -/
def rowPrice : ℕ := W * (Rc + 1) + 1

/-- `constraintsVanishC`. -/
def constraintsPrice (ntab Nc Pc : ℕ) : ℕ :=
  ntab * (Nc * (T * (rowPrice Rc W + Pc + 2) + 2) + 2) + 1

/-- One table's flushed tuples. -/
def flushPartPrice (Nf Pf : ℕ) : ℕ :=
  2 * Nf + 1 + (3 * T + 2) + (Nf * (T * (rowPrice Rc W + 16 * (Pf + 1) + 3) + 1 + T + 1) + 1)

/-- `flushTuplesC`. -/
def flushTuplesPrice (ntab Nf Pf : ℕ) : ℕ :=
  ntab * (flushPartPrice Rc T W Nf Pf + Nf * T + 1) + 1

/-- `boundaryTuplesC`. -/
def boundaryTuplesPrice (Nb : ℕ) : ℕ :=
  2 * Nb + 1 + (Nb * (T + 1 + (T * (16 * (Rc + 2) + 2) + 1) + T + 1) + 1)

/-- The number of tuples of one side. -/
def tuplesLen (ntab Nf Nb : ℕ) : ℕ := ntab * (Nf * T) + Nb * T

/-- `tuplesC`. -/
def tuplesPrice (ntab Nf Pf Nb : ℕ) : ℕ :=
  flushTuplesPrice Rc T W ntab Nf Pf + boundaryTuplesPrice Rc T Nb + (ntab * (Nf * T) + 1)

/-- **The permutation test** on two lists of at most `L` tuples: quadratic in `L`. -/
def permPrice (L : ℕ) : ℕ := L * (2 * (17 * L + 1) + 1) + 1

/-- `balancedC`. -/
def balancedPrice (ntab Nf Pf Nb : ℕ) : ℕ :=
  2 * tuplesPrice Rc T W ntab Nf Pf Nb + permPrice (tuplesLen T ntab Nf Nb)

/-- `countsNonzeroC`. -/
def countsPrice (ntab Nk : ℕ) : ℕ := ntab * (Nk * (T * (Rc + 3) + 2) + 2) + 1

/-- `publicLinesHoldC`. -/
def linesPrice (nL : ℕ) : ℕ := nL + 1 + (nL * (2 * Rc + 3) + 1)

/-- `stateC`. -/
def statePrice : ℕ := 25 * (Rc + 3) + 1

/-- `auxC`. -/
def auxPrice : ℕ := T * (2 * statePrice Rc + segmentPrice + 27) + 1 + 1

/-- **`m3HoldsC`.** -/
def m3Price (ntab Nc Pc Nf Pf Nk Nb nL : ℕ) : ℕ :=
  constraintsPrice Rc T W ntab Nc Pc + balancedPrice Rc T W ntab Nf Pf Nb +
    countsPrice Rc T ntab Nk + linesPrice Rc nL + auxPrice Rc T + 4

end Prices

end
end Recursion.Steps
