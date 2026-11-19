/-
  RecursionStatement.Count.Rel.Table

  The relations of leanVM's bus seam and table sumcheck asked of a candidate, counted.
-/

module

public import RecursionStatement.Count.Rel.Bus
public import RecursionStatement.Count.Rel.KeccakZero
public import RecursionStatement.Doom.Table

/-!
# The bus seam and the table sumcheck, counted

Each definition counts the function of leanVM's `Seams` or `TableSumcheck` of the same name, on a
stack read through a counted reader:

* `claimHoldsC`: a column claim (`ColumnClaim.Holds`), the column read and its extension;
* `formEvalC`: a form at a point (`Form.eval`), per term the virtual table and its extension;
* `seamBusC`: `Seam.bus`, per constraint of a sumcheck table its virtual table's extension at the
  point, per side the forms' sum against the side's total, the boundary claims, the public lines
  and the Keccak predicate;
* `tableColC`, `formulaC`, `tableClaimC`: the table sumcheck's column tables (`table`), its
  formula at a point and the columns' values there (`formula`, `rowValue`, `formAt`), and the
  running claim (`Sumcheck.claim` of `tableSummand`), the formula summed over the free
  coordinates;
* `auxStageC`, `tableRelC`: the Keccak predicate along the challenges drawn (`auxStage`), and the
  table sumcheck's stage relation (`TableSumcheck.inv` and the running claim).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.TableSumcheck
open CPoly CompPoly Recursion.Counted

@[expose] public section

variable (I : M3Instance) (cell : CellReader I)

/-- **A column claim** (`ColumnClaim.Holds`), counted: the column read cell by cell, and its
extension at the claim's point. -/
def claimHoldsC (c : ColumnClaim I) : Counted Bool := do
  let col ← ofFn (2 ^ I.κ c.col) (cell c.col)
  let e ← eval₂MleC col (algebraMap K E) c.point
  step (decide (e = c.value))

/-- **A form at a point** (`Form.eval`), counted. -/
def formEvalC {j : Fin I.ntab} (f : I.Form j) (z : Vector E (I.τ j)) : Counted E := do
  let ts ← Counted.map (fun t ↦ do
    let vt ← virtualTableC I cell j t.2.1
    let e ← evalMleValuesC vt z
    priced 1 (t.1 * e)) f
  priced (ts.length + 1) ts.sum

/-- **A sumcheck table's point** inside the table sumcheck's (`M3Instance.lowPoint`). -/
def mLowPointC (p : Vector E I.τmax) (j : I.SumcheckTables) : Counted (Vector E (I.τ j.1)) :=
  priced (I.τ j.1 + 1) (I.lowPoint p j)

/-- **`Seam.bus`**, counted. -/
def seamBusC (s : I.Stmt × BusOut I) : Counted Bool :=
  andC (forallFin I.ntab fun j ↦ if hj : I.SumcheckTable j then
      Counted.all (I.constraints j) fun C ↦ do
        let t ← virtualTableC I cell j C
        let z ← mLowPointC I s.2.point ⟨j, hj⟩
        let e ← evalMleValuesC t z
        step (decide (e = 0))
    else step true)
  (andC (forallFin 3 fun side ↦ do
      let sm ← sumFin I.ntab fun j ↦ if hj : I.SumcheckTable j then do
          let z ← mLowPointC I s.2.point ⟨j, hj⟩
          formEvalC I cell (s.2.forms side ⟨j, hj⟩) z
        else step 0
      step (decide (sm = s.2.totals side)))
    (andC (Counted.all s.2.columns.toList (claimHoldsC I cell))
      (andC (publicLinesHoldC I cell s.1) (auxC I cell))))

/-! ## The table sumcheck -/

/-- **Column `k` of the sumcheck tables** (`TableSumcheck.table`), counted: its position looked
up, the column read and lifted, and repeated on the high coordinates. -/
def tableColC (k : Fin I.tableColumns) : Counted (CMlPolynomialEval E I.τmax) := do
  let ck ← priced (I.ntab + 2) ((columnPos I).symm k)
  let col ← ofFn (2 ^ I.κ ⟨ck.1.1, ck.2⟩) (cell ⟨ck.1.1, ck.2⟩)
  priced (2 * 2 ^ I.τmax + 1)
    (repeatHigh (CMlPolynomialEval.map (algebraMap K E) col) (I.τ_le_τmax ck.1))

/-- **A form at the columns' values** (`formAt`), counted. -/
def formAtC {j : Fin I.ntab} (f : I.Form j) (e : Fin (I.width j) → E) : Counted E := do
  let ts ← Counted.map (fun p ↦ do
    let v ← eval₂C (algebraMap K E) e p.2.1
    priced 1 (p.1 * v)) f
  priced (ts.length + 1) ts.sum

/-- **What a table owes at its columns' values** (`rowValue`), counted. -/
def rowValueC (x : TableSumcheck.Data I) (t : I.SumcheckTables) (e : Fin (I.width t.1) → E) :
    Counted E := do
  let a ← sumFin (I.constraints t.1).length fun i ↦ do
    let pos ← priced (I.ntab + 2) (constraintPos I ⟨t, i⟩ : ℕ)
    let pw ← Counted.pow x.2 pos
    let ev ← eval₂C (algebraMap K E) e (I.constraints t.1)[i]
    priced 1 (pw * ev)
  let nB ← priced (I.ntab + 1) I.B
  let b ← sumFin 3 fun s ↦ do
    let pw ← Counted.pow x.2 (nB + s.val)
    let fa ← formAtC I (x.1.2.forms s t) e
    priced 1 (pw * fa)
  priced 1 (a + b)

/-- **The formula of the table sumcheck** (`formula`), counted: per sumcheck table its weight at
the point, its columns' values read off the values, and what it owes. -/
def formulaC (x : TableSumcheck.Data I) (z : Vector E I.τmax) (v : Vector E I.tableColumns) :
    Counted E :=
  sumFin I.ntab fun j ↦ if hj : I.SumcheckTable j then do
      let pw ← priced (8 * I.τmax + 1) (prodWeight (tableWeights I x.1.2.point ⟨j, hj⟩) z)
      let e ← ofFn (I.width j) fun i ↦ do
        let pos ← priced (I.ntab + 2) (columnPos I ⟨⟨j, hj⟩, i⟩)
        step v[pos]
      let rv ← rowValueC I x ⟨j, hj⟩ fun i ↦ e.get i
      priced 1 (pw * rv)
    else step 0

/-- **A weighted sum over the cube** (`weightedCubeSum`), counted: per cube point its weight, its
point and the summand. -/
def weightedCubeSumC {k : ℕ} (w : Fin k → E × E) (g : Vector E k → Counted E) : Counted E :=
  sumFin (2 ^ k) fun x ↦ do
    let cw ← priced (2 * k + 1) (cubeWeight w x)
    let p ← priced (k + 1) (boolVec x)
    let gv ← g p
    priced 1 (cw * gv)

/-- **The running claim of the table sumcheck** (`Sumcheck.claim` of `tableSummand` at unit
weights), counted: the column tables once, and per point of the free coordinates the columns'
extensions there and the formula. -/
def tableClaimC (x : TableSumcheck.Data I) (j : ℕ) (c : Vector E j) : Counted E :=
  if hj : j ≤ I.τmax then do
    let tbs ← fnC I.tableColumns (tableColC I cell)
    weightedCubeSumC (fun _ ↦ (1, 1)) fun z ↦ do
      let p ← priced (I.τmax + 1) (Sumcheck.point hj c z)
      let vs ← ofFn I.tableColumns fun k ↦ evalMleValuesC (tbs k) p
      formulaC I x p vs
  else step 0

/-- **The Keccak predicate along the challenges drawn** (`auxStage`), counted. -/
def auxStageC (ch : List E) : Counted Bool :=
  match I.keccak with
  | none => step true
  | some r => do
    let acc ← priced (2 * ch.length + 2) ((ch.drop (I.τmax - r.logSteps)).reverse)
    holdsOnC I cell r acc

/-- **The table sumcheck's stage relation** (`tableRelB`), counted: the bus phase's column claims,
the public lines, the Keccak predicate along the challenges, and the running claim. -/
def tableRelC (j : ℕ) (x : SumcheckRound.Stmt (TableSumcheck.Data I) E j) : Counted Bool :=
  andC (andC (andC (Counted.all x.1.1.2.columns.toList (claimHoldsC I cell))
      (publicLinesHoldC I cell x.1.1.1)) (auxStageC I cell x.2.1.toList)) (do
    let cl ← tableClaimC I cell x.1 j x.2.1
    step (decide (x.2.2 = cl)))

/-! ## Prices

For the sizes of `RecursionStatement/Count/Rel/Bus.lean`'s prices, statements whose forms have at
most `F` terms of price at most `Pf'`, at most `C` boundary claims, at most `TC` sumcheck columns,
and stages of at most `A` challenges on a Keccak region of at most `2^A` steps. -/

section Prices

variable (Rc T W MB : ℕ)

/-- `claimHoldsC`. -/
def claimPrice : ℕ := T * (Rc + 1) + 1 + (2 * T + 1 + (8 * T + 1)) + 1

/-- `formEvalC`. -/
def formEvalPrice (F Pf' : ℕ) : ℕ := F * (vtPrice Rc T W Pf' + (8 * T + 1) + 2) + 1 + (F + 1)

/-- `seamBusC`. -/
def seamPrice (ntab Nc Pc F Pf' C nL : ℕ) : ℕ :=
  (ntab * (Nc * (vtPrice Rc T W Pc + (T + 1) + (8 * T + 1) + 1 + 1) + 1 + 1) + 1) +
    (3 * ((ntab * ((T + 1) + formEvalPrice Rc T W F Pf' + 1) + 1) + 1 + 1) + 1) +
    (C * (claimPrice Rc T + 1) + 1) + linesPrice Rc nL + auxPrice Rc T + 4

/-- `tableColC`. -/
def tableColPrice (ntab : ℕ) : ℕ := ntab + 2 + (T * (Rc + 1) + 1) + (2 * 2 ^ MB + 1)

/-- `formAtC`. -/
def formAtPrice (F Pf' : ℕ) : ℕ := F * (Pf' + 2) + 1 + (F + 1)

/-- `rowValueC`. -/
def rowValuePrice (ntab Nc Pc F Pf' : ℕ) : ℕ :=
  (Nc * ((ntab + 2) + (2 * (ntab * Nc) + 3) + Pc + 1 + 1) + 1) + (ntab + 1) +
    (3 * ((2 * (ntab * Nc + 2) + 3) + formAtPrice F Pf' + 1 + 1) + 1) + 1

/-- `formulaC`. -/
def formulaPrice (ntab Nc Pc F Pf' : ℕ) : ℕ :=
  ntab * ((8 * MB + 1) + (W * ((ntab + 2) + 1 + 1) + 1) + rowValuePrice ntab Nc Pc F Pf' + 1 + 1) + 1

/-- `tableClaimC`. -/
def tableClaimPrice (ntab Nc Pc F Pf' TC : ℕ) : ℕ :=
  (TC * (tableColPrice Rc T MB ntab + 1) + 1) +
    (2 ^ MB * ((2 * MB + 1) + (MB + 1) +
      ((MB + 1) + (TC * (mlePrice MB + 1) + 1) + formulaPrice W MB ntab Nc Pc F Pf') + 1 + 1) + 1)

/-- `auxStageC`. -/
def auxStagePrice (A : ℕ) : ℕ := 2 * A + 2 + holdsOnPrice Rc A A

/-- `tableRelC`. -/
def tableRelPrice (ntab Nc Pc F Pf' C TC nL A : ℕ) : ℕ :=
  (C * (claimPrice Rc T + 1) + 1) + linesPrice Rc nL + auxStagePrice Rc A +
    tableClaimPrice Rc T W MB ntab Nc Pc F Pf' TC + 4

end Prices

end
end Recursion.Steps
