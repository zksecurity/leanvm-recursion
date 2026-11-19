/-
  RecursionStatement.Count.Rel.Pub

  The relations of leanVM's public-input phase asked of a candidate, counted: the program's
  claims on the stack, the public lines, the Keccak predicate along a point.
-/

module

public import RecursionStatement.Count.Rel.LeanIsa
public import RecursionStatement.Count.Rel.KeccakZero
public import LeanVM.Protocol.EndToEnd.Front.LayoutBridgeB
public import LeanVM.Protocol.EndToEnd.Claims

/-!
# The public-input phase's relations, counted

* `eqStackHoldsC μ pt v q`: a stack claim with the equality weight at `pt` (`StackClaim.Holds`
  of `(eqEval pt ·, v)`), per position of the stack its Boolean point, the weight (`eqEval`, three
  operations per coordinate) and a product;
* `wireHoldsC`: a claim of the program on a candidate (`WireHolds`): on a `KECCAK` output lane,
  the lane's column read cell by cell and its extension at the claim's point; on any other column,
  the column's placement looked up and the stack claim at its point on the stack, of which only
  the first `stackLog` coordinates are read;
* `claimsHoldC`: every claim of a list; `pubLinesC`, `auxLeanIsaC`: `PublicLinesHold` and
  `auxAt` on the leanISA reader.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open CompPoly Recursion.Counted

@[expose] public section

/-- **A stack claim with an equality weight**, counted: per position its Boolean point, the
weight, the cell and a product; the sum against the claimed value. -/
def eqStackHoldsC (μ : ℕ) (pt : List E) (v : E) (q : Column μ) : Counted Bool := do
  let s ← sumFin (2 ^ μ) fun x ↦ do
    let b ← priced (μ + 1) (boolPoint μ x)
    let w ← priced (3 * μ + 2) (eqEval pt b)
    priced 3 (w * ofK (q.values.getD x 0))
  step (decide (s = v))

variable (prog : LeanIsaProgram) (s : Sizes)

/-- **A claim of the program on a candidate** (`WireHolds`), counted, the stack order `so`
given. -/
def wireHoldsC (so : List Col) (q : Column (verifierLayout prog s).stackLog)
    (c : Verifier.ColumnClaim) : Counted Bool := do
  let o ← priced 26 (decide (c.column ∈ keccakOutputColumns))
  if o then do
    tick (s.τ 5 + 2)
    if hl : c.point.length = s.τ 5 then do
      let col ← ofFn (2 ^ s.τ 5) fun x ↦ leanIsaCellC prog s so (toI prog s q)
        (outCol ⟨(c.column - 113) % 25, Nat.mod_lt _ (by norm_num)⟩) x
      let e ← eval₂MleC col (algebraMap K E)
        (⟨c.point.toArray, by simpa using hl⟩ : Vector E (s.τ 5))
      step (decide (e = c.value))
    else step false
  else do
    let pl ← priced 167 ((verifierLayout prog s).placement c.column)
    let pt ← priced (2 * (verifierLayout prog s).stackLog + 2)
      ((pl.stackPoint c.point (verifierLayout prog s).stackLog).take
        (verifierLayout prog s).stackLog)
    eqStackHoldsC (verifierLayout prog s).stackLog pt c.value q

/-- **Every claim of a list**, counted. -/
def claimsHoldC (so : List Col) (cl : List Verifier.ColumnClaim)
    (q : Column (verifierLayout prog s).stackLog) : Counted Bool :=
  Counted.all cl (wireHoldsC prog s so q)

/-- **`PublicLinesHold`** on a candidate, counted. -/
def pubLinesC (so : List Col) (input : PublicInput) (q : Column (verifierLayout prog s).stackLog) :
    Counted Bool :=
  publicLinesHoldC (leanIsaInstance prog s) (leanIsaCellC prog s so (toI prog s q)) input

/-- **`auxAt`** on a candidate, counted. -/
def auxLeanIsaC (so : List Col) (p : List E) (q : Column (verifierLayout prog s).stackLog) :
    Counted Bool :=
  auxAtC (leanIsaInstance prog s) (leanIsaCellC prog s so (toI prog s q)) p

/-- **The price of a claim on a candidate**: an output lane's column of at most `2^30` cells and
its extension, or a stack claim over at most `2^30` positions. -/
def wirePrice : ℕ :=
  26 + (32 + (2 ^ 30 * (cellPrice + 1) + 1 + (2 * 2 ^ 30 + 1 + mlePrice 30) + 1) +
    (167 + 62 + (2 ^ 30 * (31 + 92 + 3 + 3) + 1 + 1)))

/-- **The public-input phase's relations on a candidate**, at most `L` claims: the claims, the
public lines and the Keccak predicate along the point. -/
def pubCandPrice (L : ℕ) : ℕ :=
  L * (wirePrice + 1) + 1 + linesPrice cellPrice 3 + (30 + 20 + holdsOnPrice cellPrice 30 30) + 3

/-- **The output lanes' claims at the point** (`outLanesB`), at most `545` claims. -/
def outLanesPrice : ℕ := 31 + (25 * (545 * (33 + 1) + 1 + 1) + 1)

end
end Recursion.Steps
