/-
  RecursionStatement.Count.Rel.Ring

  The program's column claims on a candidate (`ColumnClaimsHold`) and ring switching's alive
  condition (`RingAlive`), counted.
-/

module

public import RecursionStatement.Count.Rel.Pub
public import LeanVM.Protocol.EndToEnd.Front.RingSwitch
public import LeanVM.Protocol.EndToEnd.Front.KeccakLayout

/-!
# The column claims and ring switching, counted

* `stackClaimC`, `columnClaimsHoldC`: a column claim on the stack (`StackClaim.Holds` of
  `ColumnClaim.stackClaim`), its placement looked up and its stack claim at the point's first
  `stackLog` coordinates (`eqStackHoldsC`); every claim of a list;
* `sliceExtC`, `ringErrC`, `frobMapC`: a bit slice of `QKECCAK` extended at a point, a slice's
  error, the staged Frobenius map (a stage a power `a^(2^s)` by squaring and two operations);
* `ringAliveC`: `RingAlive`, the column claims, then the `64` slices' errors mapped by the
  stages of the coefficients drawn, and per remaining index `k` their twisted sum
  `Σ_i g^i·b_i^(2^k)` against zero.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Ring
open LeanVM.Protocol.KeccakGkr
open Recursion.Counted

@[expose] public section

/-- **A column claim on the stack**, counted: the placement, the point's first `stackLog`
coordinates on the stack, and the stack claim. -/
def stackClaimC (layout : Verifier.Layout) (c : ColumnClaim) (q : Column layout.stackLog) :
    Counted Bool := do
  let pl ← priced 167 (layout.placement c.column)
  let pt ← priced (2 * layout.stackLog + 2)
    ((pl.stackPoint c.point layout.stackLog).take layout.stackLog)
  eqStackHoldsC layout.stackLog pt c.value q

/-- **`ColumnClaimsHold`, counted.** -/
def columnClaimsHoldC (layout : Verifier.Layout) (cs : List ColumnClaim)
    (q : Column layout.stackLog) : Counted Bool :=
  Counted.all cs fun c ↦ stackClaimC layout c q

/-- **A bit slice extended at a point** (`sliceExt`), counted, the words read by `col`. -/
def sliceExtC (h : ℕ) (col : ℕ → Counted K) (pt : List E) (i : ℕ) : Counted E :=
  sumRange (2 ^ (h + 6)) fun n ↦ do
    let e ← priced (5 * pt.length + 1) (KeccakGkr.eqAt pt n)
    let w ← col n
    priced 3 (e * bitE (w.toBitVec.getLsbD i))

/-- **A slice's error** (`ringErr`), counted. -/
def ringErrC (h : ℕ) (col : ℕ → Counted K) (pt sv : List E) (i : Fin 64) : Counted E := do
  let x ← Counted.getD sv i 0
  let e ← sliceExtC h col pt i
  step (x - e)

/-- **The staged Frobenius map** (`frobMap`), counted: per stage `a^(2^s)` by squaring, a product
and a sum. -/
def frobMapC : List (ℕ × E) → E → Counted E
  | [], a => step a
  | (s, f) :: st, a => do
    let e ← Counted.pow 2 s
    let p ← Counted.pow a e
    let a' ← priced 2 (a + f * p)
    frobMapC st a'

/-- **`RingAlive`, counted.** -/
def ringAliveC (layout : Verifier.Layout) (claims : List ColumnClaim) (h₅ : ℕ) (pt sv acc : List E)
    (q : Column layout.stackLog) : Counted Bool :=
  Steps.andC (columnClaimsHoldC layout claims q) (do
    let off ← priced 167 (layout.placement qkeccak).index
    let st ← priced (min acc.length 6 + 7) (stagesOf acc)
    let bs ← ofFn 64 fun i ↦ do
      let e ← ringErrC h₅ (fun n ↦ priced 2 (q.values.toArray.getD (off + n) 0)) pt sv i
      frobMapC st e
    let n ← Counted.pow 2 (6 - acc.length)
    let ks ← Counted.range n
    Counted.all ks fun k ↦ do
      let s ← sumFin 64 fun i ↦ do
        let w ← Counted.pow g i.val
        let e ← Counted.pow 2 k
        let p ← Counted.pow (bs.get i) e
        priced 3 (algebraMap K E w * p)
      step (decide (s = 0)))

/-- **A column claim on a stack of at most `30` variables.** -/
def stackClaimPrice : ℕ := 167 + 62 + (2 ^ 30 * (4 * 30 + 7) + 1 + 1)

/-- **`ringAliveC`** on at most `550` claims, a point of at most `36` coordinates, a slice table
of at most `2^30` words, at most `6` coefficients. -/
def ringAlivePrice : ℕ :=
  550 * (stackClaimPrice + 1) + 1 +
    (167 + 13 + (64 * (64 + (2 ^ 30 * (5 * 36 + 1 + 2 + 3 + 1) + 1) + 1 + 6 * 160 + 1 + 1) + 1) +
      15 + 66 + 64 * (64 * (15 + 15 + 129 + 3 + 1) + 1 + 1 + 1) + 1) + 1

/-- **The Keccak reduction's column claims on a candidate**: the claims off the output lanes
filtered from at most `550`, and their stack claims. -/
def keccakColPrice : ℕ := 550 * (26 + 1) + 1 + (550 * (stackClaimPrice + 1) + 1)

/-- **A relation of the Keccak reduction or ring switching on a candidate.** -/
def keccakRelPrice : ℕ := keccakColPrice + ringAlivePrice

end
end Recursion.Steps
