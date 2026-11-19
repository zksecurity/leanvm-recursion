/-
  RecursionStatement.Count.Rel.KeccakZero

  The Keccak predicate along bound coordinates (`HoldsOn`, `auxAt`), counted, on a stack read
  through a counted reader.
-/

module

public import RecursionStatement.Count.Rel.M3
public import LeanVM.Protocol.Spine.KeccakZero

/-!
# The Keccak predicate along a point, counted

Each definition counts the function of `LeanVM/Protocol/Spine/KeccakZero.lean` of the same name:

* `eqAtC`: `eqAt acc w`, five operations per coordinate;
* `deltaC`: a lane's difference at a step, the input state read and its first segment, the
  committed word read;
* `foldHiC`: the table folded on its high coordinates, a weight and a difference per index;
* `zeroOnHiC`, `holdsOnC`, `auxAtC`: the zero test on every low index, every lane, the Keccak
  region.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Recursion.Counted

@[expose] public section

/-- **`eqAt acc w`**: per coordinate a bit of `w`, a choice, a subtraction and a product. -/
def eqAtC (acc : List E) (w : ℕ) : Counted E := priced (5 * acc.length + 1) (KeccakZero.eqAt acc w)

/-- **`foldHi`**, counted, for a counted table `δ`. -/
def foldHiC (δ : ℕ → Counted E) (n : ℕ) (acc : List E) (v : ℕ) : Counted E :=
  sumRange (2 ^ acc.length) fun w ↦ do
    let e ← eqAtC acc w
    let d ← δ (v + 2 ^ (n - acc.length) * w)
    priced 4 (e * d)

/-- **`ZeroOnHi`**, counted: the low indices listed, and the fold tested at each. -/
def zeroOnHiC (δ : ℕ → Counted E) (acc : List E) (n : ℕ) : Counted Bool := do
  let vs ← Counted.range (2 ^ (n - acc.length))
  Counted.all vs fun v ↦ do
    let f ← foldHiC δ n acc v
    step (decide (f = 0))

variable (I : M3Instance) (cell : CellReader I)

/-- **A lane's difference at a step** (`KeccakRegion.delta`), counted: the input state, its first
segment, the committed word. -/
def deltaC (r : KeccakRegion I.toShape) (l : Fin 25) (x : ℕ) : Counted E :=
  if hx : x < 2 ^ r.logSteps then do
    let st ← stateC I cell r 0 ⟨x, hx⟩
    let seg ← keccakSegmentC 0 st
    let w ← wordC I cell r (25 + l) ⟨x, hx⟩
    priced 4 (ofK (stateLanes seg l) - ofK w)
  else step 0

/-- **`KeccakRegion.HoldsOn`**, counted. -/
def holdsOnC (r : KeccakRegion I.toShape) (acc : List E) : Counted Bool :=
  forallFin 25 fun l ↦ zeroOnHiC (deltaC I cell r l) acc r.logSteps

/-- **`auxAt`**, counted: the point's coordinates taken, and the region's predicate along them. -/
def auxAtC (p : List E) : Counted Bool :=
  match I.keccak with
  | none => step true
  | some r => do
    let acc ← priced (min r.logSteps I.τmax + 20) (p.take (min r.logSteps I.τmax))
    holdsOnC I cell r acc

/-- **The price of `holdsOnC`** on a region of `2^n` steps, a reader of at most `Rc` steps a cell,
`a` bound coordinates. -/
def holdsOnPrice (Rc n a : ℕ) : ℕ :=
  25 * (2 ^ n + 1 + (2 ^ n * (5 * a + statePrice Rc + segmentPrice + Rc + 15) + 1) + 1) + 1

end
end Recursion.Steps
