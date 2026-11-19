/-
  RecursionStatement.Count.Rel.Bus

  The relations of leanVM's bus phase asked of a candidate, counted: the leaf stacks, the riders,
  the relations after the challenges, at the GKR walk's input and output, and along its layers.
-/

module

public import RecursionStatement.Count.Rel.M3
public import RecursionStatement.Doom.Relations

/-!
# The bus phase's relations, counted

A candidate's stack is read through a counted reader (`CellReader I`). Each definition counts the
function of leanVM's `Bus`, `Gkr` or `CompPoly` bridge of the same name:

* `tupleC`, `leafC`: a block's tuple at a row (the boundary block's coordinates, the flush's
  sixteen polynomials on the row read, a count cell) and its leaf `β − π_α(t)`, the fingerprint
  `π_α` (`fingerprintC`) its sixteen weights `eq(α, i)` and an inner product;
* `stackAtC`, `sideLeavesC`: the blocks' offsets (a power of two per block before each), and per
  cell of the stack the sum over the blocks of the cell in its window (`Blocks.stackAt`); a side's
  blocks sorted (`sortPrice`), each block's leaves tabulated, and the stack;
* `virtualTableC`, `ridersC`: a constraint's virtual table, the row read and the constraint
  evaluated per row; the constraint riders and the public lines' rider;
* `afterChallengeC`, `relInC`, `relOutC`: the three leaf products, the constraints, the public lines
  and the Keccak predicate; every rider zero and the roots; the leaves' and riders' extensions at
  the point;
* `famRelC`, `childRelC`: a layer's sumcheck relation (the tracker's predicate on the riders,
  `RestrictedZero` per completion, and the eq-weighted partial sum of the summand, the trees'
  levels below tabulated, `layerTableC`, and per point of the restricted cube the descendants'
  extensions) and the relation after the descendants' values (their differences with the honest
  ones zero on the combination challenges).

A function of a fixed number of field operations, or a pass over a short vector (a point's
coordinates, a level of a product tree), is priced by its operation count.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol CPoly CompPoly Recursion.Counted

@[expose] public section

/-- **A function on `Fin n`**, tabulated: the values, a step per value, and one. -/
def fnC {α : Type} (n : ℕ) (f : Fin n → Counted α) : Counted (Fin n → α) :=
  ⟨fun i ↦ (f i).val, ∑ i, ((f i).steps + 1) + 1⟩

/-- **A dependent function on `Fin n`**, tabulated. -/
def depFnC {n : ℕ} {β : Fin n → Type} (f : (b : Fin n) → Counted (β b)) :
    Counted ((b : Fin n) → β b) :=
  ⟨fun b ↦ (f b).val, ∑ b, ((f b).steps + 1) + 1⟩

/-- **The fingerprint of a tuple** (`fingerprint`): the sixteen weights `eq(α, i)`, four factors
each, and the inner product, at most `200` field operations. -/
def fingerprintC (α : Fin 4 → E) (t : Vector K 16) : Counted E := priced 200 (fingerprint α t)

/-- **A row polynomial at a row given cell by cell.** -/
def evalFnC {m : ℕ} (P : CMvPolynomial m K) (r : Fin m → K) : Counted K := eval₂C (RingHom.id K) r P

/-! ## Blocks and stacks -/

/-- **The offset `Σ_{c<k} 2^{size c}`** of a block layout, a power of two by squaring per
block. -/
def offsetNatC (B : Blocks) (k : ℕ) : Counted ℕ :=
  sumRange k fun c ↦ if h : c < B.n then Counted.pow 2 (B.size ⟨c, h⟩) else step 0

/-- **`Blocks.stackAt`, counted**: the total and the blocks' offsets and heights, then per cell
of the stack the sum over the blocks of the cell in the block's window. -/
def stackAtC {R : Type} [CommRing R] (B : Blocks) (t : B.Tables R) (μ : ℕ) (pad : R) :
    Counted (CMlPolynomialEval R μ) := do
  let tot ← offsetNatC B B.n
  let offs ← fnC B.n fun b ↦ offsetNatC B b.val
  let hs ← fnC B.n fun b ↦ Counted.pow 2 (B.size b)
  ofFn (2 ^ μ) fun x ↦
    if tot ≤ x.val then step pad
    else sumFin B.n fun b ↦
      priced 4 (if offs b ≤ x.val ∧ x.val < offs b + hs b then ((t b)[x.val - offs b]?).getD 0
        else 0)

variable (I : M3Instance) (cell : CellReader I)

/-! ## Leaves -/

/-- **A boundary block's tuple at a row**, counted: its sixteen coordinates. -/
def tupleBoundaryC (b : BoundaryBlock I.toShape) (x : Fin (2 ^ b.κ)) : Counted (Vector K 16) :=
  ofFn 16 fun k ↦ coordCellC I cell (b.coords.get k) x

/-- **A flush's tuple at a row**, counted: the row read, and the sixteen polynomials on it. -/
def tupleFlushC (j : Fin I.ntab) (f : Fin (I.flushes j).length) (x : Fin (2 ^ I.τ j)) :
    Counted (Vector K 16) := do
  let r ← rowC I cell j x
  ofFn 16 fun k ↦ evalAtC ((Bus.flushPolys j f).get k) r

/-- **A block's tuple at a row**, counted. -/
def tupleC : (src : Bus.Source I) → Fin (2 ^ src.κ) → Counted (Vector K 16)
  | .boundary b, x => tupleBoundaryC I cell b x
  | .flush j f, x => tupleFlushC I cell j f x
  | .count j c, x => do
    let v ← cell ⟨j, c⟩ x
    priced 17 (Vector.ofFn fun i : Fin 16 ↦ if i.val = 0 then v else 0)

/-- **A flush's tuple on its table's padding row**, counted. -/
def padTupleC (j : Fin I.ntab) (f : Fin (I.flushes j).length) : Counted (Vector K 16) :=
  ofFn 16 fun k ↦ evalFnC ((Bus.flushPolys j f).get k) (I.padRow j)

/-- **A boundary block's leaf at a row**, counted. -/
def leafBoundaryC (α : Fin 4 → E) (β : E) (b : BoundaryBlock I.toShape) (x : Fin (2 ^ b.κ)) :
    Counted E := do
  let t ← tupleBoundaryC I cell b x
  let fp ← fingerprintC α t
  step (β - fp)

/-- **A flush's leaf at a row**, counted. -/
def leafFlushC (α : Fin 4 → E) (β : E) (j : Fin I.ntab) (f : Fin (I.flushes j).length)
    (x : Fin (2 ^ I.τ j)) : Counted E := do
  let t ← tupleFlushC I cell j f x
  let fp ← fingerprintC α t
  let pt ← padTupleC I j f
  let fp' ← fingerprintC α pt
  priced 6 (β - fp + Bus.padInd j x * (1 - (β - fp')))

/-- **A count column's leaf at a row**, counted. -/
def leafCountC (j : Fin I.ntab) (c : Fin (I.width j)) (x : Fin (2 ^ I.τ j)) : Counted E := do
  let v ← cell ⟨j, c⟩ x
  priced 6 (ofK v + Bus.padInd j x * (1 - ofK (I.padRow j c)))

/-- **A block's leaf at a row**, counted (`Source.leaf`). -/
def leafC (α : Fin 4 → E) (β : E) : (src : Bus.Source I) → Fin (2 ^ src.κ) → Counted E
  | .boundary b, x => leafBoundaryC I cell α β b x
  | .flush j f, x => leafFlushC I cell α β j f x
  | .count j c, x => leafCountC I cell j c x

/-- **The number of blocks of the instance's sides**, at most: its boundary blocks, flushes and
count columns. -/
def srcCount : ℕ :=
  I.boundary.length + ((List.finRange I.ntab).map fun j ↦ (I.flushes j).length + (I.counts j).length).sum

/-- **A side's blocks listed and sorted** (`sources`, `sorted`): a pass over the instance's
blocks, and a merge sort, at most a comparison per pair. -/
def sortPrice : ℕ := (srcCount I + 1) ^ 2

/-- **A side's leaf stack**, counted (`sideLeaves`): the side's blocks sorted, each block's
leaves, and the stack. -/
def sideLeavesC (k : Fin 3) (α : Fin 4 → E) (β : E) : Counted (CMlPolynomialEval E I.μBus) := do
  tick (sortPrice I)
  let t ← depFnC fun b : Fin (Bus.blocks I k).n ↦
    ofFn (2 ^ (Bus.blocks I k).size b) fun x ↦ leafC I cell α β ((Bus.sorted I k)[b]) x
  stackAtC (Bus.blocks I k) t I.μBus 1

/-- **The three leaf stacks** (`Bus.leaves`), counted. -/
def leavesC (x : Bus.Data I) : Counted (Fin 3 → CMlPolynomialEval E I.μBus) :=
  fnC 3 fun k ↦ sideLeavesC I cell k x.2.1 x.2.2

/-- **A side's leaf product**, counted. -/
def leafProdC (k : Fin 3) (α : Fin 4 → E) (β : E) : Counted E := do
  let L ← sideLeavesC I cell k α β
  prodFin (2 ^ I.μBus) fun x ↦ step L[x]

/-! ## Riders -/

/-- **A row polynomial's virtual table** (`virtualTable`), counted: per row, the row read, the
polynomial evaluated, and the lift. -/
def virtualTableC (j : Fin I.ntab) (P : CMvPolynomial (I.width j) K) :
    Counted (CMlPolynomialEval E (I.τ j)) :=
  ofFn (2 ^ I.τ j) fun x ↦ do
    let r ← rowC I cell j x
    let v ← evalAtC P r
    step (ofK v)

/-- **The constraint riders** (`constraintRiders`), counted. -/
def constraintRidersC : Counted (List (Σ τ : Fin (I.μBus + 1), CMlPolynomialEval E τ)) :=
  flatMap (fun j ↦ if hj : I.τ j ≤ I.μBus then
      Counted.map (fun C ↦ do
        let t ← virtualTableC I cell j C
        step (⟨⟨I.τ j, Nat.lt_succ_of_le hj⟩, t⟩ : Σ τ : Fin (I.μBus + 1), CMlPolynomialEval E τ))
        (I.constraints j)
    else step []) (List.finRange I.ntab)

/-- **The public lines' rider** (`linesRider`), counted. -/
def linesRiderC (input : I.Stmt) : Counted (Σ τ : Fin (I.μBus + 1), CMlPolynomialEval E τ) := do
  let a ← publicLinesHoldC I cell input
  let b ← auxC I cell
  step ⟨⟨0, Nat.succ_pos _⟩, #v[if a = true ∧ b = true then 0 else 1]⟩

/-- **The riders** (`Bus.riders`), counted. -/
def ridersC (input : I.Stmt) : Counted (List (Σ τ : Fin (I.μBus + 1), CMlPolynomialEval E τ)) := do
  let cr ← constraintRidersC I cell
  let lr ← linesRiderC I cell input
  Counted.append cr [lr]

/-! ## Riders' tests -/

/-- **`RidersZero`**, counted: every cell of every rider. -/
def ridersZeroC {μ : ℕ} (rs : List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)) : Counted Bool :=
  Counted.all rs fun r ↦ forallFin (2 ^ (r.1 : ℕ)) fun i ↦ step (decide (r.2[i] = 0))

/-- **`RestrictedZero`**, counted: per completion of the partial point, its point and the table's
extension there. -/
def restrictedZeroC {n : ℕ} (t : CMlPolynomialEval E n) (σ : Partial E) : Counted Bool :=
  forallFin (2 ^ n) fun b ↦ do
    let p ← priced (2 * n + 1) (σ.point b)
    let e ← evalMleValuesC t p
    step (decide (e = 0))

/-- **`RidersZeroOn`**, counted. -/
def ridersZeroOnC {μ : ℕ} (rs : List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)) (σ : Partial E) :
    Counted Bool :=
  Counted.all rs fun r ↦ restrictedZeroC r.2 σ

/-! ## The phase's relations -/

/-- **The relation after the challenges** (`afterChallenge`), counted: the three leaf products,
and `M3Holds`'s constraints, public lines and Keccak predicate. -/
def afterChallengeC (x : Bus.Data I) : Counted Bool := do
  let p0 ← leafProdC I cell 0 x.2.1 x.2.2
  let p1 ← leafProdC I cell 1 x.2.1 x.2.2
  let p2 ← leafProdC I cell 2 x.2.1 x.2.2
  andC (step (decide (p0 = p1))) (andC (step (decide (p2 ≠ 0)))
    (andC (constraintsVanishC I cell) (andC (publicLinesHoldC I cell x.1) (auxC I cell))))

/-- **The GKR walk's input relation** (`Gkr.relIn`), counted: every rider zero, and each tree's
root its leaves' product. -/
def relInC (x : Bus.Data I × (Fin 3 → E)) : Counted Bool := do
  let rs ← ridersC I cell x.1.1
  andC (ridersZeroC rs) (forallFin 3 fun s ↦ do
    let p ← leafProdC I cell s x.1.2.1 x.1.2.2
    step (decide (x.2 s = p)))

/-- **The low `τ` coordinates of a point**, counted. -/
def lowPointC {μ : ℕ} (ζ : Vector E μ) (τ : Fin (μ + 1)) : Counted (Vector E τ) :=
  priced (τ + 1) (Gkr.lowPoint ζ τ)

/-- **The GKR walk's output relation** (`Gkr.relOut`), counted: the leaves' extensions at the
point, and each rider's at the point's low coordinates. -/
def relOutC (s : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus) : Counted Bool :=
  andC (forallFin 3 fun t ↦ do
      let L ← sideLeavesC I cell t s.1.2.1 s.1.2.2
      let e ← evalMleValuesC L s.2.1
      step (decide (e = s.2.2 t))) (do
    let rs ← ridersC I cell s.1.1
    Counted.all rs fun r ↦ do
      let z ← lowPointC s.2.1 r.1
      let e ← evalMleValuesC r.2 z
      step (decide (e = 0)))

end

/-! ## The layers of the GKR walk -/

@[expose] public section

section Gkr

variable {X : Type} {μ : ℕ} (lvC : X → Counted (Fin 3 → CMlPolynomialEval E μ))
  (rdC : X → Counted (List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)))

/-- **A tree's level on `m` variables** (`layerTable`): at most `μ` contractions, each a product
per cell of the level above, or a table of ones. -/
def layerTableC (t : CMlPolynomialEval E μ) (m : ℕ) : Counted (CMlPolynomialEval E m) :=
  priced (3 * (2 ^ μ + 2 ^ m) + μ + 1) (layerTable t m)

/-- **A descendant's point** (`childPoint`): the bits of the descendant and the point. -/
def childPointC (ρ : ℕ) {n : ℕ} (c : Fin (2 ^ ρ)) (y : Vector E n) : Counted (Vector E (n + ρ)) :=
  priced (n + ρ + 1) (childPoint ρ c y)

/-- **The layer's summand at a point** (`Gkr.summand`), the levels below `bl` given: per tree the
combiner's power and the product of the descendants' extensions. -/
def summandC (ρ m : ℕ) (bl : Fin 3 → CMlPolynomialEval E (m + ρ)) (l : E) (y : Vector E m) :
    Counted E :=
  sumFin 3 fun s ↦ do
    let pw ← Counted.pow l s.val
    let pr ← prodFin (2 ^ ρ) fun c ↦ do
      let p ← childPointC ρ c y
      evalMleValuesC (bl s) p
    priced 1 (pw * pr)

/-- **The eq-weighted partial sum** (`partialSum`), counted: the restricted table, a point and the
summand per cell, and its extension at the point's remaining coordinates. -/
def partialSumC {m : ℕ} (g : Vector E m → Counted E) (r : Vector E m) (j : ℕ) (c : Vector E j) :
    Counted E :=
  if hj : j ≤ m then do
    let t ← ofFn (2 ^ (m - j)) fun x ↦ do
      let p ← priced (m + 1) (fixLow hj c (boolVec x))
      g p
    let rd ← priced (m + 1) (r.drop j)
    evalMleValuesC t rd
  else step 0

/-- **The tracker's predicate during the rounds** (`(trackOf riders n m h).inv`), counted. -/
def trackInvC (n : ℕ) (rs : List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)) {j : ℕ}
    (χ : Vector E j) : Counted Bool :=
  if n = EndToEnd.Front.ρOf n then ridersZeroOnC rs (Gkr.roundsPartial (EndToEnd.Front.ρOf n) χ) else ridersZeroC rs

/-- **The tracker's predicate during the combination challenges**, counted. -/
def trackInvUC (n : ℕ) (rs : List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)) {m : ℕ}
    (χ : Vector E m) {i : ℕ} (u : Vector E i) : Counted Bool :=
  if n = EndToEnd.Front.ρOf n then ridersZeroOnC rs (Gkr.interpPartial (EndToEnd.Front.ρOf n) χ u)
  else ridersZeroC rs

/-- **The trees' levels below a layer on `m` variables**, counted. -/
def belowC (ρ m : ℕ) (x : X) : Counted (Fin 3 → CMlPolynomialEval E (m + ρ)) := do
  let lv ← lvC x
  fnC 3 fun s ↦ layerTableC (lv s) (m + ρ)

/-- **A layer's sumcheck relation** with `n` layers left at layer `m` (`SumcheckRound.rel` of
`Gkr.familyT` at `trackOf`), counted: the tracker's predicate, and the running claim against the
partial sum. -/
def famRelC (n m j : ℕ) (s : SumcheckRound.Stmt (Gkr.LayerX X E 3 m) E j) : Counted Bool := do
  let rs ← rdC s.1.1.1
  andC (trackInvC n rs s.2.1) (do
    let bl ← belowC lvC (EndToEnd.Front.ρOf n) m s.1.1.1
    let ps ← partialSumC (summandC (EndToEnd.Front.ρOf n) m bl s.1.2) s.1.1.2.1 j s.2.1
    step (decide (s.2.2 = ps)))

/-- **The relation after the descendants' values** with `n` layers left at layer `m`
(`Gkr.childRelT` at `trackOf`), counted: the tracker's predicate, and per tree the honest values,
their differences with the values sent, zero on the combination challenges. -/
def childRelC (n m i : ℕ) (p : Gkr.InterpStmt X E 3 m (EndToEnd.Front.ρOf n) i) : Counted Bool := do
  let rs ← rdC p.1.1
  andC (trackInvUC n rs p.1.2.1 p.2) (do
    let bl ← belowC lvC (EndToEnd.Front.ρOf n) m p.1.1
    forallFin 3 fun t ↦ do
      let ch ← ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ do
        let q ← childPointC (EndToEnd.Front.ρOf n) b p.1.2.1
        evalMleValuesC (bl t) q
      let d ← ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ priced 1 ((p.1.2.2 t)[b] - ch.get b)
      restrictedZeroC d (Gkr.combPartial p.2))

end Gkr

/-! ## Prices

For a reader of at most `Rc` steps a cell, tables of at most `T` rows and `W` columns, leaf
stacks on at most `MB` variables, at most `S` blocks a side, `ntab` tables of at most `Nc`
constraints of price at most `Pc`, flush coordinates of price at most `Pf`, `nL` public lines and
a Keccak region of at most `T` steps. -/

section Prices

variable (Rc T W MB S : ℕ)

/-- A block's leaf at a row. -/
def leafPrice (Pf : ℕ) : ℕ := 16 * (Rc + 2) + rowPrice Rc W + 32 * (Pf + 1) + 420

/-- An offset of a block layout of at most `S` blocks. -/
def offsetPrice : ℕ := S * (2 * MB + 4) + 1

/-- `stackAtC`. -/
def stackPrice : ℕ :=
  offsetPrice MB S + (S * (offsetPrice MB S + 1) + 1) + offsetPrice MB S + (2 ^ MB * (5 * S + 2) + 1)

/-- `sideLeavesC`. -/
def sideLeavesPrice (Pf : ℕ) : ℕ :=
  (S + 1) ^ 2 + (S * (2 ^ MB * (leafPrice Rc W Pf + 1) + 2) + 1) + stackPrice MB S

/-- `leafProdC`. -/
def leafProdPrice (Pf : ℕ) : ℕ := sideLeavesPrice Rc W MB S Pf + (2 ^ MB * 2 + 1)

/-- `leavesC`. -/
def leavesPrice (Pf : ℕ) : ℕ := 3 * (sideLeavesPrice Rc W MB S Pf + 1) + 1

/-- A virtual table of a polynomial of price at most `P`. -/
def vtPrice (P : ℕ) : ℕ := T * (rowPrice Rc W + P + 2) + 1

/-- The number of riders. -/
def ridersLen (ntab Nc : ℕ) : ℕ := ntab * Nc + 1

/-- `ridersC`. -/
def ridersPrice (ntab Nc Pc nL : ℕ) : ℕ :=
  (ntab * (Nc * (vtPrice Rc T W Pc + 2) + 1 + Nc + 1) + 1) + (linesPrice Rc nL + auxPrice Rc T + 1) +
    (ntab * Nc + 1)

/-- `ridersZeroC`. -/
def ridersZeroPrice (ntab Nc : ℕ) : ℕ := ridersLen ntab Nc * (2 ^ MB * 2 + 2) + 1

/-- `restrictedZeroC` on at most `MB` variables. -/
def restrictedPrice : ℕ := 2 ^ MB * (2 * MB + mlePrice MB + 3) + 1

/-- `ridersZeroOnC`. -/
def ridersZeroOnPrice (ntab Nc : ℕ) : ℕ := ridersLen ntab Nc * (restrictedPrice MB + 1) + 1

/-- `afterChallengeC`. -/
def afterPrice (ntab Nc Pc Pf nL : ℕ) : ℕ :=
  3 * leafProdPrice Rc W MB S Pf + constraintsPrice Rc T W ntab Nc Pc + linesPrice Rc nL +
    auxPrice Rc T + 6

/-- `relInC`. -/
def relInPrice (ntab Nc Pc Pf nL : ℕ) : ℕ :=
  ridersPrice Rc T W ntab Nc Pc nL + ridersZeroPrice MB ntab Nc +
    (3 * (leafProdPrice Rc W MB S Pf + 2) + 1) + 1

/-- `relOutC`. -/
def relOutPrice (ntab Nc Pc Pf nL : ℕ) : ℕ :=
  (3 * (sideLeavesPrice Rc W MB S Pf + mlePrice MB + 2) + 1) + ridersPrice Rc T W ntab Nc Pc nL +
    (ridersLen ntab Nc * (MB + mlePrice MB + 3) + 1) + 1

/-- A tree's level. -/
def layerPrice : ℕ := 6 * 2 ^ MB + MB + 1

/-- `belowC`, the leaves counted. -/
def belowPrice (Pf : ℕ) : ℕ := leavesPrice Rc W MB S Pf + (3 * (layerPrice MB + 1) + 1)

/-- A descendant's point and an extension there. -/
def childEvalPrice : ℕ := MB + 1 + mlePrice MB

/-- `summandC`. -/
def summandPrice : ℕ := 3 * (7 + (4 * (childEvalPrice MB + 1) + 1) + 1 + 1) + 1

/-- `partialSumC` of the summand. -/
def partialSumPrice : ℕ := 2 ^ MB * (MB + 1 + summandPrice MB + 1) + 1 + (MB + 1) + mlePrice MB

/-- `famRelC`, the leaves and riders counted. -/
def famPrice (ntab Nc Pc Pf nL : ℕ) : ℕ :=
  ridersPrice Rc T W ntab Nc Pc nL + (ridersZeroPrice MB ntab Nc + ridersZeroOnPrice MB ntab Nc) +
    belowPrice Rc W MB S Pf + partialSumPrice MB + 2

/-- `childRelC`, the leaves and riders counted. -/
def childPrice (ntab Nc Pc Pf nL : ℕ) : ℕ :=
  ridersPrice Rc T W ntab Nc Pc nL + (ridersZeroPrice MB ntab Nc + ridersZeroOnPrice MB ntab Nc) +
    belowPrice Rc W MB S Pf +
    (3 * ((4 * (childEvalPrice MB + 1) + 1) + (4 * 2 + 1) + restrictedPrice MB + 1) + 1) + 2

end Prices

end
end Recursion.Steps
