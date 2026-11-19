/-
  RecursionStatement.Count.Rel.KeccakFam

  The Keccak reduction's states, families and alive predicates on a candidate, counted.
-/

module

public import RecursionStatement.Count.Rel.KeccakZero
public import RecursionStatement.Doom.Keccak

/-!
# The Keccak reduction, counted

A candidate's `QKECCAK` column is read through a counted reader `Q : ℕ → Counted K` (`qkC`, the
column's placement looked up and the stack's cell). Each definition counts the function of
`RecursionStatement/Doom/KeccakFam.lean` or of leanVM's Keccak reduction of the same name:

* `inStateC`, `segStateC`, `statesAtC`: a segment's input state (its `25` words read), the state
  `e` rounds into it (`roundsFrom`, `e` rounds of Keccak-f[1600] at `keccakRoundPrice` each), and
  the states' bits; a state's bits are a counted bit oracle (`BitsC`), read a bit at a time;
* `colBC`, `thetaBC`, `LbC`, `roundBC`, `afterRoundC`, `stAtC`: θ's column parities, θ, `π ∘ ρ ∘ θ`
  and a round on bits, each bit of its input read when it is needed, and a pack's state;
* the families (`shat0C`, `shatC`, `gtC`, `fpC`, `tkC`, `wtC`, `phiC`, `fxC`, `gEvalC`, `foC`,
  `flC`, `fsC`), the claims' sums (`claimSumC`, `claimTrueC`) and the alive predicates
  (`openTrueC`, `colTrueC`, `zeroOnC` of `startDeltaC`): their sums term by term, an equality
  weight `eqAt pt w` at five operations per coordinate of `pt`, a weight list's entry a step per
  entry before it.

A computation on the verifier's public data of a fixed number of operations (an embedding's
evaluation, `slotW`, the weight lists `eqKernel` and `firstWeights`) is priced by its operation
count; the weight lists are built once per family.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front
open Recursion.Doom Recursion.Counted

@[expose] public section

/-! ## The column and the states -/

/-- **`QKECCAK` of a candidate** (`qkOf`), counted: the column's placement looked up, and the
stack's cell. -/
def qkC (layout : Verifier.Layout) (q : Column layout.stackLog) (n : ℕ) : Counted K := do
  let off ← priced 167 (layout.placement qkeccak).index
  priced 2 (q.values.toArray.getD (off + n) 0)

/-- A counted bit oracle on states: segment, step, position. -/
abbrev BitsC : Type := ℕ → ℕ → ℕ → Counted Bool

variable (h : ℕ) (Q : ℕ → Counted K)

/-- **`inState`, counted**: the segment's `25` words read. -/
def inStateC (m x : ℕ) : Counted KeccakState :=
  ofFn 25 fun l ↦ do
    let w ← Q (x + 2 ^ h * (25 * m + l.val))
    step (K.lane w)

/-- **`e` rounds of Keccak-f[1600]**: `keccakRoundPrice` a round, the constants listed. -/
def roundsPrice (e : ℕ) : ℕ := e * keccakRoundPrice + 50

/-- **`segState`, counted.** -/
def segStateC (m e x : ℕ) : Counted KeccakState := do
  let a ← inStateC h Q m x
  priced (roundsPrice e) (roundsFrom (12 * m) e a)

/-- **`statesAt`, counted**: the state, and its bit. -/
def statesAtC (d : ℕ) : BitsC := fun m x j ↦ do
  let a ← segStateC h Q m (12 - d) x
  step (sbit a j)

/-! ## Rounds on bits -/

/-- **`colB`, counted**: the column's five bits and their parity. -/
def colBC (f : ℕ → Counted Bool) (x z : ℕ) : Counted Bool := do
  let a ← f (64 * x + z)
  let b ← f (64 * (x + 5) + z)
  let c ← f (64 * (x + 10) + z)
  let d ← f (64 * (x + 15) + z)
  let e ← f (64 * (x + 20) + z)
  priced 10 (Bool.xor (Bool.xor (Bool.xor (Bool.xor a b) c) d) e)

/-- **`thetaB`, counted.** -/
def thetaBC (f : ℕ → Counted Bool) (p : ℕ) : Counted Bool := do
  let a ← f p
  let b ← colBC f ((p / 64 % 5 + 4) % 5) (p % 64)
  let c ← colBC f ((p / 64 % 5 + 1) % 5) ((p % 64 + 63) % 64)
  priced 10 (Bool.xor (Bool.xor a b) c)

/-- **`Lb`, counted**: the source position, and θ there. -/
def LbC (f : ℕ → Counted Bool) (j : ℕ) : Counted Bool := do
  tick 10
  thetaBC f (rhoPiSrc j)

/-- **`roundB`, counted**: the three bits of `L` that χ reads, and ι. -/
def roundBC (rc : UInt64) (f : ℕ → Counted Bool) (j : ℕ) : Counted Bool := do
  let a ← LbC f j
  let b ← LbC f (keccakAlong j 1)
  let c ← LbC f (keccakAlong j 2)
  priced 30 (Bool.xor (Bool.xor a (!b && c)) (iotaB rc j))

/-- **`afterRound`, counted.** -/
def afterRoundC (T : BitsC) (stp : ℕ) : BitsC := fun m x j ↦ roundBC (layerRC stp m) (T m x) j

/-- **`stAt`, counted**: the pack's segment and step, and the bit. -/
def stAtC (T : BitsC) (P z i : ℕ) : ℕ → Counted Bool := fun j ↦ do
  tick (2 * P + 4)
  T (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) j

/-! ## Weights -/

/-- **`eqAt pt w`**: five operations per coordinate. -/
def keqAtC (pt : List E) (w : ℕ) : Counted E := priced (5 * pt.length + 1) (KeccakGkr.eqAt pt w)

/-- **`emb_a` at `s`**: its `24` coefficient bits read and Horner's rule. -/
def embEvalC (a : ℕ) (s : E) : Counted E := priced 120 (embEval a s)

/-- **`κ(s)`.** -/
def kappaAtC (s : E) : Counted E := sumRange 16 fun i ↦ embEvalC i s

/-- **`eqKernel pt`**: three operations per weight built, and one per coordinate. -/
def eqKernelC (pt : List E) : Counted (List E) :=
  priced (3 * 2 ^ pt.length + pt.length + 1) (eqKernel pt)

/-- **`firstWeights lanesPt`**: the lanes' equality weights, and per position a power of two and a
product. -/
def firstWeightsC (lanesPt : List E) : Counted (List E) :=
  priced (1600 * (3 * 2 ^ lanesPt.length + 80) + 1) (firstWeights lanesPt)

/-- **`slotW`**: the tests, two lookups and a product. -/
def slotWC (segments w : List E) (first count o z : ℕ) : Counted E :=
  priced 1700 (slotW segments w first count o z)

/-! ## The families -/

section Fam

variable (T : BitsC) (P : ℕ) (s : E)

/-- **`shat0B`, counted.** -/
def shat0C (z j : ℕ) : Counted E :=
  sumRange 16 fun i ↦ do
    let e ← embEvalC i s
    let b ← LbC (stAtC T P z i) j
    priced 2 (e * bitE b)

/-- **`shatB`, counted.** -/
def shatC (j : ℕ) (c : List E) : Counted E :=
  sumRange (2 ^ (P + 1)) fun z ↦ do
    let e ← keqAtC c z
    let v ← shat0C T P s z j
    priced 1 (e * v)

/-- **`gtB`, counted**: `κ(s)` once, and per position its weight and three `Shat`. -/
def gtC (w c : List E) : Counted E := do
  let κ ← kappaAtC s
  sumRange 1600 fun j ↦ do
    let wj ← getD w j 0
    let a ← shatC T P s j c
    let b ← shatC T P s (keccakAlong j 1) c
    let d ← shatC T P s (keccakAlong j 2) c
    priced 15 (wj * (κ * a + (κ + b) * d))

/-- **`fpB`, counted.** -/
def fpC (w r acc : List E) : Counted E := do
  let rd ← Counted.drop acc.length r
  sumRange (2 ^ (P + 1 - acc.length)) fun z ↦ do
    let e ← keqAtC rd z
    let pt ← priced (P + 2 + acc.length) (acc ++ bitsE z (P + 1 - acc.length))
    let g ← gtC T P s w pt
    priced 1 (e * g)

/-- **`tkB`, counted.** -/
def tkC (c : List E) (k : ℕ) (p : List E) : Counted E :=
  sumRange 1600 fun j ↦ do
    let e ← keqAtC p j
    let v ← shatC T P s (keccakAlong j k) c
    priced 3 (e * v)

/-- **`wtB`, counted.** -/
def wtC (w p : List E) : Counted E :=
  sumRange 1600 fun j ↦ do
    let e ← keqAtC p j
    let wj ← getD w j 0
    priced 1 (e * wj)

/-- **`phiB`, counted.** -/
def phiC (w c p : List E) : Counted E := do
  let wt ← wtC w p
  let κ ← kappaAtC s
  let t0 ← tkC T P s c 0 p
  let t1 ← tkC T P s c 1 p
  let t2 ← tkC T P s c 2 p
  priced 4 (wt * (κ * t0 + (κ + t1) * t2))

/-- **`fxB`, counted.** -/
def fxC (w c : List E) (scale : E) (acc : List E) : Counted E := do
  let v ← sumRange (2 ^ (11 - acc.length)) fun u ↦ do
    let pt ← priced (12 + acc.length) (acc ++ bitsE u (11 - acc.length))
    phiC T P s w c pt
  priced 1 (scale * v)

/-- **`gEvalB`, counted.** -/
def gEvalC (point w : List E) : Counted E := do
  let κ ← kappaAtC s
  sumRange (2 ^ (P + 1)) fun z ↦ do
    let e ← keqAtC point z
    let v ← sumRange 1600 fun j ↦ do
      let wj ← getD w j 0
      let a ← shat0C T P s z j
      let b ← shat0C T P s z (keccakAlong j 1)
      let d ← shat0C T P s z (keccakAlong j 2)
      priced 15 (wj * (κ * a + (κ + b) * d))
    priced 1 (e * v)

/-- **A claim's sum** (`claimSum`), counted. -/
def claimSumC (point mu w : List E) : Counted E :=
  sumRange (2 ^ (P + 1)) fun z ↦ do
    let e ← keqAtC point z
    let v ← sumRange 16 fun i ↦ do
      let m ← getD mu i 0
      let u ← sumRange 1600 fun j ↦ do
        let wj ← getD w j 0
        let b ← stAtC T P z i j
        priced 2 (wj * bitE b)
      priced 1 (m * u)
    priced 1 (e * v)

/-- **`claimTrueB`, counted.** -/
def claimTrueC (c : KeccakClaim) : Counted Bool := do
  let v ← claimSumC T P c.point c.mu c.weights
  step (decide (c.value = v))

end Fam

/-- **`cubeSumB`, counted**, for a counted summand. -/
def cubeSumC (φ : List E → Counted E) (n : ℕ) (acc : List E) : Counted E :=
  sumRange (2 ^ (n - acc.length)) fun u ↦ do
    let pt ← priced (n + 1 + acc.length) (acc ++ bitsE u (n - acc.length))
    φ pt

/-- **`stepMle`, counted**, for a counted column. -/
def stepMleC (pt : List E) (F : ℕ → Counted K) : Counted E :=
  sumRange (2 ^ h) fun x ↦ do
    let e ← keqAtC pt x
    let v ← F x
    priced 2 (e * ofK v)

/-- **`woB`**, its weight lists given. -/
def woC (ek fw pt : List E) : Counted E :=
  sumRange (2 ^ 6) fun o ↦ do
    let e ← keqAtC pt o
    let sw ← slotWC ek fw 1 1 o 0
    priced 1 (e * sw)

/-- **`qoB`, counted.** -/
def qoC (inst pt : List E) : Counted E :=
  sumRange (2 ^ 6) fun o ↦ do
    let e ← keqAtC pt o
    let m ← stepMleC h inst fun x ↦ Q (x + 2 ^ h * o)
    priced 1 (e * m)

/-- **`foB`, counted**: the weight lists once, and the cube sum. -/
def foC (inst segment lanesPt acc : List E) : Counted E := do
  let ek ← eqKernelC segment
  let fw ← firstWeightsC lanesPt
  cubeSumC (fun pt ↦ do
    let wo ← woC ek fw pt
    let qo ← qoC h Q inst pt
    priced 1 (wo * qo)) 6 acc

/-- **`muTB`, counted.** -/
def muTC (mu pt : List E) : Counted E :=
  sumRange (2 ^ 4) fun i ↦ do
    let e ← keqAtC pt i
    let m ← getD mu i 0
    priced 1 (e * m)

variable (P : ℕ)

/-- **`phiIB`, counted.** -/
def phiIC (claim : KeccakClaim) (i : ℕ) : Counted E :=
  sumRange (2 ^ (P + 1)) fun z ↦ do
    let e ← keqAtC claim.point z
    let v ← sumRange 1600 fun j ↦ do
      let wj ← getD claim.weights j 0
      let b ← stAtC (statesAtC (P + 4) Q 12) P z i j
      priced 2 (wj * bitE b)
    priced 1 (e * v)

/-- **`phiTB`, counted.** -/
def phiTC (claim : KeccakClaim) (pt : List E) : Counted E :=
  sumRange (2 ^ 4) fun i ↦ do
    let e ← keqAtC pt i
    let v ← phiIC Q P claim i
    priced 1 (e * v)

/-- **`flB`, counted.** -/
def flC (claim : KeccakClaim) (acc : List E) : Counted E :=
  cubeSumC (fun pt ↦ do
    let m ← muTC claim.mu pt
    let p ← phiTC Q P claim pt
    priced 1 (m * p)) 4 acc

/-- **`sliceMleB`, counted.** -/
def sliceMleC (a : List E) (o z : ℕ) : Counted E :=
  sumRange (2 ^ (P + 4)) fun x ↦ do
    let e ← keqAtC a x
    let w ← Q (x + 2 ^ (P + 4) * o)
    priced 2 (e * bitE (w.toBitVec.getLsbD z))

/-- **`wsB`**, its segment weights given. -/
def wsC (ek : List E) (claim : KeccakClaim) (z : ℕ) (pt : List E) : Counted E :=
  sumRange (2 ^ 6) fun o ↦ do
    let e ← keqAtC pt o
    let sw ← slotWC ek claim.weights 0 2 o z
    priced 1 (e * sw)

/-- **`qsB`, counted.** -/
def qsC (a : List E) (z : ℕ) (pt : List E) : Counted E :=
  sumRange (2 ^ 6) fun o ↦ do
    let e ← keqAtC pt o
    let v ← sliceMleC Q P a o z
    priced 1 (e * v)

/-- **`fsB`, counted**: the segment weights and the slice point once, and the cube sum. -/
def fsC (claim : KeccakClaim) (low acc : List E) : Counted E := do
  let ek ← eqKernelC (claim.point.drop P)
  let a ← priced (low.length + P + 2) (low ++ claim.point.take P)
  cubeSumC (fun pt ↦ do
    let m ← muTC claim.mu low
    let v ← sumRange 64 fun z ↦ do
      let ws ← wsC ek claim z pt
      let qs ← qsC Q P a z pt
      priced 1 (ws * qs)
    priced 1 (m * v)) 6 acc

/-! ## The alive predicates -/

/-- **`midMle`, counted.** -/
def midMleC (inst : List E) (l : ℕ) : Counted E := stepMleC h inst fun x ↦ Q (x + 2 ^ h * (25 + l))

/-- **`OpenTrue`, counted.** -/
def openTrueC (inst segment lanesPt : List E) (committed : E) : Counted Bool := do
  let e0 ← keqAtC segment 0
  let v ← sumRange 25 fun l ↦ do
    let e ← keqAtC lanesPt l
    let m ← midMleC h Q inst l
    priced 1 (e * m)
  step (decide (committed = e0 * v))

/-- **`colTrue`, counted**: the column and the point's length tested, and the column's extension
at the point. -/
def colTrueC (c : ColumnClaim) : Counted Bool := do
  let t ← priced (c.point.length + 30) (decide (c.column = qkeccak) && decide (c.point.length = h + 6))
  if t then do
    let v ← sumRange (2 ^ (h + 6)) fun n ↦ do
      let e ← keqAtC c.point n
      let w ← Q n
      priced 2 (e * ofK w)
    step (decide (c.value = v))
  else step false

/-- **A segment's output lane at a step**, counted: the state twelve rounds in, and the lane. -/
def laneOutC (m l x : ℕ) : Counted K := do
  let a ← segStateC h Q m 12 x
  priced 30 (laneWord a l)

/-- **`startDelta`, counted.** -/
def startDeltaC (inst output : List E) (u : ℕ) : Counted E := do
  tick 10
  if u / 2 < 25 then
    if u % 2 = 0 then do
      let a ← stepMleC h inst fun x ↦ laneOutC h Q 0 (u / 2) x
      let b ← midMleC h Q inst (u / 2)
      priced 1 (a + b)
    else do
      let a ← stepMleC h inst fun x ↦ laneOutC h Q 1 (u / 2) x
      let o ← getD output (u / 2) 0
      priced 1 (a + o)
  else step 0

/-- **`foldT`, counted**, for a counted table. -/
def foldTC (δ : ℕ → Counted E) (acc : List E) (v : ℕ) : Counted E :=
  sumRange (2 ^ acc.length) fun w ↦ do
    let e ← keqAtC acc w
    let d ← δ (w + 2 ^ acc.length * v)
    priced 1 (e * d)

/-- **`ZeroOn`, counted**: the remaining indices listed, and the fold tested at each. -/
def zeroOnC (δ : ℕ → Counted E) (acc : List E) (n : ℕ) : Counted Bool := do
  let vs ← Counted.range (2 ^ (n - acc.length))
  Counted.all vs fun v ↦ do
    let f ← foldTC δ acc v
    step (decide (f = 0))

/-! ## Prices

For a column read in at most `Rq` steps, a bit oracle of at most `B` steps a bit, `P ≤ PB`,
steps on at most `H` bits, and lists of at most `L` entries where a weight's point or a cube's
prefix is read. -/

section Prices

variable (Rq B PB H L : ℕ)

/-- An equality weight. -/
def eqPrice : ℕ := 5 * L + 1

/-- A bit of the states `statesAtC`. -/
def stBitPrice : ℕ := 25 * (Rq + 2) + 1 + roundsPrice 12 + 1

/-- `LbC` on a bit oracle of `B` steps a bit. -/
def lbPrice : ℕ := 11 * B + 40

/-- A bit of `afterRoundC`. -/
def roundBitPrice : ℕ := 3 * lbPrice B + 30

/-- A bit of a pack's state (`stAtC`). -/
def packBitPrice : ℕ := B + 2 * PB + 4

/-- `shat0C`. -/
def shat0Price : ℕ := 16 * (120 + lbPrice (packBitPrice B PB) + 3) + 1

/-- `shatC`. -/
def shatPrice : ℕ := 2 ^ (PB + 1) * (eqPrice L + shat0Price B PB + 2) + 1

/-- `gtC`. -/
def gtPrice : ℕ := 1937 + (1600 * (1601 + 3 * shatPrice B PB L + 16) + 1)

/-- `fpC`. -/
def fpPrice : ℕ := L + 1 + (2 ^ (PB + 1) * (eqPrice L + (PB + 2 + L) + gtPrice B PB L + 2) + 1)

/-- `tkC`. -/
def tkPrice : ℕ := 1600 * (eqPrice L + shatPrice B PB L + 4) + 1

/-- `wtC`. -/
def wtPrice : ℕ := 1600 * (eqPrice L + 1601 + 2) + 1

/-- `phiC`. -/
def phiPrice : ℕ := wtPrice L + 1937 + 3 * tkPrice B PB L + 4

/-- `fxC`. -/
def fxPrice : ℕ := 2 ^ 11 * (12 + L + phiPrice B PB L + 1) + 1 + 1

/-- `gEvalC`. -/
def gEvalPrice : ℕ :=
  1937 + (2 ^ (PB + 1) * (eqPrice L + (1600 * (1601 + 3 * shat0Price B PB + 16) + 1) + 2) + 1)

/-- `claimTrueC`. -/
def claimTruePrice : ℕ :=
  2 ^ (PB + 1) * (eqPrice L + (16 * (17 + (1600 * (1601 + packBitPrice B PB + 3) + 1) + 2) + 1) +
    2) + 1 + 1

/-- `cubeSumC` on `n` coordinates of a summand of `Φ` steps. -/
def cubePrice (n Φ : ℕ) : ℕ := 2 ^ n * (n + 1 + L + Φ + 1) + 1

/-- `stepMleC` of a column of `F` steps a cell. -/
def stepMlePrice (F : ℕ) : ℕ := 2 ^ H * (eqPrice L + F + 3) + 1

/-- `woC` and `wsC`. -/
def slotSumPrice : ℕ := 64 * (eqPrice L + 1700 + 2) + 1

/-- `qoC`. -/
def qoPrice : ℕ := 64 * (eqPrice L + stepMlePrice H L Rq + 2) + 1

/-- The weight lists of a family. -/
def weightListsPrice : ℕ := 3 * 2 ^ L + L + 1 + (1600 * (3 * 2 ^ L + 80) + 1)

/-- `foC`. -/
def foPrice : ℕ := weightListsPrice L + cubePrice L 6 (slotSumPrice L + qoPrice Rq H L + 1)

/-- `muTC`. -/
def muTPrice : ℕ := 16 * (eqPrice L + 17 + 2) + 1

/-- `phiIC`. -/
def phiIPrice : ℕ :=
  2 ^ (PB + 1) * (eqPrice L + (1600 * (1601 + packBitPrice (stBitPrice Rq) PB + 3) + 1) + 2) + 1

/-- `flC`. -/
def flPrice : ℕ :=
  cubePrice L 4 (muTPrice L + (16 * (eqPrice L + phiIPrice Rq PB L + 2) + 1) + 1)

/-- `qsC`. -/
def qsPrice : ℕ := 64 * (eqPrice L + (2 ^ (PB + 4) * (eqPrice L + Rq + 3) + 1) + 2) + 1

/-- `fsC`. -/
def fsPrice : ℕ :=
  3 * 2 ^ L + L + 1 + (L + PB + 2) +
    cubePrice L 6 (muTPrice L + (64 * (slotSumPrice L + qsPrice Rq PB L + 2) + 1) + 1)

/-- `openTrueC`. -/
def openTruePrice : ℕ := eqPrice L + (25 * (eqPrice L + stepMlePrice H L Rq + 2) + 1) + 1

/-- `colTrueC`. -/
def colTruePrice : ℕ := L + 30 + (2 ^ (H + 6) * (eqPrice L + Rq + 3) + 1) + 1

/-- `laneOutC`. -/
def laneOutPrice : ℕ := 25 * (Rq + 2) + 1 + roundsPrice 12 + 30

/-- `startDeltaC`. -/
def startDeltaPrice : ℕ := 10 + stepMlePrice H L (laneOutPrice Rq) + stepMlePrice H L Rq + 27

/-- `zeroOnC` on `n` bits of a table of `D` steps an index. -/
def zeroOnPrice (n D : ℕ) : ℕ := 2 ^ n + 1 + (2 ^ n * (2 ^ L * (eqPrice L + D + 2) + 1 + 2) + 1)

end Prices

/-- **The Keccak reduction's families and alive predicates on a leanISA candidate**, bounded by
their sum: `QKECCAK` read in `169` steps a cell, `P ≤ 26`, steps on at most `30` bits, lists of at
most `36` entries. -/
def keccakFamPrice : ℕ :=
  claimTruePrice (roundBitPrice (stBitPrice 169)) 26 36 + claimTruePrice (stBitPrice 169) 26 36 +
    gEvalPrice (stBitPrice 169) 26 36 + fpPrice (stBitPrice 169) 26 36 +
    fxPrice (stBitPrice 169) 26 36 + phiPrice (stBitPrice 169) 26 36 +
    3 * tkPrice (stBitPrice 169) 26 36 + flPrice 169 26 36 + fsPrice 169 26 36 +
    foPrice 169 30 36 + openTruePrice 169 30 36 + colTruePrice 169 30 36 +
    zeroOnPrice 36 6 (startDeltaPrice 169 30 36) + 200

end
end Recursion.Steps
