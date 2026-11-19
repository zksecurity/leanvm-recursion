/-
  RecursionStatement.Count.Verifier.Keccak

  The verifier's Keccak reduction and ring switching, counted.
-/

module

public import RecursionStatement.Count.Verifier.Phases

/-!
# The Keccak reduction, counted

Each program counts the program of leanVM of the same name (without the `C`) at its operation
count. A layer's first test: per coefficient of the product polynomial a pass over the instance
weights and their masks, the segments' equality kernel, and per segment the round constant's bits
against the position weights; its second test the bit positions' equality kernel and an inner
product over `1600` positions; its output the next weights, per position three reads of the kernel
(a step per entry before the one read) and the round's linear map transposed (`Array`s, a step per
cell). An opening of `q_keccak`: the slot weights tabulated (per segment and position a few steps)
and folded by the slot's challenges, a pass over the table per challenge. The first claim: the
lanes' equality kernel, per position its lane's weight read and a power of two. Ring switching: per
slice and per Frobenius coefficient six stages of repeated squaring.
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Recursion.Counted
open Recursion.CProgram (lift readScalar readScalars sampleChallenge sampleChallenges)

@[expose] public section

/-! ## Prices -/

/-- The equality kernel of `n` coordinates. -/
def eqKPrice (n : ℕ) : ℕ := 3 * 2 ^ n + n + 1

/-- **A layer's first test.** -/
def layerTestPrice (logSteps : ℕ) (claim : KeccakClaim) : ℕ :=
  47 * (4 * claim.mu.length + 60) + eqKPrice (claim.point.length - (logSteps - 4)) +
    claim.point.length + 2 * (64 * 70 + 60) + claim.mu.length + 20

/-- **A layer's instance weights**: the challenge's powers, the embedding's sixteen units, the
product polynomial at the challenge. -/
def muPrice : ℕ := 16 * 800 + 400

/-- **A layer's second test**: the bit positions' kernel and the inner product. -/
def layerBitPrice (localPoint : List E) : ℕ := eqKPrice localPoint.length + 3 * 1600 + 40

/-- **A layer's output claim**: three reads of the kernel per position, the transposed map. -/
def layerOutPrice (localPoint : List E) : ℕ := 1600 * (3 * 2 ^ localPoint.length + 30) + 200000

/-- **An opening's weights**: the slot table, and its fold by the slot's challenges. -/
def keccakOpenPrice (logSteps : ℕ) (claim : KeccakClaim) (count : ℕ) (slot : List E) : ℕ :=
  eqKPrice (claim.point.length - (logSteps - 4)) + claim.point.length + claim.weights.length +
    (count + 1) * 1600 * 80 + (slot.length + 1) * 64 * 300 + 300000

/-- **The first claim**: the lanes' kernel, per position its lane's weight and a power of two. -/
def firstPrice (inst segment lanePoint output : List E) : ℕ :=
  1600 * 140 + eqKPrice lanePoint.length + eqKPrice segment.length + 3 * output.length +
    2 * inst.length + 700

/-- **Ring switching**: per slice and Frobenius coefficient six stages of squarings. -/
def ringPrice (sv : List E) : ℕ := (sv.length + 64) * 6 * 80 + 2 * sv.length + 200

/-! ## A layer -/

/-- **`keccakPackRounds`, counted.** -/
def keccakPackRoundsC : List E → E → E → CProgram (E × E × List E)
  | [], value, scale => return (value, scale, [])
  | r :: rs, value, scale => do
    let message ← sumcheckRoundPolyC 3 value (some r)
    let challenge ← sampleChallenge
    let next ← comp 12 ((1 + r + challenge) * polyEval message challenge,
      scale * (1 + r + challenge))
    let (value, scale, point) ← keccakPackRoundsC rs next.1 next.2
    return (value, scale, challenge :: point)

/-- **`verifyKeccakLayer`, counted.** -/
def verifyKeccakLayerC (logSteps step : ℕ) (claim : KeccakClaim) : CProgram KeccakClaim := do
  let packBits := logSteps - 4
  let product ← readScalars productBits
  let projected := sumE ((List.range productBits).map fun c ↦
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)
  let segments := eqKernel (claim.point.drop packBits)
  let iota := sumE ((List.range keccakSegments).map fun segment ↦
    let constant := keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
  CProgram.require (priced (layerTestPrice logSteps claim)
    (decide (projected + iota * sumE claim.mu = claim.value)))
  let s ← sampleChallenge
  let mu ← comp muPrice (keccakInstanceWeights s)
  let kappa := sumE mu
  let (value, scale, point) ← keccakPackRoundsC claim.point (polyEval product s) 1
  let (localPoint, value) ← CProgram.tick 12
    (sumcheckC value 4 (List.replicate keccakLocalBits none))
  let t ← readScalars 3
  let eq := eqKernel localPoint
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  CProgram.require (priced (layerBitPrice localPoint)
    (decide (scale * dot (eq.take keccakBits) claim.weights * (kappa * t0 + (kappa + t1) * t2) =
      value)))
  let beta ← sampleChallenge
  comp (layerOutPrice localPoint)
    (let weights := (List.range keccakBits).map fun j ↦
      eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
    (⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩ : KeccakClaim))

/-- **`keccakLayers`, counted.** -/
def keccakLayersC (logSteps : ℕ) : List ℕ → KeccakClaim → CProgram KeccakClaim
  | [], claim => return claim
  | d :: ds, claim => do
    let claim ← verifyKeccakLayerC logSteps d claim
    keccakLayersC logSteps ds claim

/-! ## Opening `q_keccak` and the reduction -/

/-- **`keccakOpen`, counted.** -/
def keccakOpenC (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) (value : E) :
    CProgram (List E × List E × E) := do
  let (slot, value) ← CProgram.tick 7 (sumcheckC value 3 (List.replicate qkeccakSlotBits none))
  comp (keccakOpenPrice logSteps claim count slot)
    (let rows := slot.foldl (fun rows challenge ↦
      (List.range (rows.length / 2)).map fun i ↦
        List.zipWith (fun lo hi ↦ lo + challenge * (lo + hi)) (rows.getD (2 * i) [])
          (rows.getD (2 * i + 1) [])) (keccakSlotWeights logSteps claim first count)
    (slot, rows.headD [], value))

/-- **`verifyKeccak`, counted.** -/
def verifyKeccakC (logSteps : ℕ) (inst output : List E) :
    CProgram (List ColumnClaim × List E × List E) := do
  let packBits := logSteps - 4
  let rLow := inst.take 4
  let segment ← sampleChallenges keccakSegmentBits
  let lanePoint ← sampleChallenges keccakLaneBits
  let committed ← if 1 < keccakSegments then readScalar else pure 0
  let first ← comp (firstPrice inst segment lanePoint output)
    (keccakFirstClaim inst segment lanePoint output committed)
  let claim ← keccakLayersC logSteps (List.range keccakDepth) first
  let outputs ← if 1 < keccakSegments then do
      let (slot, weights, value) ← keccakOpenC logSteps first 1 (keccakSegments - 1) committed
      let word ← readScalar
      CProgram.require (priced 5 (decide (weights.headD 0 * word = value)))
      comp (inst.length + slot.length + 10)
        [(⟨qkeccak, rLow ++ inst.drop 4 ++ slot, word⟩ : ColumnClaim)]
    else pure []
  let (low, value) ← CProgram.tick 5 (sumcheckC claim.value 3 (List.replicate 4 none))
  let (slot, weights, value) ← keccakOpenC logSteps claim 0 keccakSegments value
  let slices ← readScalars kBits
  CProgram.require (priced (4 * claim.mu.length + low.length + 2 * slices.length + 20)
    (decide (multilinearEval claim.mu low * dot weights slices = value)))
  comp (low.length + claim.point.length + slot.length + 3)
    (outputs, low ++ claim.point.take packBits ++ slot, slices)

/-- **`keccakPhaseClaims`, counted**: the output lanes' claims taken out and checked, and the
reduction. -/
def keccakPhaseClaimsC (layout : Layout) (claims : List ColumnClaim) :
    CProgram (List ColumnClaim × List E × List E) := do
  let lanes ← comp (30 * claims.length + 30) (claims.filter fun c ↦ c.column ∈ keccakOutputColumns)
  CProgram.require (priced (lanes.length * ((lanes.headD default).point.length + 30) + 60)
    (decide (lanes.map (·.column) = keccakOutputColumns ∧
      ∀ c ∈ lanes, c.point = (lanes.headD default).point)))
  let claims ← comp (30 * claims.length + 130)
    (claims.filter fun c ↦ c.column ∉ keccakOutputColumns)
  let (outputs, point, slices) ← verifyKeccakC (layout.tableLogHeights.getD opKeccak 0)
    (lanes.headD default).point (lanes.map (·.value))
  comp (claims.length + 1) (claims ++ outputs, point, slices)

/-- **Ring switching, counted**, described: the target and the Frobenius coefficients of the
weight. -/
def ringSwitchDC (sv : List E) : CProgram (E × List E) := do
  let challenges ← sampleChallenges ringMapShifts.length
  comp (ringPrice sv) (polyEval (sv.map (phiMap · challenges)) gen, ringCoefficients challenges)

end
end Recursion.CV
