/-
  RecursionStatement.Count.Doom.Keccak

  The doom of leanVM's Keccak reduction and ring switching, counted.
-/

module

public import RecursionStatement.Count.Doom.Pub
public import RecursionStatement.Count.Rel.Ring
public import RecursionStatement.Count.Rel.KeccakFam
public import RecursionStatement.Doom.Ring

/-!
# The Keccak reduction and ring switching, counted

Each definition counts the doom of `RecursionStatement/Doom/Keccak.lean` and
`RecursionStatement/Doom/Ring.lean` of the same name, over a counted list source `cl` and a
counted carried predicate `r`. The families of the reduction, the states read off a candidate and
the alive predicates (`OpenTrue`, `colTrue`, `ZeroOn`, the claims' sums) are counted
(`RecursionStatement/Count/Rel/KeccakFam.lean`), a candidate's `QKECCAK` read through `qkC`; the
column claims on a candidate (`ColumnClaimsHold`) and ring switching's alive condition
(`RingAlive`) too (`RecursionStatement/Count/Rel/Ring.lean`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open Recursion.Doom
open Recursion.Counted (step priced tick)

@[expose] public section

/-! ## Reads, challenges and rounds -/

section Generic

variable {β : Type} (cl : List Ev → Counted (List β))

/-- **`doomedB`, counted.** -/
def doomedB (a : β → Counted Bool) (h : List Ev) : Counted Bool := do
  let qs ← cl h
  Counted.all qs fun q ↦ do
    let b ← a q
    step (!b)

/-- **`doomReadNB`, counted.** -/
def doomReadNB (a : β → Counted Bool) : ℕ → List Ev → List Ev → Counted Bool
  | 0 => Steps.bindB CProgram.readScalar (Steps.readB fun _ h ↦ Steps.doomedB cl a h)
      fun _ ↦ Steps.noneB
  | n + 1 => Steps.bindB CProgram.readScalar (Steps.readB fun _ h ↦ Steps.doomedB cl a h)
      fun _ ↦ Steps.bindB (CProgram.readScalars (n + 1)) (doomReadNB a n) fun _ ↦ Steps.noneB

/-- **`kReadNB`, counted.** -/
def kReadNB (a : β → Counted Bool) : ℕ → List Ev → List Ev → Counted Bool
  | 0 => Steps.noneB
  | n + 1 => Steps.doomReadNB cl a n

/-- **`roundKB`, counted.** -/
def roundKB (a : β → Counted Bool) (count : ℕ) : Option E → List Ev → List Ev → Counted Bool
  | none => Steps.bindB CProgram.readScalar (Steps.readB fun _ h ↦ Steps.doomedB cl a h)
      fun _ ↦ Steps.bindB (CProgram.readScalars (count - 2)) (Steps.kReadNB cl a (count - 2))
        fun _ ↦ Steps.noneB
  | some _ => Steps.bindB (CProgram.readScalars (count - 2 + 1))
      (Steps.doomReadNB cl a (count - 2)) fun _ ↦ Steps.noneB

/-- **`doomSampleB`, counted.** -/
def doomSampleB (a : E → β → Counted Bool) : List Ev → List Ev → Counted Bool :=
  Steps.sampleB fun c h ↦ Steps.doomedB cl (a c) h

/-- **`doomSampleNB`, counted.** -/
def doomSampleNB (a : List E → β → Counted Bool) : ℕ → List E → List Ev → List Ev → Counted Bool
  | 0, _ => Steps.noneB
  | n + 1, acc => Steps.bindB CProgram.sampleChallenge
      (Steps.doomSampleB cl fun c ↦ a (acc ++ [c])) fun c ↦
        Steps.bindB (CProgram.sampleChallenges n) (doomSampleNB a n (acc ++ [c])) fun _ ↦
          Steps.noneB

variable (f : β → List E → Counted E) (r : β → Counted Bool)

/-- **A test of a counted family's value** in `n` steps, then the carried predicate. -/
def famTest (n : ℕ) (v : Counted E) (t : E → Prop) [DecidablePred t] (b : Counted Bool) :
    Counted Bool := do
  let x ← v
  Steps.andThen n (decide (t x)) b

/-- **`sumcheckKB`, counted.** -/
def sumcheckKB (count : ℕ) : ℕ → List E → E → List Ev → List Ev → Counted Bool
  | 0, _, _ => Steps.noneB
  | n + 1, acc, claim =>
    Steps.bindB (CV.sumcheckRoundPolyC count claim none)
      (Steps.roundKB cl (fun q ↦ Steps.famTest 1 (f q acc) (claim = ·) (r q)) count none)
      fun msg ↦
    Steps.iteD (lenTest msg count) (msg.length = count)
      (Steps.bindB CProgram.sampleChallenge
        (Steps.doomSampleB cl fun c q ↦
          Steps.famTest (2 * msg.length + 2) (f q (acc ++ [c])) (polyEval msg c = ·) (r q)) fun c ↦
      Steps.bindB (CV.sumcheckC (polyEval msg c) count (List.replicate n none))
        (sumcheckKB count n (acc ++ [c]) (polyEval msg c)) fun _ ↦ Steps.noneB)

/-- **`packKB`, counted.** -/
def packKB : List E → List E → E → E → List Ev → List Ev → Counted Bool
  | [], _, _, _ => Steps.noneB
  | rk :: rs, acc, value, scale =>
    Steps.bindB (CV.sumcheckRoundPolyC 3 value (some rk))
      (Steps.roundKB cl (fun q ↦ Steps.famTest 2 (f q acc) (value = scale * ·) (r q)) 3
        (some rk)) fun msg ↦
    Steps.iteD (lenTest msg 3) (msg.length = 3)
      (Steps.bindB CProgram.sampleChallenge
        (Steps.doomSampleB cl fun c q ↦ Steps.famTest (2 * msg.length + 8) (f q (acc ++ [c]))
          ((1 + rk + c) * polyEval msg c = (scale * (1 + rk + c)) * ·) (r q)) fun c ↦
      Steps.bindB (CV.keccakPackRoundsC rs ((1 + rk + c) * polyEval msg c) (scale * (1 + rk + c)))
        (packKB rs (acc ++ [c]) ((1 + rk + c) * polyEval msg c) (scale * (1 + rk + c))) fun _ ↦
          Steps.noneB)

end Generic

/-! ## The reduction -/

/-- **`ClaimShape`'s test**: the three lengths. -/
def claimShapePrice (P : ℕ) (c : KeccakClaim) : ℕ :=
  lenTest c.mu 16 + lenTest c.point (P + 1) + lenTest c.weights 1600 + 3

/-- **The slot weights' test** (`slot.length = 6`, and `row` the first row of the slot weights
folded at `slot`): the length; the claim's point past the steps' bits and its equality kernel;
the weights tabulated; a table of `2^6` rows of `64` slots, and per segment and weight its slot
set; the rows listed; per challenge the rows halved, a row of at most `64` slots per pair of rows;
the first row against `row`. -/
def slotTestPrice (logSteps : ℕ) (claim : KeccakClaim) (count : ℕ) (slot row : List E) : ℕ :=
  lenTest slot 6 + (claim.point.length + 2) + (3 * 2 ^ (claim.point.length - (logSteps - 4)) + 2) +
    (claim.weights.length + 1) + 2 * 4161 + count * (1600 * (count + 11) + 2) + 2 +
    (min slot.length 7 * 70 + 20736) + (min row.length 64 + 3)

section Reduction

variable {β : Type} (cl : List Ev → Counted (List β)) (r : β → Counted Bool)

/-- **The tail's last test**: the three `Tk` at `res2.1`. -/
def tkTest (T : BitsC) (P : ℕ) (s : E) (c p : List E) (t : List E) (b : E) (rq : Counted Bool) :
    Counted Bool := do
  let t0 ← tkC T P s c 0 p
  let t1 ← tkC T P s c 1 p
  let t2 ← tkC T P s c 2 p
  Steps.andThen 20 (decide (t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
    t0 + b * (t1 + b * t2))) rq

/-- **`tailKB`, counted.** -/
def tailKB (tq : β → BitsC) (P : ℕ) (claim : KeccakClaim) (s : E) (res : E × E × List E)
    (res2 : List E × E) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (CProgram.readScalars (2 + 1))
    (Steps.doomReadNB cl (fun q ↦ Steps.famTest 2 (phiC (tq q) P s claim.weights res.2.2 res2.1)
      (res2.2 = res.2.1 * ·) (r q)) 2) fun t ↦
  Steps.bindB (CProgram.require (priced (CV.layerBitPrice res2.1 + 2 * CV.muPrice)
      (decide (res.2.1 * dot ((eqKernel res2.1).take keccakBits) claim.weights *
        (sumE (keccakInstanceWeights s) * t.getD 0 0 + (sumE (keccakInstanceWeights s) +
          t.getD 1 0) * t.getD 2 0) = res2.2)))) Steps.noneB fun _ ↦
  Steps.bindB CProgram.sampleChallenge
    (Steps.doomSampleB cl fun b q ↦ Steps.tkTest (tq q) P s res.2.2 res2.1 t b (r q)) fun _ ↦
      Steps.noneB

/-- **`layerKB`, counted.** -/
def layerKB (tq : β → BitsC) (stp P : ℕ) (claim : KeccakClaim) :
    List Ev → List Ev → Counted Bool :=
  Steps.bindB (CProgram.readScalars (46 + 1))
    (Steps.doomReadNB cl (fun q ↦ Steps.andC (claimTrueC (afterRoundC (tq q) stp) P claim)
      (r q)) 46) fun product ↦
  Steps.bindB (CProgram.require (priced (CV.layerTestPrice (P + 4) claim)
      (decide (projectedOf claim product + iotaOf P stp claim * sumE claim.mu = claim.value))))
    Steps.noneB fun _ ↦
  Steps.iteD (lenTest product 47) (product.length = 47)
    (Steps.bindB CProgram.sampleChallenge
      (Steps.doomSampleB cl fun s q ↦ Steps.famTest (2 * product.length + 2)
        (gEvalC (tq q) P s claim.point claim.weights)
        (polyEval product s = ·) (r q)) fun s ↦
    Steps.bindB (CV.keccakPackRoundsC claim.point (polyEval product s) 1)
      (Steps.packKB cl (fun q acc ↦ fpC (tq q) P s claim.weights claim.point acc) r claim.point []
        (polyEval product s) 1) fun res ↦
    Steps.iteD (lenTest res.2.2 (P + 1) + 1) (res.2.2.length = P + 1)
      (Steps.bindB (CV.sumcheckC res.1 4 (List.replicate 11 none))
        (Steps.sumcheckKB cl (fun q acc ↦ fxC (tq q) P s claim.weights res.2.2 res.2.1 acc) r 4 11
          [] res.1) fun res2 ↦
      Steps.iteD (lenTest res2.1 11) (res2.1.length = 11)
        (Steps.tailKB cl r tq P claim s res res2)))

variable (qk : β → ℕ → Counted K) (P : ℕ)

/-- **`layersKB`, counted.** -/
def layersKB : ℕ → ℕ → KeccakClaim → List Ev → List Ev → Counted Bool
  | 0, _, _ => Steps.noneB
  | n + 1, d, claim =>
    Steps.bindB (CV.verifyKeccakLayerC (P + 4) d claim)
      (Steps.layerKB cl r (fun q ↦ statesAtC (P + 4) (qk q) (d + 1)) d P claim) fun c ↦
    Steps.iteD (claimShapePrice P c) (ClaimShape P c) (layersKB n (d + 1) c)

/-- **`inputKB`, counted.** -/
def inputKB (claim : KeccakClaim) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (CV.sumcheckC claim.value 3 (List.replicate 4 none))
    (Steps.sumcheckKB cl (fun q acc ↦ flC (qk q) P claim acc) r 3 4 [] claim.value) fun y ↦
  Steps.iteD (lenTest y.1 4) (y.1.length = 4)
    (Steps.bindB (CV.keccakOpenC (P + 4) claim 0 keccakSegments y.2)
      (Steps.bindB (CV.sumcheckC y.2 3 (List.replicate 6 none))
        (Steps.sumcheckKB cl (fun q acc ↦ fsC (qk q) P claim y.1 acc) r 3 6 [] y.2) fun _ ↦
          Steps.noneB) fun x ↦
    Steps.iteD (slotTestPrice (P + 4) claim keccakSegments x.1 x.2.1) (x.1.length = 6 ∧
        x.2.1 = (foldAll x.1 (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD [])
      (Steps.bindB (CProgram.readScalars (63 + 1))
        (Steps.doomReadNB cl (fun q ↦ Steps.famTest 1 (fsC (qk q) P claim y.1 x.1) (x.2.2 = ·)
          (r q)) 63) fun _ ↦ Steps.noneB))

/-- **`midKB`, counted.** -/
def midKB (inst segment lanesPt output : List E) (committed : E) :
    List Ev → List Ev → Counted Bool :=
  let first := firstClaim inst segment lanesPt output committed
  Steps.bindB (CV.keccakLayersC (P + 4) (List.range keccakDepth) first)
    (Steps.layersKB cl (fun q ↦ Steps.andC (openTrueC (P + 4) (qk q) inst segment lanesPt
      committed) (r q)) qk P 12 0 first) fun claim ↦
  Steps.iteD (claimShapePrice P claim) (ClaimShape P claim)
    (let r' := fun q ↦ Steps.andC (claimTrueC (statesAtC (P + 4) (qk q) 12) P claim) (r q)
    Steps.bindB (CV.keccakOpenC (P + 4) first 1 (keccakSegments - 1) committed)
      (Steps.bindB (CV.sumcheckC committed 3 (List.replicate 6 none))
        (Steps.sumcheckKB cl (fun q acc ↦ foC (P + 4) (qk q) inst segment lanesPt acc) r' 3 6 []
          committed) fun _ ↦ Steps.noneB) fun x ↦
    Steps.iteD (slotTestPrice (P + 4) first 1 x.1 x.2.1) (x.1.length = 6 ∧
        x.2.1 = (foldAll x.1 (keccakSlotWeights (P + 4) first 1 1)).headD [])
      (Steps.bindB CProgram.readScalar
        (Steps.readB fun _ h ↦ Steps.doomedB cl (fun q ↦ Steps.famTest 1
          (foC (P + 4) (qk q) inst segment lanesPt x.1) (x.2.2 = ·) (r' q)) h) fun word ↦
      Steps.bindB (CProgram.require (priced 5 (decide (x.2.1.headD 0 * word = x.2.2)))) Steps.noneB
        fun _ ↦
      Steps.inputKB cl (fun q ↦ Steps.andC (Counted.all [(⟨qkeccak, inst.take 4 ++ inst.drop 4 ++
          x.1, word⟩ : ColumnClaim)] fun c ↦ colTrueC (P + 4) (qk q) c) (r q)) qk P claim))

/-- **`gkrKB`, counted.** -/
def gkrKB (inst output : List E) : List Ev → List Ev → Counted Bool :=
  let δ := fun q ↦ startDeltaC (P + 4) (qk q) inst output
  Steps.bindB (CProgram.sampleChallenges 1)
    (Steps.doomSampleNB cl (fun acc q ↦ Steps.andC (zeroOnC (δ q) ([] ++ acc) 6) (r q)) 1 [])
    fun segment ↦
  Steps.iteD (lenTest segment 1) (segment.length = 1)
    (Steps.bindB (CProgram.sampleChallenges keccakLaneBits)
      (Steps.doomSampleNB cl (fun acc q ↦ Steps.andC (zeroOnC (δ q) (segment ++ acc) 6) (r q)) 5
        []) fun lanesPt ↦
    Steps.iteD (lenTest lanesPt 5) (lanesPt.length = 5)
      (Steps.bindB CProgram.readScalar
        (Steps.readB fun c h ↦ Steps.doomedB cl (fun q ↦ Steps.andC
          (claimTrueC (statesAtC (P + 4) (qk q) 0) P (firstClaim inst segment lanesPt output c))
            (Steps.andC (openTrueC (P + 4) (qk q) inst segment lanesPt c) (r q))) h)
        fun committed ↦ Steps.midKB cl r qk P inst segment lanesPt output committed))

end Reduction

/-- **`keccakPhaseKB`, counted.** -/
def keccakPhaseKB (prog : LeanIsaProgram) (s : Sizes)
    (cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog)))
    (claims : List ColumnClaim) : List Ev → List Ev → Counted Bool :=
  let inst := ((lanesOf claims).headD default).point
  let output := (lanesOf claims).map (·.value)
  Steps.iteD 1 True
    (Steps.bindB (CProgram.require (priced (30 * claims.length + 30 + (lanesOf claims).length *
        (((lanesOf claims).headD default).point.length + 30) + 60) (decide (LanesOk claims))))
      Steps.noneB fun _ ↦
    Steps.iteD (lenTest inst (s.τ 5 - 4 + 4) + 3) (inst.length = s.τ 5 - 4 + 4)
      (Steps.iteD (lenTest output 25) (output.length = 25)
        (Steps.bindB (CV.verifyKeccakC (s.τ 5 - 4 + 4) inst output)
          (Steps.gkrKB cs
            (fun q ↦ do
              let cl' ← Counted.filter (fun c ↦ priced 26 (decide (c.column ∉ keccakOutputColumns)))
                claims
              columnClaimsHoldC (verifierLayout prog s) cl' q)
            (qkC (verifierLayout prog s)) (s.τ 5 - 4) inst output) fun _ ↦ Steps.noneB)))

/-! ## Ring switching -/

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  (cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog)))

/-- **`ringB`, counted.** -/
def ringB (cl : List ColumnClaim) (pt sv : List E) : List Ev → List Ev → Counted Bool :=
  Steps.iteD (lenTest pt (s.τ 5 + 6) + lenTest sv 64 + 3) (pt.length = s.τ 5 + 6 ∧ sv.length = 64)
    (Steps.bindB (CProgram.sampleChallenges 6)
      (Steps.doomSampleNB cs (fun acc q ↦
        ringAliveC (verifierLayout prog s) cl (s.τ 5) pt sv acc q) 6 [])
      fun _ ↦ Steps.noneB)

/-- **Ring switching, described**: the map's challenges, the target, and the Frobenius
coefficients of the weight `ringWeight point · coefficients` (`ringSwitch point sv` returns that
weight as a function). -/
def ringSwitchD (sv : List E) : VerifierProgram (E × List E) := do
  let challenges ← VerifierProgram.sampleChallenges ringMapShifts.length
  return (polyEval (sv.map (phiMap · challenges)) gen, ringCoefficients challenges)

/-- **`ringPartB`, counted**: ring switching described, its target, point and coefficients handed
to `dS`. -/
def ringPartB (dS : List ColumnClaim → E × List E × List E → List Ev → List Ev → Counted Bool)
    (cl : List ColumnClaim) (pt sv : List E) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (CV.ringSwitchDC sv)
    (Steps.frameB (Steps.stackShapeB (verifierLayout prog s).stackLog ρ)
      (Steps.ringB prog s cs cl pt sv)) fun y ↦ dS cl (y.1, pt, y.2)

/-- **`keccakPartB`, counted.** -/
def keccakPartB (dS : List ColumnClaim → E × List E × List E → List Ev → List Ev → Counted Bool)
    (cl : List ColumnClaim) : List Ev → List Ev → Counted Bool :=
  Steps.bindB (CV.keccakPhaseClaimsC (verifierLayout prog s) cl)
    (Steps.frameB (Steps.stackShapeB (verifierLayout prog s).stackLog ρ)
      (Steps.keccakPhaseKB prog s cs cl)) fun r ↦
    Steps.iteD (lenTest r.1 550) (r.1.length ≤ 550) (Steps.ringPartB prog s ρ cs dS r.1 r.2.1 r.2.2)

end
end Recursion.Steps
