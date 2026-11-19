/-
  RecursionStatement.Doom.Keccak

  The executable doom of leanVM's Keccak reduction.
-/

module

public import RecursionStatement.Doom.KeccakFam
public import RecursionStatement.Doom.Pub

/-!
# The Keccak reduction

Each definition computes the doom of the specification of the same name with `B` for `Spec`, over
the listed candidates `cl h` of the history (`doomedB`, leanVM's `Doomed`), the alive predicates
computed through the families' executable copies:

* `doomReadNB`, `kReadNB`, `roundKB`, `doomSampleB`, `doomSampleNB`, `sumcheckKB`, `packKB`: the
  reads, a round's message, the challenges, plain and equality-mode sumcheck rounds;
* `tailKB`, `layerKB`, `layersKB`, `inputKB`, `midKB`: a layer's tail, a layer, the layers, the
  inputs' opening, the part after `committed`, which read the states at the depths `1` to `12`, a
  public prefix of rounds of each segment;
* `gkrKB σ`, `keccakPhaseKB σ`: the reduction and the Keccak phase of the verifier at sizes `s`, the
  mismatch table and the first claim read at segment functions `σ`.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa

@[expose] public section

/-! ## Decidability of the alive predicates -/

instance instDecidableClaimShape (P : ℕ) (c : KeccakClaim) : Decidable (ClaimShape P c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance instDecidableZeroOn (δ : ℕ → E) (acc : List E) (n : ℕ) : Decidable (ZeroOn δ acc n) :=
  Nat.decidableBallLT _ _

instance instDecidableColTrue (h : ℕ) (col : ℕ → K) (c : ColumnClaim) : Decidable (colTrue h col c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance instDecidableSlicesTrue (h : ℕ) (col : ℕ → K) (point slices : List E) :
    Decidable (slicesTrue h col point slices) :=
  @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (Nat.decidableBallLT _ _))

instance instDecidableOpenTrue (h : ℕ) (col : ℕ → K) (inst segment lanesPt : List E)
    (committed : E) : Decidable (OpenTrue h col inst segment lanesPt committed) :=
  inferInstanceAs (Decidable (_ = _))

instance instDecidableColumnClaimsHold (layout : Verifier.Layout) (cs : List ColumnClaim)
    (q : Column layout.stackLog) : Decidable (ColumnClaimsHold layout cs q) :=
  List.decidableBAll _ _

/-! ## Reads, challenges and rounds -/

section Generic

variable {β : Type} (cl : List Ev → List β)

/-- `Doomed`, computed over the listed candidates. -/
def doomedB (a : β → Bool) (h : List Ev) : Bool := (cl h).all fun q ↦ !a q

/-- **`doomReadN`'s doom.** -/
def doomReadNB (a : β → Bool) : ℕ → List Ev → List Ev → Bool
  | 0 => bindB VerifierProgram.readScalar (readB fun _ h ↦ doomedB cl a h) fun _ ↦ noneB
  | n + 1 => bindB VerifierProgram.readScalar (readB fun _ h ↦ doomedB cl a h) fun _ ↦
      bindB (VerifierProgram.readScalars (n + 1)) (doomReadNB a n) fun _ ↦ noneB

/-- **The reduction's `readNSpec`'s doom.** -/
def kReadNB (a : β → Bool) : ℕ → List Ev → List Ev → Bool
  | 0 => noneB
  | n + 1 => doomReadNB cl a n

/-- **`roundSpec`'s doom.** -/
def roundKB (a : β → Bool) (count : ℕ) : Option E → List Ev → List Ev → Bool
  | none => bindB VerifierProgram.readScalar (readB fun _ h ↦ doomedB cl a h) fun _ ↦
      bindB (VerifierProgram.readScalars (count - 2)) (kReadNB cl a (count - 2)) fun _ ↦ noneB
  | some _ => bindB (VerifierProgram.readScalars (count - 2 + 1)) (doomReadNB cl a (count - 2))
      fun _ ↦ noneB

/-- **`doomSample`'s doom.** -/
def doomSampleB (a : E → β → Bool) : List Ev → List Ev → Bool :=
  sampleB fun c h ↦ doomedB cl (a c) h

/-- **`doomSampleN`'s doom.** -/
def doomSampleNB (a : List E → β → Bool) : ℕ → List E → List Ev → List Ev → Bool
  | 0, _ => noneB
  | n + 1, acc => bindB VerifierProgram.sampleChallenge (doomSampleB cl fun c ↦ a (acc ++ [c]))
      fun c ↦ bindB (VerifierProgram.sampleChallenges n) (doomSampleNB a n (acc ++ [c])) fun _ ↦
        noneB

variable (f : β → List E → E) (r : β → Bool)

/-- **`sumcheckSpec`'s doom**, for the family `f` and the carried predicate `r`. -/
def sumcheckKB (count : ℕ) : ℕ → List E → E → List Ev → List Ev → Bool
  | 0, _, _ => noneB
  | n + 1, acc, claim =>
    bindB (sumcheckRoundPoly count claim none)
      (roundKB cl (fun q ↦ decide (claim = f q acc) && r q) count none) fun msg ↦
    if msg.length = count then
      bindB VerifierProgram.sampleChallenge
        (doomSampleB cl fun c q ↦ decide (polyEval msg c = f q (acc ++ [c])) && r q) fun c ↦
      bindB (sumcheck (polyEval msg c) count (List.replicate n none))
        (sumcheckKB count n (acc ++ [c]) (polyEval msg c)) fun _ ↦ noneB
    else fun _ _ ↦ false

/-- **`packSpec`'s doom**, for the family `f` and the carried predicate `r`. -/
def packKB : List E → List E → E → E → List Ev → List Ev → Bool
  | [], _, _, _ => noneB
  | rk :: rs, acc, value, scale =>
    bindB (sumcheckRoundPoly 3 value (some rk))
      (roundKB cl (fun q ↦ decide (value = scale * f q acc) && r q) 3 (some rk)) fun msg ↦
    if msg.length = 3 then
      bindB VerifierProgram.sampleChallenge
        (doomSampleB cl fun c q ↦ decide ((1 + rk + c) * polyEval msg c =
          (scale * (1 + rk + c)) * f q (acc ++ [c])) && r q) fun c ↦
      bindB (keccakPackRounds rs ((1 + rk + c) * polyEval msg c) (scale * (1 + rk + c)))
        (packKB rs (acc ++ [c]) ((1 + rk + c) * polyEval msg c) (scale * (1 + rk + c))) fun _ ↦
          noneB
    else fun _ _ ↦ false

end Generic

/-! ## The reduction -/

section Reduction

variable {β : Type} (cl : List Ev → List β) (r : β → Bool)

/-- A claim holds of the states, computed. -/
def claimTrueB (T : States) (P : ℕ) (c : KeccakClaim) : Bool :=
  decide (c.value = claimSum T P c.point c.mu c.weights)

/-- **`tailSpec`'s doom.** -/
def tailKB (tq : β → States) (P : ℕ) (claim : KeccakClaim) (s : E) (res : E × E × List E)
    (res2 : List E × E) : List Ev → List Ev → Bool :=
  bindB (VerifierProgram.readScalars (2 + 1))
    (doomReadNB cl (fun q ↦ decide (res2.2 = res.2.1 * phiB (tq q) P s claim.weights res.2.2 res2.1)
      && r q) 2) fun t ↦
  bindB (VerifierProgram.require (res.2.1 * dot ((eqKernel res2.1).take keccakBits) claim.weights *
      (sumE (keccakInstanceWeights s) * t.getD 0 0 +
        (sumE (keccakInstanceWeights s) + t.getD 1 0) * t.getD 2 0) = res2.2)) noneB fun _ ↦
  bindB VerifierProgram.sampleChallenge
    (doomSampleB cl fun b q ↦ decide (t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
      tkB (tq q) P s res.2.2 0 res2.1 + b * (tkB (tq q) P s res.2.2 1 res2.1 +
        b * tkB (tq q) P s res.2.2 2 res2.1)) && r q) fun _ ↦ noneB

/-- **`layerSpec`'s doom.** -/
def layerKB (tq : β → States) (step P : ℕ) (claim : KeccakClaim) : List Ev → List Ev → Bool :=
  bindB (VerifierProgram.readScalars (46 + 1))
    (doomReadNB cl (fun q ↦ claimTrueB (afterRound (tq q) step) P claim && r q) 46) fun product ↦
  bindB (VerifierProgram.require (projectedOf claim product + iotaOf P step claim * sumE claim.mu =
      claim.value)) noneB fun _ ↦
  if product.length = 47 then
    bindB VerifierProgram.sampleChallenge
      (doomSampleB cl fun s q ↦
        decide (polyEval product s = gEvalB (tq q) P claim.point claim.weights s) && r q) fun s ↦
    bindB (keccakPackRounds claim.point (polyEval product s) 1)
      (packKB cl (fun q acc ↦ fpB (tq q) P s claim.weights claim.point acc) r claim.point []
        (polyEval product s) 1) fun res ↦
    if res.2.2.length = P + 1 then
      bindB (sumcheck res.1 4 (List.replicate 11 none))
        (sumcheckKB cl (fun q acc ↦ fxB (tq q) P s claim.weights res.2.2 res.2.1 acc) r 4 11 []
          res.1) fun res2 ↦
      if res2.1.length = 11 then tailKB cl r tq P claim s res res2 else fun _ _ ↦ false
    else fun _ _ ↦ false
  else fun _ _ ↦ false

variable (qk : β → ℕ → K) (P : ℕ)

/-- **`layersSpec`'s doom.** -/
def layersKB : ℕ → ℕ → KeccakClaim → List Ev → List Ev → Bool
  | 0, _, _ => noneB
  | n + 1, d, claim =>
    bindB (verifyKeccakLayer (P + 4) d claim)
      (layerKB cl r (fun q ↦ statesAt (P + 4) (qk q) (d + 1)) d P claim) fun c ↦
    if ClaimShape P c then layersKB n (d + 1) c else fun _ _ ↦ false

/-- **`inputSpec`'s doom.** -/
def inputKB (claim : KeccakClaim) : List Ev → List Ev → Bool :=
  bindB (sumcheck claim.value 3 (List.replicate 4 none))
    (sumcheckKB cl (fun q acc ↦ flB P (qk q) claim acc) r 3 4 [] claim.value) fun y ↦
  if y.1.length = 4 then
    bindB (keccakOpen (P + 4) claim 0 keccakSegments y.2)
      (bindB (sumcheck y.2 3 (List.replicate 6 none))
        (sumcheckKB cl (fun q acc ↦ fsB P (qk q) claim y.1 acc) r 3 6 [] y.2) fun _ ↦ noneB)
      fun x ↦
    if x.1.length = 6 ∧
        x.2.1 = (foldAll x.1 (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD [] then
      bindB (VerifierProgram.readScalars (63 + 1))
        (doomReadNB cl (fun q ↦ decide (x.2.2 = fsB P (qk q) claim y.1 x.1) && r q) 63)
        fun _ ↦ noneB
    else fun _ _ ↦ false
  else fun _ _ ↦ false

/-- **`midSpec`'s doom**, after `committed`. -/
def midKB (inst segment lanesPt output : List E) (committed : E) : List Ev → List Ev → Bool :=
  let first := firstClaim inst segment lanesPt output committed
  bindB (keccakLayers (P + 4) (List.range keccakDepth) first)
    (layersKB cl (fun q ↦ decide (OpenTrue (P + 4) (qk q) inst segment lanesPt committed) && r q)
      qk P 12 0 first) fun claim ↦
  if ClaimShape P claim then
    let r' := fun q ↦ claimTrueB (statesAt (P + 4) (qk q) 12) P claim && r q
    bindB (keccakOpen (P + 4) first 1 (keccakSegments - 1) committed)
      (bindB (sumcheck committed 3 (List.replicate 6 none))
        (sumcheckKB cl (fun q acc ↦ foB (P + 4) (qk q) inst segment lanesPt acc) r' 3 6 []
          committed) fun _ ↦ noneB) fun x ↦
    if x.1.length = 6 ∧
        x.2.1 = (foldAll x.1 (keccakSlotWeights (P + 4) first 1 1)).headD [] then
      bindB VerifierProgram.readScalar
        (readB fun _ h ↦ doomedB cl (fun q ↦
          decide (x.2.2 = foB (P + 4) (qk q) inst segment lanesPt x.1) && r' q) h) fun word ↦
      bindB (VerifierProgram.require (x.2.1.headD 0 * word = x.2.2)) noneB fun _ ↦
      inputKB cl (fun q ↦ ([(⟨qkeccak, inst.take 4 ++ inst.drop 4 ++ x.1, word⟩ : ColumnClaim)].all
        fun c ↦ decide (colTrue (P + 4) (qk q) c)) && r q) qk P claim
    else fun _ _ ↦ false
  else fun _ _ ↦ false

end Reduction

/-- **`gkrSpec`'s doom** at segment functions `σ`, the reduction from the output lanes: the
segment and lane challenges test the mismatch table of the two segments' outputs
(`Seg.startDelta`), the read of `committed` the first claim on the states twelve rounds into each
segment (`Seg.endStates`); after it, `midKB`. -/
def gkrKB (σ : Segments) {β : Type} (cl : List Ev → List β) (r : β → Bool) (qk : β → ℕ → K)
    (P : ℕ) (inst output : List E) : List Ev → List Ev → Bool :=
  let δ := fun q ↦ Seg.startDelta σ (P + 4) (qk q) inst output
  bindB (VerifierProgram.sampleChallenges 1)
    (doomSampleNB cl (fun acc q ↦ decide (ZeroOn (δ q) ([] ++ acc) 6) && r q) 1 []) fun segment ↦
  if segment.length = 1 then
    bindB (VerifierProgram.sampleChallenges keccakLaneBits)
      (doomSampleNB cl (fun acc q ↦ decide (ZeroOn (δ q) (segment ++ acc) 6) && r q) 5 [])
      fun lanesPt ↦
    if lanesPt.length = 5 then
      bindB VerifierProgram.readScalar
        (readB fun c h ↦ doomedB cl (fun q ↦
          claimTrueB (Seg.endStates σ (P + 4) (qk q)) P
              (firstClaim inst segment lanesPt output c) &&
            (decide (OpenTrue (P + 4) (qk q) inst segment lanesPt c) && r q)) h) fun committed ↦
      midKB cl r qk P inst segment lanesPt output committed
    else fun _ _ ↦ false
  else fun _ _ ↦ false

/-- **`keccakPhaseSpec`'s doom** at segment functions `σ` and sizes `s`, over the list source `cs`,
from the claims. -/
def keccakPhaseKB (σ : Segments) (prog : LeanIsaProgram) (s : Sizes)
    (cs : List Ev → List (Column (verifierLayout prog s).stackLog)) (claims : List ColumnClaim) :
    List Ev → List Ev → Bool :=
  let inst := ((lanesOf claims).headD default).point
  let output := (lanesOf claims).map (·.value)
  let claims' := claims.filter fun c ↦ c.column ∉ keccakOutputColumns
  bindB (VerifierProgram.require (LanesOk claims)) noneB fun _ ↦
  if inst.length = s.τ 5 - 4 + 4 then
    if output.length = 25 then
      bindB (verifyKeccak (s.τ 5 - 4 + 4) inst output)
        (gkrKB σ cs
          (fun q ↦ decide (ColumnClaimsHold (verifierLayout prog s) claims' q))
          (qkOf (verifierLayout prog s)) (s.τ 5 - 4) inst output) fun _ ↦ noneB
    else fun _ _ ↦ false
  else fun _ _ ↦ false

end
end Recursion.Doom
