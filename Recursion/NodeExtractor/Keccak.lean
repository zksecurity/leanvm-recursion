/-
  Recursion.NodeExtractor.Keccak

  The verifier's Keccak reduction, state-passing, its constants as data and its tables held in
  arrays, equal to the run of its program.
-/

module

public import Recursion.NodeExtractor.Gkr
public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.Keccak.Linear
public import LeanVM.Protocol.Keccak.SlotWeights

/-!
# The Keccak reduction, state-passing

The reduction's constants are literals (`rmfeEmbedD`, `rmfeProjectD`, `keccakRCD`, each equal to
the verifier's), a bit of a number is `bitAt` (`Nat.testBit`), and the reduction's tables are read
from arrays: the linear map's transpose (`transposeD`, `keccakLinearTranspose`) and the weights of
an opening of `q_keccak` in closed form (`slotWeightsD`, `keccakSlotWeights`).

* `packRoundsS`: the pack and segment rounds of a layer (`keccakPackRounds`);
* `keccakLayerS`, `keccakLayersS`: a layer and the layers (`verifyKeccakLayer`, `keccakLayers`);
* `keccakOpenS`: an opening of `q_keccak` (`keccakOpen`);
* `verifyKeccakS`: the reduction (`verifyKeccak`);
* `keccakPhaseS`: the Keccak phase on the claim list (`keccakPhaseClaims`).

Each is equal to the run of its program (`vrun_keccakPackRounds`, …, `vrun_keccakPhaseClaims`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash Claims
open VerifierProgram

@[expose] public section

/-! ## The constants -/

/-- **Bit `i` of `n`.** -/
def bitAt (n i : ℕ) : Bool := decide (n / 2 ^ i % 2 = 1)

theorem bitAt_eq (n i : ℕ) : bitAt n i = n.testBit i := by
  rw [bitAt, Nat.testBit_eq_decide_div_mod_eq]

/-- **`RMFE_EMBED`.** -/
def rmfeEmbedD : List ℕ :=
  [4244747, 8354290, 4935178, 7500812, 5461978, 1907870, 310894, 7885382, 621788, 1089150, 2036820,
    2178300, 5045448, 7821168, 1602438, 8489494]

theorem rmfeEmbedD_eq : rmfeEmbedD = rmfeEmbed := by decide

/-- **`RMFE_PROJECT`.** -/
def rmfeProjectD : List ℕ :=
  [1, 140737488355327, 43218598786281, 32136906789799, 111925089164473, 101951566367639,
    112771593653537, 102871349771039, 126754541004432, 60819261648545, 20682647020959,
    30409630824272, 11891857888673, 6939470531743, 76314673122000, 70368744177664]

theorem rmfeProjectD_eq : rmfeProjectD = rmfeProject := by decide

/-- **The round constants** as numbers. -/
def keccakRCD : List ℕ :=
  [1, 32898, 9223372036854808714, 9223372039002292224, 32907, 2147483649, 9223372039002292353,
    9223372036854808585, 138, 136, 2147516425, 2147483658, 2147516555, 9223372036854775947,
    9223372036854808713, 9223372036854808579, 9223372036854808578, 9223372036854775936, 32778,
    9223372039002259466, 9223372039002292353, 9223372036854808704, 2147483649, 9223372039002292232]

theorem keccakRCD_eq : keccakRCD = keccakRC.map UInt64.toNat := by decide

theorem keccakRCD_getD (i : ℕ) : keccakRCD.getD i 0 = (keccakRC.getD i 0).toNat := by
  rw [keccakRCD_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases keccakRC[i]? <;> rfl

/-- **The `KECCAK` table's output columns.** -/
def keccakOutputColumnsD : List ℕ := (List.range 25).map (113 + ·)

theorem keccakOutputColumnsD_eq : keccakOutputColumnsD = keccakOutputColumns := by decide

/-! ## The tables -/

/-- **The transpose of the round's linear map** (`keccakLinearTranspose`), its input and θ's
weights held in arrays. -/
def transposeD (w : List E) : List E :=
  let wa := w.toArray
  let a := ((List.range 1600).map fun p ↦ wa.getD (KeccakGkr.rhoPiDst p) 0).toArray
  let columns := ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
    sumE ((List.range 5).map fun y ↦ a.getD (64 * (x + 5 * y) + z) 0)).toArray
  (List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
    let own := a.getD (64 * lane + z) 0
    let next := columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0
    let previous := columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0
    let sum := own + next
    sum + previous

theorem transposeD_eq (w : List E) : transposeD w = keccakLinearTranspose w := by
  have hA : ∀ p < 1600,
      ((List.range 1600).map fun p ↦ w.toArray.getD (KeccakGkr.rhoPiDst p) 0).toArray.getD p 0 =
        KeccakGkr.gOf w p := by
    intro p hp
    rw [KeccakGkr.array_getD_toArray, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hp]
    simp only [Option.map_some, Option.getD_some, KeccakGkr.array_getD_toArray, KeccakGkr.gOf]
  refine List.ext_getElem ?_ fun p h1 h2 ↦ ?_
  · rw [KeccakGkr.keccakLinearTranspose_length, transposeD, KeccakGkr.flatMap_length]
  · have hp : p < 1600 := by
      rw [KeccakGkr.keccakLinearTranspose_length] at h2
      exact h2
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
      KeccakGkr.keccakLinearTranspose_getD w hp]
    exact KeccakGkr.transposeList_getD _ _ hA hp

/-- **The weights of an opening of `q_keccak`** (`keccakSlotWeights`) at the segments' kernel and
the claim's position weights, in closed form. -/
def slotWeightsD (segments weights : List E) (first count : ℕ) : List (List E) :=
  let wa := weights.toArray
  (List.range 64).map fun o ↦ (List.range 64).map fun z ↦
    if 25 * first ≤ o ∧ o < 25 * (first + count) then
      let segment := segments.getD (o / 25 - first) 0
      let weight := wa.getD (64 * (o % 25) + z) 0
      segment * weight
    else 0

theorem ext_getD {α : Type} {l m : List α} (d : α) (hl : l.length = m.length)
    (h : ∀ i < l.length, l.getD i d = m.getD i d) : l = m :=
  List.ext_getElem hl fun i h1 h2 ↦ by
    have := h i h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {n i : ℕ} (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem slotWeightsD_eq (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ)
    (hfc : first + count ≤ 2) :
    slotWeightsD (eqKernel (claim.point.drop (logSteps - 4))) claim.weights first count =
      keccakSlotWeights logSteps claim first count := by
  refine ext_getD [] (by rw [KeccakGkr.slotWeights_length _ _ _ _ hfc]; simp [slotWeightsD])
    fun o ho ↦ ?_
  have ho' : o < 64 := by simpa [slotWeightsD] using ho
  refine ext_getD 0 ?_ fun z hz ↦ ?_
  · rw [KeccakGkr.slotWeights_row_length _ _ _ _ hfc ho', slotWeightsD, getD_map_range _ _ ho']
    simp
  · have hz' : z < 64 := by
      rw [slotWeightsD, getD_map_range _ _ ho'] at hz
      simpa using hz
    rw [KeccakGkr.slotWeights_getD _ _ _ _ hfc ho', slotWeightsD, getD_map_range _ _ ho',
      getD_map_range _ _ hz', KeccakGkr.slotW, KeccakGkr.array_getD_toArray]
    by_cases h : 25 * first ≤ o ∧ o < 25 * (first + count)
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, hz'⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ⟨h'.1, h'.2.1⟩]

/-- **The weights of a layer's next claim** (`verifyKeccakLayer`'s `weights`), the kernel held in
an array. -/
def layerWeightsD (eq : List E) (beta : E) : List E :=
  let ea := eq.toArray
  (List.range 1600).map fun j ↦
    let e0 := ea.getD j 0
    let e4 := ea.getD (keccakAlong j 4) 0
    let e3 := ea.getD (keccakAlong j 3) 0
    let inner := e4 + beta * e3
    e0 + beta * inner

theorem layerWeightsD_eq (eq : List E) (beta : E) :
    layerWeightsD eq beta = (List.range keccakBits).map fun j ↦
      eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0) := by
  simp only [layerWeightsD, KeccakGkr.array_getD_toArray]
  rfl

/-- **The product polynomial projected** at the claim's instance weights (`verifyKeccakLayer`'s
`projected`). -/
def projectedD (mu product : List E) : E :=
  sumE ((List.range 47).map fun c ↦
    let weight := sumE ((List.zip mu rmfeProjectD).filterMap fun (m, mask) ↦
      if bitAt mask c then some m else none)
    let coefficient := product.getD c 0
    weight * coefficient)

theorem projectedD_eq (mu product : List E) :
    projectedD mu product = sumE ((List.range productBits).map fun c ↦
      sumE ((List.zip mu rmfeProject).filterMap fun (m, mask) ↦
        if mask.testBit c then some m else none) * product.getD c 0) := by
  simp only [projectedD, rmfeProjectD_eq, bitAt_eq]
  rfl

/-- **The round constants' flips** at a layer (`verifyKeccakLayer`'s `iota`). -/
def iotaD (step : ℕ) (segments weights : List E) : E :=
  sumE ((List.range 2).map fun segment ↦
    let constant := keccakRCD.getD (12 * (segment + 1) - step - 1) 0
    let scale := segments.getD segment 0
    let flips := sumE ((List.range 64).filterMap fun z ↦
      if bitAt constant z then some (weights.getD z 0) else none)
    scale * flips)

theorem iotaD_eq (step : ℕ) (segments weights : List E) :
    iotaD step segments weights = sumE ((List.range keccakSegments).map fun segment ↦
      let constant := keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0
      segments.getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
        if constant.toNat.testBit z then some (weights.getD z 0) else none)) := by
  simp only [iotaD, keccakRCD_getD, bitAt_eq]
  rfl

/-- **The instance weights** at `s` (`keccakInstanceWeights`). -/
def instanceWeightsD (s : E) : List E :=
  let sPowers := powers s 24
  rmfeEmbedD.map fun e ↦
    sumE ((List.range 24).filterMap fun b ↦ if bitAt e b then some (sPowers.getD b 0) else none)

theorem instanceWeightsD_eq (s : E) : instanceWeightsD s = keccakInstanceWeights s := by
  simp only [instanceWeightsD, keccakInstanceWeights, rmfeEmbedD_eq, bitAt_eq]
  rfl

/-! ## A layer -/

/-- **The pack and segment rounds** (`keccakPackRounds`): the new value, the product of the
scales, the challenges. -/
def packRoundsS : List E → E → E → VerifierProgramState →
    Option ((E × E × List E) × VerifierProgramState)
  | [], value, scale, s => some ((value, scale, []), s)
  | r :: rs, value, scale, s =>
    match roundEqS 3 value r s with
    | none => none
    | some (message, s1) =>
      match sampleS s1 with
      | (challenge, s2) =>
        let factor := 1 + r + challenge
        let next := polyEval message challenge
        let value' := factor * next
        let scale' := scale * factor
        (packRoundsS rs value' scale' s2).map fun x ↦
          ((x.1.1, x.1.2.1, challenge :: x.1.2.2), x.2)

/-- **A layer of the reduction** (`verifyKeccakLayer`). -/
def keccakLayerS (logSteps step : ℕ) (claim : KeccakClaim) (s : VerifierProgramState) :
    Option (KeccakClaim × VerifierProgramState) :=
  match readNS 47 s with
  | none => none
  | some (product, s1) =>
    let projected := projectedD claim.mu product
    let iota := iotaD step (eqKernel (claim.point.drop (logSteps - 4))) claim.weights
    let muSum := sumE claim.mu
    let flips := iota * muSum
    if projected + flips = claim.value then
      match sampleS s1 with
      | (sv, s2) =>
        let mu := instanceWeightsD sv
        let kappa := sumE mu
        match packRoundsS claim.point (polyEval product sv) 1 s2 with
        | none => none
        | some ((value, scale, point), s3) =>
          match sumcheckS value 4 (List.replicate 11 none) s3 with
          | none => none
          | some ((localPoint, value'), s4) =>
            match readNS 3 s4 with
            | none => none
            | some (t, s5) =>
              let eq := eqKernel localPoint
              let t0 := t.getD 0 0
              let t1 := t.getD 1 0
              let t2 := t.getD 2 0
              let weighted := dot (eq.take 1600) claim.weights
              let left := kappa * t0
              let kt1 := kappa + t1
              let right := kt1 * t2
              let chi := left + right
              let scaled := scale * weighted
              if scaled * chi = value' then
                match sampleS s5 with
                | (beta, s6) =>
                  let weights := layerWeightsD eq beta
                  let bt2 := beta * t2
                  let inner := t1 + bt2
                  let binner := beta * inner
                  some (⟨t0 + binner, mu, point, transposeD weights⟩, s6)
              else none
    else none

/-- **The layers** (`keccakLayers`). -/
def keccakLayersS (logSteps : ℕ) : List ℕ → KeccakClaim → VerifierProgramState →
    Option (KeccakClaim × VerifierProgramState)
  | [], claim, s => some (claim, s)
  | step :: steps, claim, s =>
    match keccakLayerS logSteps step claim s with
    | none => none
    | some (claim', s1) => keccakLayersS logSteps steps claim' s1

/-! ## The openings and the reduction -/

/-- **An opening of `q_keccak`** (`keccakOpen`): the slot's sumcheck, the weights folded along it.
-/
def keccakOpenS (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) (value : E)
    (s : VerifierProgramState) : Option ((List E × List E × E) × VerifierProgramState) :=
  match sumcheckS value 3 (List.replicate 6 none) s with
  | none => none
  | some ((slot, value'), s1) =>
    let weights := slotWeightsD (eqKernel (claim.point.drop (logSteps - 4))) claim.weights first
      count
    some ((slot, (KeccakGkr.foldAll slot weights).headD [], value'), s1)

/-- **The Keccak reduction** (`verifyKeccak`) at the `KECCAK` table's log-height, its point and
its output lanes' values. -/
def verifyKeccakS (logSteps : ℕ) (inst output : List E) (s : VerifierProgramState) :
    Option ((List ColumnClaim × List E × List E) × VerifierProgramState) :=
  match sampleNS 1 s with
  | (segment, s1) =>
    match sampleNS 5 s1 with
    | (lanePoint, s2) =>
      match readS s2 with
      | none => none
      | some (committed, s3) =>
        let first := keccakFirstClaim inst segment lanePoint output committed
        match keccakLayersS logSteps (List.range 12) first s3 with
        | none => none
        | some (claim, s4) =>
          match keccakOpenS logSteps first 1 1 committed s4 with
          | none => none
          | some ((slot, weights, value), s5) =>
            match readS s5 with
            | none => none
            | some (word, s6) =>
              if weights.headD 0 * word = value then
                match sumcheckS claim.value 3 (List.replicate 4 none) s6 with
                | none => none
                | some ((low, value2), s7) =>
                  match keccakOpenS logSteps claim 0 2 value2 s7 with
                  | none => none
                  | some ((slot2, weights2, value3), s8) =>
                    match readNS 64 s8 with
                    | none => none
                    | some (slices, s9) =>
                      let m := multilinearEval claim.mu low
                      let d := dot weights2 slices
                      if m * d = value3 then
                        some (([⟨5, inst.take 4 ++ inst.drop 4 ++ slot, word⟩],
                          low ++ claim.point.take (logSteps - 4) ++ slot2, slices), s9)
                      else none
              else none

/-- **The point of the first claim of a list.** -/
def firstPoint : List ColumnClaim → List E
  | [] => []
  | c :: _ => c.point

/-- **The Keccak phase on the claim list** (`keccakPhaseClaims`) at the `KECCAK` table's
log-height. -/
def keccakPhaseS (logSteps : ℕ) (claims : List ColumnClaim) (s : VerifierProgramState) :
    Option ((List ColumnClaim × List E × List E) × VerifierProgramState) :=
  let lanes := claims.filter fun c ↦ c.column ∈ keccakOutputColumnsD
  let point := firstPoint lanes
  if lanes.map (·.column) = keccakOutputColumnsD ∧ ∀ c ∈ lanes, c.point = point then
    let rest := claims.filter fun c ↦ c.column ∉ keccakOutputColumnsD
    (verifyKeccakS logSteps point (lanes.map (·.value)) s).map fun r ↦
      ((rest ++ r.1.1, r.1.2.1, r.1.2.2), r.2)
  else none

/-! ## The equalities -/

section Eq

variable (H : Bytes → Option Digest)

theorem vrun_keccakPackRounds : ∀ (rs : List E) (value scale : E) (s : VerifierProgramState),
    vrun H keccakPermAnswers (keccakPackRounds rs value scale) s = packRoundsS rs value scale s
  | [], _, _, _ => rfl
  | r :: rs, value, scale, s => by
    simp only [keccakPackRounds, packRoundsS, vrun_bind', vrun_sumcheckRoundPoly, roundPolyS]
    rcases roundEqS 3 value r s with _ | ⟨message, s1⟩
    · rfl
    · simp only [Option.bind_some, vrun_sampleChallenge]
      rw [vrun_keccakPackRounds rs]
      rcases packRoundsS rs ((1 + r + (sampleS s1).1) * polyEval message (sampleS s1).1)
        (scale * (1 + r + (sampleS s1).1)) (sampleS s1).2 with _ | ⟨⟨v, sc, pt⟩, s3⟩ <;> rfl

theorem vrun_verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaim)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (verifyKeccakLayer logSteps step claim) s =
      keccakLayerS logSteps step claim s := by
  simp only [verifyKeccakLayer, keccakLayerS, vrun_bind', vrun_readScalars,
    show productBits = 47 from rfl]
  rcases readNS 47 s with _ | ⟨product, s1⟩
  · rfl
  simp only [Option.bind_some, vrun_require, projectedD_eq, iotaD_eq, show productBits = 47 from rfl]
  split
  next h =>
    simp only [Option.bind_some, vrun_sampleChallenge, vrun_keccakPackRounds, instanceWeightsD_eq]
    generalize sampleS s1 = p
    rcases p with ⟨sv, s2⟩
    simp only
    rcases packRoundsS claim.point (polyEval product sv) 1 s2 with _ | ⟨⟨value, scale, point⟩, s3⟩
    · rfl
    simp only [Option.bind_some, vrun_sumcheck, show keccakLocalBits = 11 from rfl]
    rcases sumcheckS value 4 (List.replicate 11 none) s3 with _ | ⟨⟨localPoint, value'⟩, s4⟩
    · rfl
    simp only [Option.bind_some]
    rcases readNS 3 s4 with _ | ⟨t, s5⟩
    · rfl
    simp only [Option.bind_some, show keccakBits = 1600 from rfl]
    split
    next h2 =>
      simp only [Option.bind_some, vrun_pure, layerWeightsD_eq, transposeD_eq,
        show keccakBits = 1600 from rfl]
    next h2 => rfl
  next h => rfl

theorem vrun_keccakLayers (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaim)
    (s : VerifierProgramState),
    vrun H keccakPermAnswers (keccakLayers logSteps steps claim) s =
      keccakLayersS logSteps steps claim s
  | [], _, _ => rfl
  | step :: steps, claim, s => by
    simp only [keccakLayers, keccakLayersS, vrun_bind', vrun_verifyKeccakLayer]
    rcases keccakLayerS logSteps step claim s with _ | ⟨claim', s1⟩
    · rfl
    · exact vrun_keccakLayers logSteps steps claim' s1

theorem vrun_keccakOpen (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) (value : E)
    (hfc : first + count ≤ 2) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (keccakOpen logSteps claim first count value) s =
      keccakOpenS logSteps claim first count value s := by
  rw [KeccakGkr.keccakOpen_eq]
  simp only [keccakOpenS, vrun_bind', vrun_sumcheck, KeccakGkr.qkeccakSlotBits_eq,
    slotWeightsD_eq logSteps claim first count hfc]
  rcases sumcheckS value 3 (List.replicate 6 none) s with _ | ⟨⟨slot, v⟩, s1⟩ <;> rfl

theorem vrun_verifyKeccak (logSteps : ℕ) (inst output : List E) (s : VerifierProgramState) :
    vrun H keccakPermAnswers (verifyKeccak logSteps inst output) s =
      verifyKeccakS logSteps inst output s := by
  simp only [verifyKeccak, verifyKeccakS, show keccakSegments = 2 from rfl, Nat.one_lt_ofNat,
    ↓reduceIte, vrun_bind', vrun_sampleChallenges, vrun_readScalar, vrun_keccakLayers,
    fun claim value s ↦ vrun_keccakOpen H logSteps claim 1 1 value (by decide) s,
    fun claim value s ↦ vrun_keccakOpen H logSteps claim 0 2 value (by decide) s,
    vrun_require, vrun_pure, vrun_sumcheck, vrun_readScalars,
    show keccakSegmentBits = 1 from rfl, show keccakLaneBits = 5 from rfl,
    show keccakDepth = 12 from rfl, show kBits = 64 from rfl, show qkeccak = 5 from rfl]
  simp only [Option.bind_some]
  split
  · simp only [*, Option.bind_none]
  rename_i committed s3 h
  simp only [h, Option.bind_some]
  split
  · simp only [*, Option.bind_none]
  rename_i claim s4 h
  simp only [h, Option.bind_some]
  split
  · simp only [*, Option.bind_none]
  rename_i slot weights value s5 h
  simp only [h, Option.bind_some]
  split
  · simp only [*, Option.bind_none]
  rename_i word s6 h
  simp only [h, Option.bind_some]
  split
  · simp only [Option.bind_some]
    split
    · simp only [*, Option.bind_none]
    rename_i low value2 s7 h
    simp only [h, Option.bind_some]
    split
    · simp only [*, Option.bind_none]
    rename_i slot2 weights2 value3 s8 h
    simp only [h, Option.bind_some]
    split
    · simp only [*, Option.bind_none]
    rename_i slices s9 h
    simp only [h, Option.bind_some]
    split
    · simp only [Option.bind_some]
    · simp only [Option.bind_none]
  · simp only [Option.bind_none]

theorem firstPoint_eq (l : List ColumnClaim) :
    firstPoint l = (l.headD (default : ColumnClaim)).point := by
  cases l <;> rfl

theorem vrun_keccakPhaseClaims (layout : Layout) (claims : List ColumnClaim)
    (s : VerifierProgramState) :
    vrun H keccakPermAnswers (keccakPhaseClaims layout claims) s =
      keccakPhaseS (layout.tableLogHeights.getD 5 0) claims s := by
  simp only [keccakPhaseClaims, keccakPhaseS, vrun_bind', vrun_require, ← keccakOutputColumnsD_eq,
    ← firstPoint_eq, vrun_verifyKeccak, show opKeccak = 5 from rfl]
  split
  · simp only [Option.bind_some, vrun_pure]
    cases verifyKeccakS (layout.tableLogHeights.getD 5 0)
      (firstPoint (claims.filter fun c ↦ c.column ∈ keccakOutputColumnsD))
      ((claims.filter fun c ↦ c.column ∈ keccakOutputColumnsD).map (·.value)) s <;> rfl
  · rfl

end Eq

end

end Recursion.NodeExtractor
