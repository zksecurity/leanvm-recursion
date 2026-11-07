/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Checks
public import LeanVmSecurity.Field.WordProduct
public import LeanVmSecurity.Keccak.Gkr.Transport
public import LeanVmSecurity.Keccak.Gkr.Tensor
public import Mathlib.Algebra.CharP.Algebra

/-! Prepared GKR verification over the certified three-word extension field. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Wire.WordGkr
open LeanVmSecurity.Field LeanVmSecurity.Keccak.Gkr
/-- The three-word extension inherits characteristic two from its specification field. -/
local instance wordCharP : CharP BF64.WordExt3 2 :=
  BF64.WordExt3.ringEquiv.toRingHom.charP BF64.WordExt3.ringEquiv.injective 2
/-- Decide finite sumcheck blocks through their actual round checks. -/
local instance roundsInstance {R M : Type} {n : Nat}
    (ops : Fin n → Sumcheck.MessageOps R M) (polys : Fin n → M)
    (point : Fin n → R) (value : R) : Decidable (roundsValid ops polys point value) :=
  Wire.roundsDecidable ops polys point value

/-- Materialize a claim once before its repeated scalar reads. -/
def cache {R : Type} {p : Nat} (c : Claim R p) : Claim R p :=
  let weights := Vector.ofFn c.weights
  let mu := Vector.ofFn c.mu
  let point := Vector.ofFn c.point
  { c with weights := fun i => weights[i], mu := fun i => mu[i], point := fun i => point[i] }
/-- Materializing a claim preserves all four fields exactly. -/
theorem cache_eq {R : Type} {p : Nat} (c : Claim R p) : cache c = c := by
  simp only [cache, Fin.getElem_fin, Vector.getElem_ofFn]
/-- Decide both terminal openings in their coefficient ring. -/
@[noinline] def openingsRaw {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (c : Claim R p) (t : Transcript R p) : Decidable (openingsValid c t) := by
  unfold openingsValid inputWeight
  infer_instance
/-- Share the terminal claim across all slot and slice checks. -/
def openings {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (c : Claim R p) (t : Transcript R p) : Decidable (openingsValid c t) := by
  letI := openingsRaw (cache c) t
  exact decidable_of_iff (openingsValid (cache c) t) (by rw [cache_eq])
/-- The multilinear extension of a constant table is constant. -/
theorem constant_mle {R : Type} [CommRing R] {n : Nat} (a : R) (point : Fin n → R) :
    mle (fun _ => a) point = a := by
  simp only [mle, ← Finset.sum_mul, eqWeight_sum, one_mul]
/-- Materialize a bounded family before returning its lookup function. -/
@[macro_inline] def cachedFn {A : Type} {n : Nat} (values : Fin n → A) : Fin n → A :=
  let image := Vector.ofFn values
  fun i => image[i]
/-- Materialized lookup preserves every coordinate of a bounded family. -/
theorem cachedFn_eq {A : Type} {n : Nat} (values : Fin n → A) : cachedFn values = values := by
  funext i
  simp only [cachedFn, Fin.getElem_fin, Vector.getElem_ofFn]
/-- Retain transmitted message coefficients as one indexed image. -/
def prepareMessage {A : Type} {d : Nat} (m : Sumcheck.CompressedMessage A d) :
    Sumcheck.CompressedMessage A d := (m.1, cachedFn m.2)
/-- Message preparation preserves every transmitted coefficient. -/
theorem prepareMessage_eq {A : Type} {d : Nat} (m : Sumcheck.CompressedMessage A d) :
    prepareMessage m = m := by simp only [prepareMessage, cachedFn_eq]
/-- Materialize all scalar vectors of one GKR layer. -/
def prepareLayer {A : Type} {p : Nat} (t : LayerTranscript A p) : LayerTranscript A p :=
  { product := cachedFn t.product
    point := t.point
    packPolys := cachedFn (fun i => prepareMessage (t.packPolys i))
    packPoint := cachedFn t.packPoint
    positionPolys := cachedFn (fun i => prepareMessage (t.positionPolys i))
    positionPoint := cachedFn t.positionPoint
    evaluations := cachedFn t.evaluations
    beta := t.beta }
/-- Layer preparation preserves the exact public transcript. -/
theorem prepareLayer_eq {A : Type} {p : Nat} (t : LayerTranscript A p) : prepareLayer t = t := by
  simp only [prepareLayer, cachedFn_eq, prepareMessage_eq]
/-- Materialize both opening transcripts and the sixty-four slice values. -/
def prepareOpening {A : Type} (t : OpeningTranscript A) : OpeningTranscript A :=
  { outputPolys := cachedFn (fun i => prepareMessage (t.outputPolys i))
    outputPoint := cachedFn t.outputPoint
    outputValue := t.outputValue
    inputPolys := cachedFn (fun i => prepareMessage (t.inputPolys i))
    inputPoint := cachedFn t.inputPoint
    slices := cachedFn t.slices }
/-- Opening preparation preserves the exact public transcript. -/
theorem prepareOpening_eq {A : Type} (t : OpeningTranscript A) : prepareOpening t = t := by
  simp only [prepareOpening, cachedFn_eq, prepareMessage_eq]
/-- Materialize every layer and opening before repeated verifier reads. -/
def prepareTranscript {A : Type} {p : Nat} (t : Transcript A p) : Transcript A p :=
  { instancePoint := cachedFn t.instancePoint
    segment := t.segment
    lanePoint := cachedFn t.lanePoint
    middleValue := t.middleValue
    layers := cachedFn (fun d => prepareLayer (t.layers d))
    openings := prepareOpening t.openings }
/-- Transcript preparation preserves all public messages and challenges. -/
theorem prepareTranscript_eq {A : Type} {p : Nat} (t : Transcript A p) : prepareTranscript t = t := by
  simp only [prepareTranscript, cachedFn_eq, prepareLayer_eq, prepareOpening_eq]

/-- Successive powers of a shared scalar, in increasing exponent order. -/
def powerTable {R : Type} [Monoid R] (x : R) : (n : Nat) → Vector R (n+1)
  | 0 => #v[1]
  | n+1 => let previous := powerTable x n; previous.push (previous[n] * x)
/-- Each retained power has its exact natural exponent. -/
theorem powerTable_get {R : Type} [Monoid R] (x : R) (n : Nat) (i : Fin (n+1)) :
    (powerTable x n)[i] = x^i.val := by
  induction n with
  | zero =>
    have hi : i.val = 0 := by omega
    simp only [Fin.getElem_fin, hi, powerTable.eq_1, pow_zero]
    rfl
  | succ n ih =>
    by_cases low : i.val < n+1
    · rw [powerTable.eq_2, Fin.getElem_fin, Vector.getElem_push_lt low]
      exact ih ⟨i.val,low⟩
    · have last : i.val = n+1 := by omega
      simp only [Fin.getElem_fin, last, powerTable.eq_2, Vector.getElem_push_eq]
      rw [show (powerTable x n)[n] = x^n from ih ⟨n,by omega⟩, pow_succ]
/-- Numeric lookup retains the exact exponent of every shared scalar power. -/
theorem powerTable_get_nat {R : Type} [Monoid R] (x : R) (n i : Nat) (hi : i < n+1) :
    (powerTable x n)[i] = x^i := powerTable_get x n ⟨i,hi⟩
/-- Finite coefficient evaluation is the exact sum of coefficient-weighted powers. -/
theorem evaluateOfFn {R : Type} [CommSemiring R] (x : R) (n : Nat) (f : Fin n → Nat) :
    LeanVmSecurity.Keccak.Embedding.evaluateCoeffs x (List.ofFn f) =
      ∑ i : Fin n, (f i : R) * x^i.val := by
  induction n with
  | zero => simp only [List.ofFn_zero, LeanVmSecurity.Keccak.Embedding.evaluateCoeffs.eq_1, Fin.sum_univ_zero]
  | succ n ih =>
    rw [List.ofFn_succ, LeanVmSecurity.Keccak.Embedding.evaluateCoeffs.eq_2, ih]
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
/-- Evaluate every RMFE basis column using one shared image of the first twenty-four powers. -/
def muImage {R : Type} [CommSemiring R] (x : R) : Vector R 16 :=
  let powers := powerTable x 23
  Vector.ofFn fun i : Fin 16 => ∑ c : Fin 24,
    if (LeanVmSecurity.Keccak.Embedding.embeddingWords i).testBit c.val then powers[c] else 0
/-- Shared RMFE powers represent every original basis polynomial evaluation. -/
theorem muImage_get {R : Type} [CommRing R] (x : R) (i : Fin 16) : (muImage x)[i] = muAt x i := by
  unfold muImage muAt LeanVmSecurity.Keccak.Embedding.basisCoeffs LeanVmSecurity.Keccak.Embedding.wordCoeffs
  rw [evaluateOfFn]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs
  · simp only [Nat.cast_one, one_mul]
    exact powerTable_get x 23 c
  · simp only [Nat.cast_zero, zero_mul]

/-- Retain a constant interpolation cell without a field multiplication. -/
def interpolate {R : Type} [CommRing R] [DecidableEq R] (x a b : R) : R :=
  if a = b then a else a + x * (b-a)
/-- Skipping equal endpoints preserves exact multilinear interpolation. -/
theorem interpolate_eq {R : Type} [CommRing R] [DecidableEq R] (x a b : R) :
    interpolate x a b = a + x * (b-a) := by
  unfold interpolate
  split_ifs with same
  · rw [same, sub_self, mul_zero, add_zero]
  · rfl

/-- Fold adjacent values into a fixed-capacity buffer's active prefix. -/
def foldLoop {R : Type} [CommRing R] [DecidableEq R] {cap : Nat} (x : R) :
    (left start : Nat) → 2 * (start + left) ≤ cap → Vector R cap → Vector R cap
  | 0, _, _, values => values
  | left + 1, start, h, values =>
      let a := values[2 * start]'(by omega)
      let b := values[2 * start + 1]'(by omega)
      foldLoop x left (start + 1) (by omega)
        (values.set start (interpolate x a b) (by omega))
/-- Each folded cell is its original adjacent interpolation; other cells are preserved. -/
theorem foldLoop_get {R : Type} [CommRing R] [DecidableEq R] {cap : Nat} (x : R)
    (left start : Nat) (h : 2 * (start + left) ≤ cap) (values : Vector R cap)
    (j : Fin cap) :
    (foldLoop x left start h values)[j] =
      if hj : start ≤ j.val ∧ j.val < start + left then
        values[2*j.val]'(by omega) + x * (values[2*j.val+1]'(by omega) - values[2*j.val]'(by omega))
      else values[j] := by
  induction left generalizing start values with
  | zero => simp only [foldLoop.eq_1, show ¬ (start ≤ j.val ∧ j.val < start + 0) by omega, ↓reduceDIte]
  | succ left ih =>
    simp only [foldLoop.eq_2, interpolate_eq]
    rw [ih]
    simp only [Fin.getElem_fin]
    by_cases after : start + 1 ≤ j.val ∧ j.val < start + 1 + left
    · rw [dite_eq_left after, dite_eq_left (show start ≤ j.val ∧ j.val < start + (left+1) by omega)]
      simp only [Vector.getElem_set, show ¬ start = 2*j.val by omega,
        show ¬ start = 2*j.val+1 by omega, ↓reduceIte]
    · rw [dite_eq_right after]
      by_cases eq : start = j.val
      · subst start
        rw [dite_eq_left (by omega)]
        simp only [Vector.getElem_set, ↓reduceIte]
      · rw [dite_eq_right (by omega)]
        simp only [Vector.getElem_set, eq, ↓reduceIte]

/-- Evaluate an active power-of-two prefix while retaining the owned buffer. -/
def evalBuffer {R : Type} [CommRing R] [DecidableEq R] {cap : Nat} :
    (n : Nat) → 2^n ≤ cap → Vector R cap → Vector R n → R × Vector R cap
  | 0, h, values, _ => (values[0]'(by simp only [pow_zero] at h; omega), values)
  | n+1, h, values, point =>
      evalBuffer n (by rw [pow_succ] at h; omega)
        (foldLoop point.head (2^n) 0 (by simpa only [Nat.zero_add, pow_succ, Nat.mul_comm] using h) values)
        point.tail
/-- The fixed-capacity evaluator equals recursive multilinear interpolation. -/
theorem evalBuffer_eq {R : Type} [CommRing R] [DecidableEq R] {cap : Nat}
    (n : Nat) (h : 2^n ≤ cap) (values : Vector R cap) (point : Vector R n) :
    (evalBuffer n h values point).1 =
      CompPoly.CMlPolynomialEval.evalMleValues
        (Vector.ofFn fun i : Fin (2^n) => values[i.val]'(by have := i.isLt; omega)) point := by
  induction n generalizing values with
  | zero => simp only [evalBuffer.eq_1, CompPoly.CMlPolynomialEval.evalMleValues.eq_1, Vector.get_ofFn ]
  | succ n ih =>
    rw [evalBuffer.eq_2, ih]
    rw [CompPoly.CMlPolynomialEval.evalMleValues.eq_2]
    congr 1
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn, CompPoly.CMlPolynomialEval.evalMleStep, Vector.get_eq_getElem]
    have folded := foldLoop_get point.head (2^n) 0
      (by simpa only [Nat.zero_add, pow_succ, Nat.mul_comm] using h) values
      ⟨j, by rw [pow_succ] at h; omega⟩
    simp only [Fin.getElem_fin, Nat.zero_add,
      show 0 ≤ j ∧ j < 2^n from ⟨Nat.zero_le _, hj⟩, and_self, ↓reduceDIte] at folded
    rw [folded]
    ring

/-- Fill an existing buffer with a bounded coordinate family. -/
def fillLoop {A : Type} {cap : Nat} (f : Fin cap → A) :
    (left start : Nat) → start + left ≤ cap → Vector A cap → Vector A cap
  | 0, _, _, values => values
  | left+1, start, h, values =>
    fillLoop f left (start+1) (by omega) (values.set start (f ⟨start, by omega⟩) (by omega))
/-- Ordered buffer filling preserves every coordinate outside the filled interval. -/
theorem fillLoop_get {A : Type} {cap : Nat} (f : Fin cap → A)
    (left start : Nat) (h : start+left ≤ cap) (values : Vector A cap) (j : Fin cap) :
    (fillLoop f left start h values)[j] =
      if start ≤ j.val ∧ j.val < start+left then f j else values[j] := by
  induction left generalizing start values with
  | zero => simp only [fillLoop.eq_1, show ¬ (start ≤ j.val ∧ j.val < start + 0) by omega, ↓reduceIte]
  | succ left ih =>
    simp only [fillLoop.eq_2]
    rw [ih]
    by_cases after : start+1 ≤ j.val ∧ j.val < start+1+left
    · rw [ite_eq_left after, ite_eq_left (by omega)]
    · rw [ite_eq_right after]
      simp only [Fin.getElem_fin, Vector.getElem_set]
      by_cases eq : start = j.val
      · subst start
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
      · rw [ite_eq_right eq, ite_eq_right (by omega)]
/-- Complete filling equals coordinate materialization without allocating a fresh array. -/
theorem fillLoop_eq {A : Type} {cap : Nat} (f : Fin cap → A) (values : Vector A cap) :
    fillLoop f cap 0 (by omega) values = Vector.ofFn f := by
  apply Vector.ext
  intro j hj
  have get := fillLoop_get f cap 0 (by omega) values ⟨j,hj⟩
  simp only [Fin.getElem_fin, Nat.zero_add, Nat.zero_le, hj, and_self, ↓reduceIte] at get
  simpa only [Vector.getElem_ofFn] using get

open LeanVmSecurity.Keccak.Gkr
/-- The owned-buffer result is the mathematical multilinear extension of its active prefix. -/
theorem evalBuffer_mle {R : Type} [CommRing R] [DecidableEq R] {cap : Nat}
    (n : Nat) (h : 2^n ≤ cap) (values : Vector R cap) (point : Fin n → R) :
    (evalBuffer n h values (Vector.ofFn point)).1 =
      mle (fun i => values[i.val]'(by have := i.isLt; omega)) point := by
  rw [evalBuffer_eq, Wire.gkrMle_code]
  rfl
/-- Check a layer using a reusable interpolation buffer. -/
def layerBuffered {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (d : Fin 12) (c : Claim R p) (t : LayerTranscript R p) (buffer : Vector R 2048) :
    Bool × Vector R 2048 :=
  if (∑ i, c.mu i * projectMessage t.product i) + constantContribution d c = c.value then
    let values := fillLoop (fun j => if h : j.val < 1600 then c.weights ⟨j.val,h⟩ else 0)
      2048 0 (by omega) buffer
    let folded := evalBuffer 11 (by decide) values (Vector.ofFn t.positionPoint)
    let packEnd := roundsEnd (packOps c.point) t.packPolys t.packPoint (polyEval t.product t.point)
    let endValue := roundsEnd (fun _ => Sumcheck.compressedOps 2) t.positionPolys t.positionPoint packEnd
    let mu := muImage t.point
    let muSum := ∑ i : Fin 16, mu[i]
    (decide (endValue = eqEval c.point t.packPoint * folded.1 *
      (muSum*t.evaluations 0 + (muSum+t.evaluations 1)*t.evaluations 2)), folded.2)
  else (false, buffer)
/-- Reusing the interpolation buffer preserves every layer equation. -/
theorem layerBuffered_eq {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (d : Fin 12) (c : Claim R p) (t : LayerTranscript R p) (buffer : Vector R 2048) :
    (layerBuffered d c t buffer).1 = true ↔ layerValid d c t := by
  simp only [layerBuffered, fillLoop_eq, layerValid, cofactor_roundsValid,
    compressed_roundsValid, muImage_get, true_and]
  split_ifs with root
  · simp only [root, true_and, decide_eq_true_eq]
    rw [evalBuffer_mle]
    simp only [Vector.getElem_ofFn]
    rfl
  · simp only [root, false_and]

/-- The initial claim for public lanes independent of the instance coordinate. -/
def firstConstant {R : Type} [CommRing R] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p) : Claim R p where
  value := t.middleValue + t.segment * ∑ l, eqWeight t.lanePoint l.val * lanes l
  mu := fun i => eqWeight (fun b : Fin 4 => t.instancePoint ⟨b.val, by omega⟩) i.val
  point := Fin.lastCases t.segment (fun b : Fin p => t.instancePoint ⟨b.val+4, by omega⟩)
  weights := fun j => eqWeight t.lanePoint (j.val/64) * x^(j.val%64)
/-- Fixed public lanes eliminate their constant multilinear extensions exactly. -/
theorem firstConstant_eq {R : Type} [CommRing R] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p) :
    firstConstant x lanes t = firstClaim x (fun _ => lanes) t := by
  simp only [firstConstant, firstClaim, outputClaimAt, constant_mle]
/-- Share lane weights, low-instance weights and slice powers in the initial claim. -/
def firstPrepared {R : Type} [CommRing R] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p) : Claim R p :=
  let laneWeights := cubeWeights t.lanePoint
  let instanceWeights := cubeWeights (fun b : Fin 4 => t.instancePoint ⟨b.val, by omega⟩)
  let powers := powerTable x 63
  { value := t.middleValue + t.segment * ∑ l : Fin 25, laneWeights[l.val] * lanes l
    mu := fun i => instanceWeights[i]
    point := Fin.lastCases t.segment (fun b : Fin p => t.instancePoint ⟨b.val+4, by omega⟩)
    weights := fun j => laneWeights[j.val/64]'(by have := j.isLt; omega) * powers[j.val%64] }
/-- Prepared initial tensors preserve every public claim coordinate. -/
theorem firstPrepared_eq {R : Type} [CommRing R] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p) :
    firstPrepared x lanes t = firstConstant x lanes t := by
  simp only [firstPrepared, firstConstant, cubeWeights_shared, cubeWeightsShared_eq,
    Fin.getElem_fin, Vector.getElem_ofFn, powerTable_get_nat]
/-- Compile the initial claim with shared equality tensors and slice powers. -/
@[csimp] theorem firstConstant_prepared : @firstConstant = @firstPrepared := by
  funext R inst p x lanes t
  exact (firstPrepared_eq x lanes t).symm

/-- Accumulate one sparse transpose row without materializing its scaled entries. -/
@[macro_inline] def rowSum {R : Type} [CommRing R] (image : Vector R 1600)
    (row : List (Fin 1600 × Int)) (acc : R) : R :=
  row.foldl (fun total term => scaleCoefficient term.2 image[term.1] + total) acc
/-- Streaming a sparse transpose row preserves its coefficient sum. -/
theorem rowSum_eq {R : Type} [CommRing R] (image : Vector R 1600)
    (row : List (Fin 1600 × Int)) (acc : R) :
    rowSum image row acc = acc + (row.map fun term => scaleCoefficient term.2 image[term.1]).sum := by
  induction row generalizing acc with
  | nil => simp only [rowSum, List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons term row ih =>
    change rowSum image row (scaleCoefficient term.2 image[term.1] + acc) = _
    rw [ih, List.map_cons, List.sum_cons]
    ac_rfl
/-- Direct claims retain only the preceding layer and the fixed public lanes. -/
def constantClaim {R : Type} [CommRing R] [CharP R 2] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p) (d : Fin 13) : Claim R p :=
  if h : d.val = 0 then firstConstant x lanes t
  else nextClaimFast (t.layers ⟨d.val-1, by omega⟩)
/-- Direct public-lane claims equal the semantic layer claims. -/
theorem constantClaim_eq {R : Type} [CommRing R] [CharP R 2] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p) (d : Fin 13) :
    constantClaim x lanes t d = claimAt x (fun _ => lanes) t d := by
  simp only [constantClaim, claimAt, firstConstant_eq, nextClaim_code]
/-- Check successive layers with one scratch buffer shared by all interpolation rounds. -/
def layersBuffered {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p) :
    (left start : Nat) → start+left=12 → Vector R 2048 → Bool
  | 0, _, _, _ => @decide _ (openings (constantClaim x lanes t (Fin.last 12)) t)
  | left+1, start, h, buffer =>
    let c := cache (constantClaim x lanes t ⟨start, by omega⟩)
    let result := layerBuffered ⟨start,by omega⟩ c (t.layers ⟨start,by omega⟩) buffer
    result.1 && layersBuffered x lanes t left (start+1) (by omega) result.2
/-- Sequential buffer reuse checks exactly the remaining layers and terminal openings. -/
theorem layersBuffered_eq {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p)
    (left start : Nat) (h : start+left=12) (buffer : Vector R 2048) :
    layersBuffered x lanes t left start h buffer = true ↔
      (∀ i : Fin left, layerValid ⟨start+i.val,by omega⟩
        (claimAt x (fun _ => lanes) t ⟨start+i.val,by omega⟩) (t.layers ⟨start+i.val,by omega⟩)) ∧
      openingsValid (claimAt x (fun _ => lanes) t (Fin.last 12)) t := by
  induction left generalizing start buffer with
  | zero => simp only [layersBuffered.eq_1, decide_eq_true_eq, constantClaim_eq, Fin.forall_fin_zero, true_and]
  | succ left ih =>
    rw [layersBuffered.eq_2, Bool.and_eq_true, layerBuffered_eq, cache_eq, constantClaim_eq, ih]
    simp only [Fin.forall_fin_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_assoc,
      Nat.add_comm 1, and_assoc]

/-- Decide all GKR equations using one owned interpolation buffer across twelve layers. -/
def constantDecision {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p) :
    Decidable (Accepts x (fun _ => lanes) t) := by
  let result := layersBuffered x lanes t 12 0 rfl (Vector.replicate 2048 0)
  exact decidable_of_iff (result = true) (by
    simpa only [Accepts, Nat.zero_add, Fin.eta, Fin.castSucc, Fin.castAdd, Fin.castLE] using
      (layersBuffered_eq x lanes t 12 0 rfl (Vector.replicate 2048 0)))

open BF64
/-- Integer word-field coefficients depend only on their parity. -/
theorem coefficientParity (c : Int) :
    (c : WordExt3) = if c % 2 = 0 then 0 else 1 := by
  have residue := congrArg (fun z : Int => (z : WordExt3)) (Int.emod_add_mul_ediv c 2)
  have two : (2 : WordExt3) = 0 := CharP.cast_eq_zero _ 2
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, two,
    zero_mul, add_zero] at residue
  rw [← residue]
  split_ifs with even
  · rw [even, Int.cast_zero]
  · have odd : c % 2 = 1 := by omega
    rw [odd, Int.cast_one]
/-- Retain precisely the nonzero word-field indices of an integer sparse row. -/
def parityRow (row : List (Fin 1600 × Int)) : List (Fin 1600) :=
  (row.filter fun term => term.2 % 2 != 0).map Prod.fst
/-- Coefficient parity removes zero terms and preserves every unit term. -/
theorem parityRow_sum (image : Vector WordExt3 1600) (row : List (Fin 1600 × Int)) :
    ((parityRow row).map fun i => image[i]).sum =
      (row.map fun term => scaleCoefficient term.2 image[term.1]).sum := by
  induction row with
  | nil => rfl
  | cons term row ih =>
    simp only [parityRow, List.filter_cons, List.map_cons, List.sum_cons]
    simp only [parityRow, List.map_map, Function.comp_def] at ih
    by_cases even : term.2 % 2 = 0
    · simp only [bne_iff_ne, even, ne_eq, not_true_eq_false,
        ite_false, List.map_map, Function.comp_def]
      rw [scaleCoefficient_eq, coefficientParity, ite_eq_left even, mul_zero, zero_add]
      exact ih
    · simp only [bne_iff_ne, even, ne_eq, not_false_eq_true, ite_true,
        List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      rw [scaleCoefficient_eq, coefficientParity, ite_eq_right even, mul_one]
      exact congrArg (image[term.1] + ·) ih
/-- Immutable transpose rows retain only live word-field indices. -/
def parityRows : Vector (List (Fin 1600)) 1600 := transposeRows.map parityRow
/-- Accumulate a parity row through three unboxed polynomial-basis words. -/
def parityWords (image : Vector WordExt3 1600) : List (Fin 1600) → UInt64 → UInt64 → UInt64 → WordExt3
  | [], a0,a1,a2 => ⟨⟨a0⟩,⟨a1⟩,⟨a2⟩⟩
  | i :: rest,a0,a1,a2 =>
    let value := image[i]
    parityWords image rest (a0 ^^^ value.c0.val) (a1 ^^^ value.c1.val) (a2 ^^^ value.c2.val)
/-- Unboxed parity accumulation preserves every finite word sum. -/
theorem parityWords_eq (image : Vector WordExt3 1600) (row : List (Fin 1600)) (acc : WordExt3) :
    parityWords image row acc.c0.val acc.c1.val acc.c2.val =
      acc + (row.map fun i => image[i]).sum := by
  induction row generalizing acc with
  | nil => simp only [parityWords.eq_1, List.map_nil, List.sum_nil, add_zero]
  | cons i row ih =>
    change parityWords image row (acc+image[i]).c0.val (acc+image[i]).c1.val (acc+image[i]).c2.val = _
    rw [ih, List.map_cons, List.sum_cons, add_assoc]
/-- A row with erased zero coefficients preserves the exact integer-coefficient sum. -/
theorem parityWords_row (image : Vector WordExt3 1600) (row : List (Fin 1600 × Int)) :
    parityWords image (parityRow row) 0 0 0 =
      (row.map fun term => scaleCoefficient term.2 image[term.1]).sum := by
  change parityWords image (parityRow row) (0:WordExt3).c0.val (0:WordExt3).c1.val (0:WordExt3).c2.val = _
  rw [parityWords_eq, zero_add, parityRow_sum]

/-- Sparse word rows share the prepared position image without copying it. -/
def nextClaimWords {p : Nat} (t : LayerTranscript WordExt3 p) : Claim WordExt3 p :=
  let weights := positionWeights t.positionPoint t.beta
  let betaSquared := t.beta ^ 2
  let mu := muImage t.point
  { value := t.evaluations 0 + t.beta * t.evaluations 1 + betaSquared * t.evaluations 2
    mu := fun i => mu[i]
    point := t.packPoint
    weights := fun i => parityWords weights parityRows[i] 0 0 0 }

/-- Unboxed sparse word rows retain every outgoing claim coordinate. -/
theorem nextClaimWords_eq {p : Nat} (t : LayerTranscript WordExt3 p) :
    nextClaimWords t = nextClaimShared t := by
  let image := positionWeights t.positionPoint t.beta
  have materialize : (Vector.ofFn fun i : Fin 1600 => image[i]) = image := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn, Fin.getElem_fin]
  unfold nextClaimWords nextClaimShared linearTransposeFast
  simp only [muImage_get]
  change ({ value := _, mu := _, point := _, weights := fun i => parityWords image parityRows[i] 0 0 0 } : Claim WordExt3 p) =
    ({ value := _, mu := _, point := _, weights := fun i => ((transposeRows[i]).map fun term =>
      scaleCoefficient term.2 (Vector.ofFn fun j : Fin 1600 => image[j])[term.1]).sum } : Claim WordExt3 p)
  rw [materialize]
  congr 1
  funext i
  simpa only [parityRows, Fin.getElem_fin, Vector.getElem_map] using
    parityWords_row image transposeRows[i.val]


/-- Word claims retain the preceding layer's prepared position image. -/
def constantClaimWords {p : Nat} (x : WordExt3) (lanes : Fin 25 → WordExt3)
    (t : Transcript WordExt3 p) (d : Fin 13) : Claim WordExt3 p :=
  if h : d.val = 0 then firstConstant x lanes t
  else nextClaimWords (t.layers ⟨d.val-1, by omega⟩)

/-- Prepared word claims equal the generic buffered claims. -/
theorem constantClaimWords_eq {p : Nat} (x : WordExt3) (lanes : Fin 25 → WordExt3)
    (t : Transcript WordExt3 p) (d : Fin 13) :
    constantClaimWords x lanes t d = constantClaim x lanes t d := by
  simp only [constantClaimWords, constantClaim, nextClaimWords_eq, nextClaim_shared]

/-- Share the slot equality tensor and both segment factors across all sixty-four slices. -/
def inputLaneWeights {R : Type} [CommRing R] {p : Nat} (c : Claim R p) (point : Fin 6 → R) : Vector R 25 :=
  let slots := cubeWeights point
  let segment := c.point (Fin.last p)
  Vector.ofFn fun lane : Fin 25 =>
    (1-segment) * slots[lane.val] + segment * slots[lane.val+25]'(by omega)
/-- Sum the two segment slots of each lane before applying its slice weight. -/
def inputMleShared {R : Type} [CommRing R] {p : Nat} (c : Claim R p)
    (weights : Vector R 25) (z : Fin 64) : R :=
  ∑ lane : Fin 25, weights[lane] * c.weights ⟨64*lane.val+z.val,by omega⟩
/-- Pairing both segment slots preserves the complete input-opening multilinear extension. -/
theorem inputMleShared_eq {R : Type} [CommRing R] [CharP R 2] {p : Nat} (c : Claim R p)
    (point : Fin 6 → R) (z : Fin 64) :
    inputMleShared c (inputLaneWeights c point) z = mle (fun slot => inputWeight c slot z) point := by
  unfold inputMleShared inputLaneWeights mle
  simp only [cubeWeights_shared, cubeWeightsShared_eq, Fin.getElem_fin, Vector.getElem_ofFn]
  change _ = ∑ slot : Fin (25+(25+14)), _
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have first (lane : Fin 25) : inputWeight c (Fin.castAdd (25+14) lane) z =
      (1-c.point (Fin.last p)) * c.weights ⟨64*lane.val+z.val,by omega⟩ := by
    simp only [inputWeight, Fin.val_castAdd, show lane.val < 50 by omega, ↓reduceDIte,
      lane.isLt, ↓reduceIte, Nat.mod_eq_of_lt lane.isLt]
  have second (lane : Fin 25) : inputWeight c (Fin.natAdd 25 (Fin.castAdd 14 lane)) z =
      c.point (Fin.last p) * c.weights ⟨64*lane.val+z.val,by omega⟩ := by
    simp only [inputWeight, Fin.val_natAdd, Fin.val_castAdd, show 25+lane.val < 50 by omega,
      ↓reduceDIte, show ¬25+lane.val < 25 by omega, ↓reduceIte,
      Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt lane.isLt, Nat.zero_add]
  have last (lane : Fin 14) : inputWeight c (Fin.natAdd 25 (Fin.natAdd 25 lane)) z = 0 := by
    simp only [inputWeight, Fin.val_natAdd, show ¬25+(25+lane.val) < 50 by omega, ↓reduceDIte]
  simp only [first, second, last, mul_zero, Finset.sum_const_zero, add_zero,
    Fin.val_castAdd, Fin.val_natAdd]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro lane _
  simp only [Nat.add_comm lane.val 25]
  ring
/-- Check terminal openings with one slot tensor shared by all slice equations. -/
@[noinline] def openingsSharedRaw {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (c : Claim R p) (t : Transcript R p) : Decidable (openingsValid c t) := by
  let weights := inputLaneWeights c (fun i : Fin 6 => t.openings.inputPoint ⟨i.val+4,by omega⟩)
  let checked :=
    roundsValid (fun _ => Sumcheck.compressedOps 1) t.openings.outputPolys t.openings.outputPoint t.middleValue ∧
    roundsEnd (fun _ => Sumcheck.compressedOps 1) t.openings.outputPolys t.openings.outputPoint t.middleValue =
      mle (fun slot : Fin 64 => if h : 25 ≤ slot.val ∧ slot.val < 50 then
        (1-t.segment)*eqWeight t.lanePoint (slot.val-25) else 0)
        t.openings.outputPoint * t.openings.outputValue ∧
    roundsValid (fun _ => Sumcheck.compressedOps 1) t.openings.inputPolys t.openings.inputPoint c.value ∧
    roundsEnd (fun _ => Sumcheck.compressedOps 1) t.openings.inputPolys t.openings.inputPoint c.value =
      mle c.mu (fun i : Fin 4 => t.openings.inputPoint ⟨i.val,by omega⟩) *
        ∑ z, inputMleShared c weights z * t.openings.slices z
  letI : Decidable checked := by dsimp only [checked]; infer_instance
  exact decidable_of_iff checked (by
    dsimp only [checked, weights]
    simp only [inputMleShared_eq]
    rfl)
/-- Share the terminal claim and its slot tensor across both opening sumchecks. -/
def openingsShared {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (c : Claim R p) (t : Transcript R p) : Decidable (openingsValid c t) := by
  letI := openingsSharedRaw (cache c) t
  exact decidable_of_iff (openingsValid (cache c) t) (by rw [cache_eq])

/-- Compiled terminal openings reuse their exact paired slot weights. -/
@[csimp] theorem openings_shared : @openings = @openingsShared := by
  funext R ring characteristic equality p c t
  exact Subsingleton.elim _ _

/-- Check word layers with unboxed sparse row sums and one reused interpolation buffer. -/
def layersWords {p : Nat} (x : WordExt3) (lanes : Fin 25 → WordExt3) (t : Transcript WordExt3 p) :
    (left start : Nat) → start+left=12 → Vector WordExt3 2048 → Bool
  | 0, _, _, _ => @decide _ (openings (constantClaimWords x lanes t (Fin.last 12)) t)
  | left+1, start, h, buffer =>
    let c := cache (constantClaimWords x lanes t ⟨start, by omega⟩)
    let result := layerBuffered ⟨start,by omega⟩ c (t.layers ⟨start,by omega⟩) buffer
    result.1 && layersWords x lanes t left (start+1) (by omega) result.2

/-- Monomorphic word checking preserves every buffered layer and opening decision. -/
theorem layersWords_eq {p : Nat} (x : WordExt3) (lanes : Fin 25 → WordExt3) (t : Transcript WordExt3 p)
    (left start : Nat) (h : start+left=12) (buffer : Vector WordExt3 2048) :
    layersWords x lanes t left start h buffer = layersBuffered x lanes t left start h buffer := by
  induction left generalizing start buffer with
  | zero =>
    exact congrArg (fun c : Claim WordExt3 p => @decide _ (openings c t))
      (constantClaimWords_eq x lanes t (Fin.last 12))
  | succ left ih => simp only [layersWords.eq_2, layersBuffered.eq_2, constantClaimWords_eq, ih]

/-- Decide word GKR acceptance while retaining unboxed sparse accumulators. -/
def constantWordsDecision {p : Nat} (x : WordExt3) (lanes : Fin 25 → WordExt3) (t : Transcript WordExt3 p) :
    Decidable (Accepts x (fun _ => lanes) t) := by
  let result := layersWords x lanes t 12 0 rfl (Vector.replicate 2048 0)
  exact decidable_of_iff (result = true) (by
    rw [show result = layersBuffered x lanes t 12 0 rfl (Vector.replicate 2048 0) from layersWords_eq x lanes t 12 0 rfl _]
    simpa only [Accepts, Nat.zero_add, Fin.eta, Fin.castSucc, Fin.castAdd, Fin.castLE] using
      (layersBuffered_eq x lanes t 12 0 rfl (Vector.replicate 2048 0)))

/-- Decide exact GKR acceptance while retaining all arithmetic in the three-word carrier. -/
def decision {p : Nat} (x : E) (out : LeanVmSecurity.Compose.TableOutput)
    (t : Transcript E p) : Decidable (Accepts x (LeanVmSecurity.Compose.outputTable p out) t) := by
  let e := BF64.WordExt3.ringEquiv.symm.toRingHom
  let lanes := cachedFn (fun i => e (LeanVmSecurity.Compose.outputValues out i))
  let prepared := prepareTranscript (t.map e)
  letI := constantWordsDecision (e x) lanes prepared
  exact decidable_of_iff (Accepts (e x) (fun _ => lanes) prepared) (by
    simp only [prepared, prepareTranscript_eq, lanes, cachedFn_eq]
    exact map_accepts_iff e BF64.WordExt3.ringEquiv.symm.injective _ _ _)
end LeanVmSecurity.Wire.WordGkr

namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field

/-- Compiled GKR checks use the exactly equal three-word decision procedure. -/
@[csimp] theorem gkrDecidable_word : @gkrDecidable = @WordGkr.decision := by
  funext p x out t
  exact Subsingleton.elim _ _

/-- Decide public shape and GKR equations with a prepared word transcript. -/
def publicWordDecidable (prog : Semantics.Program) (layout : Protocol.Layout) {p : Nat}
    (out : Compose.TableOutput) (t : Keccak.Gkr.Transcript E p) :
    Decidable (publicAccepted prog layout out t) := by
  letI := WordGkr.decision (ofK g) out t
  unfold publicAccepted
  cases out <;> infer_instance

/-- Every public check retains its specification predicate under word execution. -/
@[csimp] theorem publicDecidable_word : @publicDecidable = @publicWordDecidable := by
  funext prog layout p out t
  exact Subsingleton.elim _ _
end LeanVmSecurity.Wire
