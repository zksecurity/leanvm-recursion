/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.ResidualPhases
public import LeanVmSecurity.Keccak.Gkr.StateImages
public import LeanVmSecurity.Keccak.Gkr.Tensor
public import LeanVmSecurity.Compose.MaskedMle

/-! Shared candidate state images and sparse scalar residual evaluations. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace LeanVmSecurity.Keccak.Gkr
open LeanVmSecurity.Field LeanVmSecurity.Protocol

/-- Retain a claim's finite scalar data before repeated residual evaluations. -/
@[noinline, nospecialize] def cacheClaim {R : Type} {p : Nat} (claim : Claim R p) : Claim R p :=
  let mu := Vector.ofFn claim.mu
  let point := Vector.ofFn claim.point
  let weights := Vector.ofFn claim.weights
  { value := claim.value
    mu := fun i => mu[i.val]
    point := fun i => point[i.val]
    weights := fun i => weights[i.val] }

/-- Materializing a claim preserves all of its fields exactly. -/
theorem cacheClaim_eq {R : Type} {p : Nat} (claim : Claim R p) : cacheClaim claim = claim := by
  cases claim
  simp only [cacheClaim, Vector.getElem_ofFn]

/-- Select a prefix's claim and retain its sparse-transposed weights once. -/
@[noinline, nospecialize] def claimAtCached {R : Type} [CommRing R] [CharP R 2] {p : Nat}
    (x : R) (output : Fin (2 ^ (p + 4)) → Fin 25 → R) (t : Transcript R p)
    (d : Fin 13) : Claim R p :=
  cacheClaim (if h : d.val = 0 then firstClaim x output t
    else nextClaim (t.layers ⟨d.val - 1, by omega⟩))

/-- Cached prefix claims compute the exact authored claim at every layer. -/
@[csimp] theorem claimAt_code : @claimAt = @claimAtCached := by
  funext R ring characteristic p x output t d
  simp only [claimAtCached, cacheClaim_eq, claimAt]

/-- Boolean scalar multiplication reads zero and unit bits directly. -/
def bitScale (value : E) (bit : ZMod 2) : E := if bit = 0 then 0 else value

/-- Direct Boolean scaling equals the scalar embedding into the extension field. -/
theorem bitScale_eq (value : E) (bit : ZMod 2) :
    bitScale value bit = value * ZMod.castHom (dvd_refl 2) E bit := by
  have cases : bit = 0 ∨ bit = 1 := by
    fin_cases bit
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases cases with rfl | rfl <;> simp [bitScale]

/-- Interpolate cached linear bits, omitting zero equality weights before reading their lane. -/
def linearAtPackCached {p : Nat} (image : LinearImages p) (mu : Vector E 16)
    (r : Fin (p + 1) → E) (j : Fin 1600) : E :=
  ∑ m : Fin 2, ∑ b : Fin (2 ^ p),
    let weight := eqWeight r (b.val + 2 ^ p * m.val)
    if weight = 0 then 0 else weight * ∑ i : Fin 16,
      bitScale mu[i.val] (((image[m.val])[b.val])[i.val])[j.val]

/-- The cached interpolation retains the exact packed linear field value. -/
theorem linearAtPackCached_eq {p : Nat} (q : Witness p) (d : Fin 12) (s : E)
    (r : Fin (p + 1) → E) (j : Fin 1600) :
    linearAtPackCached (linearImages q d) (Vector.ofFn (muAt s)) r j =
      Executable.linearAtPack q d s r j := by
  unfold linearAtPackCached Executable.linearAtPack
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  split_ifs with zero
  · simp only [zero, zero_mul]
  · simp only [bitScale_eq, Vector.getElem_ofFn, linearImages_get]

/-- Materialize the interpolated packed-linear table with shared nonzero pack weights. -/
@[noinline, nospecialize] def positionTable {p : Nat} (image : LinearImages p)
    (s : E) (r : Fin (p + 1) → E) : Vector E 1600 :=
  let mu := Vector.ofFn (muAt s)
  let weights : Vector (Vector E (2 ^ p)) 2 := Vector.ofFn fun m =>
    Vector.ofFn fun b => eqWeight r (b.val + 2 ^ p * m.val)
  let active := (Finset.univ : Finset (Fin 2 × Fin (2 ^ p))).filter fun pair =>
    weights[pair.1.val][pair.2.val] ≠ 0
  Vector.ofFn fun j => ∑ pair ∈ active,
    weights[pair.1.val][pair.2.val] * ∑ i : Fin 16,
      bitScale mu[i.val] (((image[pair.1.val])[pair.2.val])[i.val])[j.val]

/-- Every materialized packed-linear position agrees with the mathematical value. -/
theorem positionTable_get {p : Nat} (q : Witness p) (d : Fin 12) (s : E)
    (r : Fin (p + 1) → E) (j : Fin 1600) :
    (positionTable (linearImages q d) s r)[j.val] = Executable.linearAtPack q d s r j := by
  rw [← linearAtPackCached_eq]
  simp only [positionTable, Vector.getElem_ofFn, Finset.sum_filter, linearAtPackCached,
    Fintype.sum_prod_type, ite_not]

/-- Evaluate the pack summand with one materialized packed-linear table. -/
def packSummandCached {p : Nat} (image : LinearImages p) (c : Claim E p)
    (s : E) (r : Fin (p + 1) → E) : E :=
  let one := ∑ i, muAt s i
  let a := positionTable image s r
  eqEval c.point r * ∑ j : Fin 1600,
    c.weights j * (one * a[j.val] + (one + a[(along j 1).val]) * a[(along j 2).val])

/-- Shared pack evaluation preserves the authored cubic summand. -/
theorem packSummandCached_eq {p : Nat} (q : Witness p) (d : Fin 12) (c : Claim E p)
    (s : E) (r : Fin (p + 1) → E) :
    packSummandCached (linearImages q d) c s r = Executable.packSummand q d c s r := by
  simp only [packSummandCached, positionTable_get, Executable.packSummand]

/-- Interpolate a shifted cached position through the certified sparse evaluator. -/
def shiftedCached (a : Vector E 1600) (z : Fin 11 → E) (shift : Nat) : E :=
  Compose.mleExecutable (fun j : Fin 2048 =>
    if h : j.val < 1600 then a[(along ⟨j.val, h⟩ shift).val] else 0) z

/-- Cached shifted values agree with their authored polynomial evaluations. -/
theorem shiftedCached_eq {p : Nat} (q : Witness p) (d : Fin 12) (s : E)
    (r : Fin (p + 1) → E) (z : Fin 11 → E) (shift : Nat) :
    shiftedCached (positionTable (linearImages q d) s r) z shift =
      Executable.shiftedEvaluation q d s r z shift := by
  simp only [shiftedCached, Compose.mleExecutable_eq, positionTable_get, Executable.shiftedEvaluation]

/-- The position summand interpolates one shared packed-linear table. -/
def positionSummandCached {p : Nat} (a : Vector E 1600) (c : Claim E p)
    (t : LayerTranscript E p) (z : Fin 11 → E) : E :=
  let one := ∑ i, muAt t.point i
  let shifted := shiftedCached a z
  eqEval c.point t.packPoint *
    Compose.mleExecutable (fun j : Fin 2048 => if h : j.val < 1600 then c.weights ⟨j.val, h⟩ else 0) z *
      (one * shifted 0 + (one + shifted 1) * shifted 2)

/-- Shared position interpolation preserves the authored cubic summand. -/
theorem positionSummandCached_eq {p : Nat} (q : Witness p) (d : Fin 12) (c : Claim E p)
    (t : LayerTranscript E p) (z : Fin 11 → E) :
    positionSummandCached (positionTable (linearImages q d) t.point t.packPoint) c t z =
      Executable.positionSummand q d c t z := by
  simp only [positionSummandCached, Compose.mleExecutable_eq, shiftedCached_eq, Executable.positionSummand]

/-- Sparse interpolation evaluates the committed-middle opening summand. -/
def wordSummandCached {p : Nat} (x : E) (q : Witness p) (t : Transcript E p) (r : Fin 6 → E) : E :=
  Compose.mleExecutable (fun slot : Fin 64 => if _h : 25 ≤ slot.val ∧ slot.val < 50 then
    (1 - t.segment) * eqWeight t.lanePoint (slot.val - 25) else 0) r *
    Compose.mleExecutable (fun slot => Compose.mleExecutable (fun b => laneValue x (q b slot)) t.instancePoint) r

/-- Sparse middle-word evaluation equals its function-point specification. -/
theorem wordSummandCached_eq {p : Nat} (x : E) (q : Witness p) (t : Transcript E p) (r : Fin 6 → E) :
    wordSummandCached x q t r = wordSummand x q t r := by
  simp only [wordSummandCached, Compose.mleExecutable_eq, wordSummand]
  rfl

/-- Sparse nested interpolation evaluates the committed input-bit opening summand. -/
def inputSummandCached {p : Nat} (q : Witness p) (t : Transcript E p) (r : Fin 10 → E) : E :=
  let c := nextClaim (t.layers (Fin.last 11))
  let low : Fin 4 → E := fun i => r ⟨i.val, by omega⟩
  let slot : Fin 6 → E := fun i => r ⟨i.val + 4, by omega⟩
  let inst : Fin (p + 4) → E := fun i => if h : i.val < 4 then low ⟨i.val, h⟩
    else c.point ⟨i.val - 4, by omega⟩
  Compose.mleExecutable c.mu low * ∑ z : Fin 64,
    Compose.mleExecutable (fun s => inputWeight c s z) slot *
      Compose.mleExecutable (fun s => Compose.mleExecutable
        (fun b => ZMod.castHom (dvd_refl 2) E (q b s z)) inst) slot

/-- Sparse input-bit evaluation equals the authored quadratic summand. -/
theorem inputSummandCached_eq {p : Nat} (q : Witness p) (t : Transcript E p) (r : Fin 10 → E) :
    inputSummandCached q t r = Executable.inputSummand q t r := by
  simp only [inputSummandCached, Compose.mleExecutable_eq, Executable.inputSummand]

/-- A proved scalar replacement retains an erased evaluator's degree certificate. -/
def withValue {degree : Nat} (original : Erased (RootEvaluator degree))
    (value : E → E) (correct : ∀ r, value r = original.out.value r) : RootEvaluator degree where
  value := value
  bounded := by
    obtain ⟨polynomial, evaluation⟩ := original.out.bounded
    exact ⟨polynomial, fun r => (correct r).trans (evaluation r)⟩

/-- Equal scalar functions determine equal bounded evaluators. -/
theorem rootEvaluator_ext {degree : Nat} (a b : RootEvaluator degree) (same : a.value = b.value) : a = b := by
  cases a
  cases b
  cases same
  rfl

/-- Construct the product discrepancy with shared candidate linear images. -/
def productEvaluatorCached {p : Nat} (q : Witness p) (d : Fin 12) (claim : Claim E p) : RootEvaluator 46 :=
  let image := linearImages q d
  withValue (Erased.mk (productEvaluator q d claim))
    (fun r => residualSum (packSummandCached image claim r) (fun _ => 0) 0)
    (fun r => by dsimp only [image]; simp only [Erased.out_mk, productEvaluator, funext (packSummandCached_eq q d claim r)])

/-- Shared product construction preserves the complete bounded evaluator. -/
@[csimp] theorem productEvaluator_code : @productEvaluator = @productEvaluatorCached := by
  funext p q d claim
  apply rootEvaluator_ext
  funext r
  simp only [productEvaluatorCached, withValue, productEvaluator, funext (packSummandCached_eq q d claim r)]

/-- Construct a pack residual with one shared candidate state image. -/
def packDiscrepancyCached {p : Nat} (x : E) (output : Fin (2 ^ (p + 4)) → Fin 25 → E)
    (q : Witness p) (d : Fin 12) (t : Transcript E p) (i : Fin (p + 1)) : RootEvaluator 3 :=
  let image := linearImages q d
  let c := claimAt x output t d.castSucc
  let layer := t.layers d
  withValue (Erased.mk (packDiscrepancy x output q d t i))
    (fun r => residualSum (packSummandCached image c layer.point)
      (Function.update layer.packPoint i r) (i.val + 1) -
      ((packOps c.point) i).evaluate
        (runningValue (packOps c.point) layer.packPolys layer.packPoint
          (polyEval layer.product layer.point) i.val) (layer.packPolys i) r)
    (fun r => by dsimp only [image, c, layer]; simp only [Erased.out_mk, packDiscrepancy, RootEvaluator.sub,
      residualEvaluator, sentEvaluator, funext (packSummandCached_eq q d (claimAt x output t d.castSucc) (t.layers d).point)])

/-- Shared pack state images preserve the exact discrepancy evaluator. -/
@[csimp] theorem packDiscrepancy_code : @packDiscrepancy = @packDiscrepancyCached := by
  funext p x output q d t i
  apply rootEvaluator_ext
  funext r
  simp only [packDiscrepancyCached, withValue, packDiscrepancy, RootEvaluator.sub,
    residualEvaluator, sentEvaluator, funext (packSummandCached_eq q d (claimAt x output t d.castSucc) (t.layers d).point)]

/-- Construct a position residual with one shared packed-linear table. -/
def positionDiscrepancyCached {p : Nat} (x : E) (output : Fin (2 ^ (p + 4)) → Fin 25 → E)
    (q : Witness p) (d : Fin 12) (t : Transcript E p) (i : Fin 11) : RootEvaluator 3 :=
  let c := claimAt x output t d.castSucc
  let layer := t.layers d
  let a := positionTable (linearImages q d) layer.point layer.packPoint
  withValue (Erased.mk (positionDiscrepancy x output q d t i))
    (fun r => residualSum (positionSummandCached a c layer)
      (Function.update layer.positionPoint i r) (i.val + 1) -
      (Sumcheck.compressedOps 2).evaluate
        (runningValue (fun _ => Sumcheck.compressedOps 2) layer.positionPolys layer.positionPoint
          (roundsEnd (packOps c.point) layer.packPolys layer.packPoint
            (polyEval layer.product layer.point)) i.val) (layer.positionPolys i) r)
    (fun r => by dsimp only [a, c, layer]; simp only [Erased.out_mk, positionDiscrepancy, RootEvaluator.sub,
      residualEvaluator, sentEvaluator, funext (positionSummandCached_eq q d (claimAt x output t d.castSucc) (t.layers d))])

/-- Shared position tables preserve the exact discrepancy evaluator. -/
@[csimp] theorem positionDiscrepancy_code : @positionDiscrepancy = @positionDiscrepancyCached := by
  funext p x output q d t i
  apply rootEvaluator_ext
  funext r
  simp only [positionDiscrepancyCached, withValue, positionDiscrepancy, RootEvaluator.sub,
    residualEvaluator, sentEvaluator, funext (positionSummandCached_eq q d (claimAt x output t d.castSucc) (t.layers d))]

/-- Construct the shifted-value batch discrepancy from a shared position table. -/
def betaEvaluatorCached {p : Nat} (q : Witness p) (d : Fin 12) (t : LayerTranscript E p) : RootEvaluator 2 :=
  let a := positionTable (linearImages q d) t.point t.packPoint
  withValue (Erased.mk (betaEvaluator q d t))
    (fun r => polyEval (fun k : Fin 3 => shiftedCached a t.positionPoint k.val) r - polyEval t.evaluations r)
    (fun r => by dsimp only [a]; simp only [Erased.out_mk, betaEvaluator, RootEvaluator.sub, messageEvaluator, shiftedCached_eq])

/-- Shared shifted tables preserve the exact batch discrepancy evaluator. -/
@[csimp] theorem betaEvaluator_code : @betaEvaluator = @betaEvaluatorCached := by
  funext p q d t
  apply rootEvaluator_ext
  funext r
  simp only [betaEvaluatorCached, withValue, betaEvaluator, RootEvaluator.sub, messageEvaluator, shiftedCached_eq]

/-- Construct a committed-middle discrepancy with sparse interpolation. -/
def wordDiscrepancyCached {p : Nat} (x : E) (q : Witness p) (t : Transcript E p) (i : Fin 6) : RootEvaluator 2 :=
  withValue (Erased.mk (wordDiscrepancy x q t i))
    (fun r => residualSum (wordSummandCached x q t) (Function.update t.openings.outputPoint i r) (i.val + 1) -
      (Sumcheck.compressedOps 1).evaluate
        (runningValue (fun _ => Sumcheck.compressedOps 1) t.openings.outputPolys t.openings.outputPoint
          t.middleValue i.val) (t.openings.outputPolys i) r)
    (fun r => by simp only [Erased.out_mk, wordDiscrepancy, RootEvaluator.sub,
      residualEvaluator, sentEvaluator, funext (wordSummandCached_eq x q t)])

/-- Sparse middle-word interpolation preserves the exact discrepancy evaluator. -/
@[csimp] theorem wordDiscrepancy_code : @wordDiscrepancy = @wordDiscrepancyCached := by
  funext p x q t i
  apply rootEvaluator_ext
  funext r
  simp only [wordDiscrepancyCached, withValue, wordDiscrepancy, RootEvaluator.sub,
    residualEvaluator, sentEvaluator, funext (wordSummandCached_eq x q t)]

/-- Construct a committed-input discrepancy with sparse interpolation. -/
def inputDiscrepancyCached {p : Nat} (x : E) (output : Fin (2 ^ (p + 4)) → Fin 25 → E)
    (q : Witness p) (t : Transcript E p) (i : Fin 10) : RootEvaluator 2 :=
  withValue (Erased.mk (inputDiscrepancy x output q t i))
    (fun r => residualSum (inputSummandCached q t) (Function.update t.openings.inputPoint i r) (i.val + 1) -
      (Sumcheck.compressedOps 1).evaluate
        (runningValue (fun _ => Sumcheck.compressedOps 1) t.openings.inputPolys t.openings.inputPoint
          (claimAt x output t (Fin.last 12)).value i.val) (t.openings.inputPolys i) r)
    (fun r => by simp only [Erased.out_mk, inputDiscrepancy, RootEvaluator.sub,
      residualEvaluator, sentEvaluator, funext (inputSummandCached_eq q t)])

/-- Sparse input-bit interpolation preserves the exact discrepancy evaluator. -/
@[csimp] theorem inputDiscrepancy_code : @inputDiscrepancy = @inputDiscrepancyCached := by
  funext p x output q t i
  apply rootEvaluator_ext
  funext r
  simp only [inputDiscrepancyCached, withValue, inputDiscrepancy, RootEvaluator.sub,
    residualEvaluator, sentEvaluator, funext (inputSummandCached_eq q t)]

end LeanVmSecurity.Keccak.Gkr
