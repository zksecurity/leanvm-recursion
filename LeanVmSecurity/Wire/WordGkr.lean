/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Checks
public import LeanVmSecurity.Keccak.Gkr.Transport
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
/-- Decide one layer over a materialized claim in its coefficient ring. -/
@[noinline] def layerRaw {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (d : Fin 12) (c : Claim R p) (t : LayerTranscript R p) : Decidable (layerValid d c t) := by
  unfold layerValid
  infer_instance
/-- Share position, instance and pack weights throughout a layer check. -/
def layer {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (d : Fin 12) (c : Claim R p) (t : LayerTranscript R p) : Decidable (layerValid d c t) := by
  letI := layerRaw d (cache c) t
  exact decidable_of_iff (layerValid d (cache c) t) (by rw [cache_eq])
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
/-- Decide all twelve layers and openings with fixed public output lanes. -/
def constantDecision {R : Type} [CommRing R] [CharP R 2] [DecidableEq R] {p : Nat}
    (x : R) (lanes : Fin 25 → R) (t : Transcript R p) :
    Decidable (Accepts x (fun _ => lanes) t) := by
  letI := fun (d : Fin 12) (c : Claim R p) (t : LayerTranscript R p) => layer d c t
  letI := fun (c : Claim R p) (t : Transcript R p) => openings c t
  unfold Accepts claimAt
  simp only [firstClaim, outputClaimAt, constant_mle, nextClaim_code]
  infer_instance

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

/-- Decide exact GKR acceptance while retaining all arithmetic in the three-word carrier. -/
def decision {p : Nat} (x : E) (out : LeanVmSecurity.Compose.TableOutput)
    (t : Transcript E p) : Decidable (Accepts x (LeanVmSecurity.Compose.outputTable p out) t) := by
  let e := BF64.WordExt3.ringEquiv.symm.toRingHom
  let lanes := cachedFn (fun i => e (LeanVmSecurity.Compose.outputValues out i))
  let prepared := prepareTranscript (t.map e)
  letI := constantDecision (e x) lanes prepared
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
