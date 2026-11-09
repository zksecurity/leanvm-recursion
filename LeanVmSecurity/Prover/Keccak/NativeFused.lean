/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.SharedPack
public import LeanVmSecurity.Prover.Keccak.Position8

/-! Keccak layers with certified fused restrictions and retained endpoint messages. -/
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open LeanVmSecurity.Keccak BF64
/-- Prove one backwards layer and return its batched input claim. -/
def proveLayerFusedM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit) (writer : Writer) (w : SlicedWitness) (d : Nat) (claim : Claim)
    (products : RmfeProducts) : M (Layer × Claim × Writer) := do
  mark .product true
  let prod := product w d claim products
  let (s, next) := (writer.writeAll prod.message).sample
  let mut writer := next
  let value := evaluate prod.message s
  mark .product false
  mark .rmfe true
  let mu := instanceWeights s
  let kappa := sum mu
  mark .rmfe false
  mark .pack true
  mark .packMaps true
  let challenge := CompStark.Sumcheck.prepare s
  let maps := prepareWeightMaps claim.weights challenge
  mark .packMaps false
  mark .packTensor true
  let early := earlyValues w d claim maps products (binaryValues prod.packs claim.point challenge)
  mark .packTensor false

  let pack ← observedSharedRunM mark w d claim s early writer value
  writer := pack.writer
  let scale := pack.scale
  let point := pack.point
  let packMessages := pack.messages
  let table := pack.table
  mark .pack false
  mark .position true
  let mut t := Array.ofFn fun k : Fin 3 => Array.ofFn fun j : Fin 2048 =>
    if j.val < 1600 then table.get (shift j.val k.val) else lane 0
  let mut weights := claim.weights ++ Array.replicate 448 0
  let mut positionPoint := #[]
  let mut positionMessages := #[]
  for _ in [:11] do
    let message := (positionRound weights t kappa).map (scale*·)
    let (r, next) := (writer.writeAll message).sample
    writer := next
    positionMessages := positionMessages.push message
    positionPoint := positionPoint.push r
    if 1024 ≤ weights.size then
      let map := CompStark.Sumcheck.prepare r
      weights := foldArrayShared weights 1 map
      t := t.map fun a => foldArrayShared a 1 map
    else
      weights := fold weights 1 r
      t := t.map fun a => fold a 1 r
  let evaluations := t.map (·[0]!)
  let (beta, next) := (writer.writeAll evaluations).sample
  mark .position false
  mark .batch true
  let eq := eqTable positionPoint
  let beta2 := beta*beta
  let chi := Array.ofFn fun j : Fin 1600 =>
    eq[j.val]!+beta*eq[shift j.val 4]!+beta2*eq[shift j.val 3]!
  let nextClaim := Claim.mk
    (evaluations[0]!+beta*(evaluations[1]!+beta*evaluations[2]!)) mu point (transposeWeights chi)
  mark .batch false
  return (⟨prod.message, s, packMessages, point, positionMessages, positionPoint, evaluations, beta⟩, nextClaim, next)


attribute [local irreducible] product Writer.sample Writer.writeAll instanceWeights sum
  evaluate earlyValues binaryValues prepareWeightMaps packedTable eqTable earlyRound packRoundFromClaim
  packConstants foldPacked positionRound fold foldArrayShared transposeWeights

/-- Fused layers retain the exact complete protocol result and every observer effect. -/
theorem proveLayerFusedM_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (writer : Writer) (w : SlicedWitness) (d : Nat) (claim : Claim)
    (products : RmfeProducts) :
    proveLayerFusedM mark writer w d claim products = proveLayerM mark writer w d claim products := by
  simp only [proveLayerFusedM,proveLayerM]
  repeat' (apply bind_congr; intro _)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range']
  rw [observedSharedRunM_eq,observedCachedRunM_as_tuple,← observedPackForIn_eq]
  simp only [bind_map_left,PackTuple.toResult]
  rfl

/-- Honest two-segment GKR reduction of a fixed committed block and output claim. -/
def proveFusedM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit) (writer : Writer) (w : SlicedWitness) (committed : Array UInt64)
    (batchPoint output : Array W) : M Reduction := do
  mark .setup true
  let (segmentPoint, writer) := writer.sampleMany 1
  let segment := segmentPoint[0]!
  let (lanes, writer) := writer.sampleMany 5
  let laneEq := eqTable lanes
  let words := outputWords committed (2^w.nLog) batchPoint
  let wordWeights := Array.ofFn fun slot : Fin 64 =>
    if 25 ≤ slot.val && slot.val < 50 then (1+segment)*laneEq[slot.val-25]! else 0
  let middle := dot words wordWeights
  let writer := writer.write middle
  let mut claim := Claim.mk
    (middle+segment*dot (laneEq.extract 0 25) output)
    (eqTable (batchPoint.extract 0 4)) ((batchPoint.extract 4 batchPoint.size).push segment)
    (Array.ofFn fun j : Fin 1600 => WordExt3.mulScalar laneEq[j.val/64]! ⟨1 <<< (j.val%64).toUInt64⟩)
  let mut writer := writer
  let mut layers := #[]
  mark .setup false
  mark .rmfe true
  let products := prepareRmfeProducts
  mark .rmfe false
  for d in [:12] do
    let (layer, nextClaim, next) ← proveLayerFusedM mark writer w d claim products
    layers := layers.push layer
    claim := nextClaim
    writer := next
  mark .openings true
  let (openings, finalWriter) := proveOpenings writer committed (2^w.nLog) words wordWeights middle claim
  mark .openings false
  return ⟨batchPoint, segment, lanes, middle, layers, claim, openings, finalWriter⟩

/-- Pure production reduction, sharing its complete implementation with the phase observer. -/
def proveFused (writer : Writer) (w : SlicedWitness) (committed : Array UInt64)
    (batchPoint output : Array W) : Reduction :=
  Id.run (proveFusedM (fun _ _ => pure ()) writer w committed batchPoint output)

/-- Complete fused reductions preserve every layer, claim, opening and transcript effect. -/
theorem proveFusedM_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (writer : Writer) (w : SlicedWitness) (committed : Array UInt64)
    (batchPoint output : Array W) :
    proveFusedM mark writer w committed batchPoint output = proveM mark writer w committed batchPoint output := by
  simp only [proveFusedM,proveM,proveLayerFusedM_eq]

/-- Pure complete reduction uses the same certified fused layer driver as the phase observer. -/
@[csimp] theorem prove_code : @prove = @proveFused := by
  funext writer w committed batchPoint output
  exact congrArg Id.run (proveFusedM_eq (M := Id) (fun _ _ => pure ()) writer w committed batchPoint output).symm

end LeanVmSecurity.Prover.Keccak
