/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.NativePacked8

/-! Native pack and position sumchecks over retained word-backed Keccak state. -/
set_option maxRecDepth 32768
set_option compiler.maxRecInline 0
@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open LeanVmSecurity.Keccak BF64
open scoped BigOperators

/-- Quadratic cofactor of the pack summand, summed over the remaining rows. -/
def packRound (table : PackedE) (weights constants eq : Array W) : Array W := Id.run do
  let mut h0 := lane 0
  let mut h1 := lane 0
  let mut h2 := lane 0
  for row in [:table.size/3200] do
    let cs := packRow table weights constants row 0 0 0 0 0 0 0 0 0 0
    h0 := WordExt3.add h0 (WordExt3.mul eq[row]! cs.zero)
    h1 := WordExt3.add h1 (WordExt3.mul eq[row]! cs.linear)
    h2 := WordExt3.add h2 (WordExt3.mul eq[row]! cs.infinity)
  return #[h0,h1,h2]

/-- Sum only the constant and leading pack coefficients over the equality suffix. -/
def packEndpoints (table : PackedE) (weights constants eq : Array W) : W × W := Id.run do
  let mut zero := lane 0
  let mut infinity := lane 0
  for hr : row in [:table.size/3200] do
    have bound : 3200*row+3200 ≤ table.size := by
      have hr : row < table.size/3200 := hr.upper
      have := Nat.div_mul_le_self table.size 3200
      omega
    let cs := packRowEndpointsNative table weights constants row bound 0 0 0 0 0 0 0
    zero := WordExt3.add zero (WordExt3.mul eq[row]! cs.1)
    infinity := WordExt3.add infinity (WordExt3.mul eq[row]! cs.2)
  return (zero,infinity)

/-- Recover the scaled linear coefficient from the running equality-weighted claim. -/
def packRoundFromClaim (table : PackedE) (weights constants eq : Array W)
    (entering scale value : W) : Array W :=
  if entering = lane 0 then (packRound table weights constants eq).map (scale*·)
  else
    let (zero,infinity) := packEndpoints table weights constants eq
    let c0 := WordExt3.mul scale zero
    let c2 := WordExt3.mul scale infinity
    let c1 := WordExt3.add (WordExt3.mul (WordExt3.add value c0) (WordExt3.invWord entering)) c2
    #[c0,c1,c2]

/-- The transmitted position coefficient indices, in wire order. -/
def positionCoefficient : Fin 3 → Fin 4 := ![0,2,3]

/-- Transmitted position coefficients with unboxed accumulation and no omitted linear term. -/
def positionRows (weights : Array W) (t : Array (Array W)) (kappa : W) (row : Nat)
    (z0 z1 z2 q0 q1 q2 c0 c1 c2 : UInt64) : Array W :=
  if _h : row < weights.size/2 then
    let offset := 2*row
    let w := weights[offset]!
    let dw := WordExt3.add w weights[offset+1]!
    let a := (t[0]!)[offset]!
    let da := WordExt3.add a (t[0]!)[offset+1]!
    let b := (t[1]!)[offset]!
    let db := WordExt3.add b (t[1]!)[offset+1]!
    let c := (t[2]!)[offset]!
    let dc := WordExt3.add c (t[2]!)[offset+1]!
    let h0 := WordExt3.add (WordExt3.mul kappa a) (WordExt3.mul (WordExt3.add kappa b) c)
    let h1 := WordExt3.add (WordExt3.add (WordExt3.mul kappa da)
      (WordExt3.mul (WordExt3.add kappa b) dc)) (WordExt3.mul db c)
    let h2 := WordExt3.mul db dc
    let p0 := WordExt3.mul w h0
    let p2 := WordExt3.add (WordExt3.mul w h2) (WordExt3.mul dw h1)
    let p3 := WordExt3.mul dw h2
    positionRows weights t kappa (row+1)
      (z0 ^^^ p0.c0.val) (z1 ^^^ p0.c1.val) (z2 ^^^ p0.c2.val)
      (q0 ^^^ p2.c0.val) (q1 ^^^ p2.c1.val) (q2 ^^^ p2.c2.val)
      (c0 ^^^ p3.c0.val) (c1 ^^^ p3.c1.val) (c2 ^^^ p3.c2.val)
  else #[⟨⟨z0⟩,⟨z1⟩,⟨z2⟩⟩,⟨⟨q0⟩,⟨q1⟩,⟨q2⟩⟩,⟨⟨c0⟩,⟨c1⟩,⟨c2⟩⟩]
termination_by weights.size/2-row

/-- Position cubic's transmitted coefficients, with zero padding through eleven variables. -/
def positionRound (weights : Array W) (t : Array (Array W)) (kappa : W) : Array W :=
  positionRows weights t kappa 0 0 0 0 0 0 0 0 0 0

/-- Accumulate a prefix of position weights into its 320 theta columns. -/
def transposeColumnLoop (g : Array W) (n : Nat) : Array W := Id.run do
  let mut columns := Array.replicate 320 (0 : W)
  for j in [:n] do
    let c := 64*(j/64%5)+j%64
    columns := columns.set! c (columns[c]!+g[j]!)
  return columns

/-- Sparse transpose of theta, rho and pi on position weights. -/
def transposeWeights (weights : Array W) : Array W :=
  let g := Array.ofFn fun i : Fin 1600 =>
    let l := i.val/64
    let x := l%5
    let y := l/5
    let pi := y+5*((2*x+3*y)%5)
    weights[64*pi+(i.val%64+rotations[l]!)%64]!
  let columns := transposeColumnLoop g 1600
  Array.ofFn fun i : Fin 1600 =>
    let x := i.val/64%5
    let z := i.val%64
    g[i.val]!+columns[64*((x+1)%5)+z]!+columns[64*((x+4)%5)+(z+1)%64]!

/-- Retained authored data for one layer. -/
structure Layer where
  /-- Product polynomial, then its challenge. -/
  product : Array W
  /-- Evaluation challenge. -/
  s : W
  /-- Transmitted pack tails, two scalars per round. -/
  packMessages : Array (Array W)
  /-- Pack and segment challenges. -/
  packPoint : Array W
  /-- Transmitted position messages, three scalars per round. -/
  positionMessages : Array (Array W)
  /-- Eleven position challenges. -/
  positionPoint : Array W
  /-- Three shifted evaluations. -/
  evaluations : Array W
  /-- Batching challenge. -/
  beta : W

/-- Counter boundaries around complete production phases. -/
inductive Phase where
  | total | setup | rmfe | product | pack | position | batch | openings
  | packMaps | packTensor | packCoefficients | packFolds
  deriving BEq, Repr

/-- Stable labels used by the phase benchmark. -/
def Phase.label : Phase → String
  | .total => "total" | .setup => "setup" | .rmfe => "rmfe" | .product => "product"
  | .pack => "pack" | .position => "position" | .batch => "batch" | .openings => "openings"
  | .packMaps => "pack-maps" | .packTensor => "pack-tensor"
  | .packCoefficients => "pack-coefficients" | .packFolds => "pack-folds"

/-- Prove one backwards layer and return its batched input claim. -/
def proveLayerM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit) (writer : Writer) (w : SlicedWitness) (d : Nat) (claim : Claim)
    (products : RmfeProducts) : M (Layer × Claim × Writer) := do
  mark .product true
  let prod := product w d claim products
  let (s, next) := (writer.writeAll prod.message).sample
  let mut writer := next
  let mut value := evaluate prod.message s
  mark .product false
  mark .rmfe true
  let mu := instanceWeights s
  let kappa := sum mu
  let mut table := PackedE.zeros 0
  mark .rmfe false
  mark .pack true
  let constants := packConstants claim.weights kappa
  mark .packMaps true
  let challenge := CompStark.Sumcheck.prepare s
  let maps := prepareWeightMaps claim.weights challenge
  mark .packMaps false
  mark .packTensor true
  let early := earlyValues w d claim maps products (binaryValues prod.packs claim.point challenge)
  mark .packTensor false

  let mut scale := lane 1
  let mut point := #[]
  let mut packMessages := #[]
  for i in [:claim.point.size] do
    let later := eqTable (claim.point.extract (i+1) claim.point.size)
    mark .packCoefficients true
    let coeffs := if i < 4 then (earlyRound early claim.point point).map (scale*·)
      else packRoundFromClaim table claim.weights constants later claim.point[i]! scale value
    mark .packCoefficients false
    let message := #[coeffs[1]!, coeffs[2]!]
    let (r, next) := (writer.writeAll message).sample
    writer := next
    packMessages := packMessages.push message
    value := (1+claim.point[i]!+r)*(coeffs[0]!+r*(coeffs[1]!+r*coeffs[2]!))
    scale := scale*(1+claim.point[i]!+r)
    point := point.push r
    if i = 3 then
      mark .pack false
      mark .rmfe true
      table := packedTable w d mu point
      mark .rmfe false
      mark .pack true
    else if 4 ≤ i then
      mark .packFolds true
      table := foldPacked table 1600 r
      mark .packFolds false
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

/-- Retained factors, messages and running claim after a quadratic sumcheck. -/
structure QuadraticResult where
  /-- First factor at the terminal point. -/
  a : Array W
  /-- Second factor at the terminal point. -/
  b : Array W
  /-- Bound coordinates. -/
  point : Array W
  /-- Transmitted constant and quadratic coefficients. -/
  messages : Array (Array W)
  /-- Final reconstructed running claim. -/
  value : W
  /-- Transcript state after the final challenge. -/
  writer : Writer

/-- A quadratic sumcheck over paired rows of dot-product factors. -/
def proveQuadratics (writer : Writer) (a b : Array W) (width : Nat) (scale value : W)
    (rounds : Nat) : QuadraticResult := Id.run do
  let mut a := a
  let mut b := b
  let mut value := value
  let mut writer := writer
  let mut point := #[]
  let mut messages := #[]
  for _ in [:rounds] do
    let mut zero : W := 0
    let mut infinity : W := 0
    for i in [:a.size/(2*width)] do
      for j in [:width] do
        let offset := 2*i*width+j
        zero := zero+a[offset]!*b[offset]!
        infinity := infinity+(a[offset]!+a[offset+width]!)*(b[offset]!+b[offset+width]!)
    zero := scale*zero
    infinity := scale*infinity
    let (r, next) := (writer.writeAll #[zero, infinity]).sample
    writer := next
    messages := messages.push #[zero, infinity]
    point := point.push r
    value := zero+r*(value+infinity+r*infinity)
    if 1024 ≤ a.size/(2*width)*width then
      let map := CompStark.Sumcheck.prepare r
      a := foldArrayShared a width map
      b := foldArrayShared b width map
    else
      a := fold a width r
      b := fold b width r
  return ⟨a, b, point, messages, value, writer⟩

/-- All terminal opening data, including the claims consumed by the PCS. -/
structure Openings where
  /-- Six compressed word-opening messages. -/
  outputMessages : Array (Array W)
  /-- Six word slot coordinates. -/
  outputPoint : Array W
  /-- Terminal word evaluation. -/
  outputValue : W
  /-- Ten compressed bit-opening messages. -/
  inputMessages : Array (Array W)
  /-- Four low coordinates, then six slot coordinates. -/
  inputPoint : Array W
  /-- All 64 terminal bit-slice evaluations. -/
  slices : Array W

/-- Fold all committed words at the external instance point, retaining spare slots. -/
def outputWords (committed : Array UInt64) (n : Nat) (point : Array W) : Array W :=
  let eq := eqTable point
  Array.ofFn fun slot : Fin (committed.size/n) => Id.run do
    let mut a : W := 0
    for b in [:n] do a := a+WordExt3.mulScalar eq[b]! ⟨committed[slot.val*n+b]!⟩
    return a

/-- Exact slot-and-slice weights on the fifty committed segment-input lanes. -/
def inputWeights (claim : Claim) : Array W :=
  Array.ofFn fun i : Fin 4096 =>
    let slot := i.val/64
    if slot < 50 then
      (if slot < 25 then 1+claim.point.back! else claim.point.back!) * claim.weights[64*(slot%25)+i.val%64]!
    else 0

/-- Transpose an eight-by-eight Boolean matrix packed in one word. -/
@[inline] def transposeByte (x : UInt64) : UInt64 :=
  let t := (x ^^^ (x >>> 7)) &&& 0x00AA00AA00AA00AA
  let x := x ^^^ t ^^^ (t <<< 7)
  let t := (x ^^^ (x >>> 14)) &&& 0x0000CCCC0000CCCC
  let x := x ^^^ t ^^^ (t <<< 14)
  let t := (x ^^^ (x >>> 28)) &&& 0x00000000F0F0F0F0
  x ^^^ t ^^^ (t <<< 28)

/-- Gather eight lane bytes before transposing their simultaneous bit columns. -/
@[inline] def bitColumns (a b c d e f g h shift : UInt64) : UInt64 :=
  transposeByte (((a >>> shift) &&& (255 : UInt64)) ||| (((b >>> shift) &&& (255 : UInt64)) <<< 8) |||
    (((c >>> shift) &&& (255 : UInt64)) <<< 16) ||| (((d >>> shift) &&& (255 : UInt64)) <<< 24) |||
    (((e >>> shift) &&& (255 : UInt64)) <<< 32) ||| (((f >>> shift) &&& (255 : UInt64)) <<< 40) |||
    (((g >>> shift) &&& (255 : UInt64)) <<< 48) ||| (((h >>> shift) &&& (255 : UInt64)) <<< 56))

/-- Fold committed bits by byte selection maps, retaining sixteen separate instance coordinates. -/
def inputBits (committed : Array UInt64) (n : Nat) (point : Array W) : Array W := Id.run do
  let eq := eqTable point
  let maps := Array.ofFn fun group : Fin (n/128) =>
    subsets (eq.extract (8*group.val) (8*group.val+8))
  let mut out := PackedE.zeros 65536
  for slot in [:64] do
    for i in [:16] do
      let offset := (i+16*slot)*64
      for group in [:n/128] do
        let offsetWord := slot*n+128*group+i
        let a := committed[offsetWord]!
        let b := committed[offsetWord+16]!
        let c := committed[offsetWord+32]!
        let d := committed[offsetWord+48]!
        let e := committed[offsetWord+64]!
        let f := committed[offsetWord+80]!
        let g := committed[offsetWord+96]!
        let h := committed[offsetWord+112]!
        let map := maps[group]!
        for byte in [:8] do
          let columns := bitColumns a b c d e f g h (8*byte).toUInt64
          for bit in [:8] do
            let j := offset+8*byte+bit
            let value := map[((columns >>> (8*bit).toUInt64) &&& 255).toNat]!
            out := out.set j (WordExt3.add (out.get j) value)
  return out.toArray

/-- Reduce the final layer and middle-state claims to the complete commitment openings. -/
def proveOpenings (writer : Writer) (committed : Array UInt64) (n : Nat)
    (words wordWeights : Array W) (middle : W) (claim : Claim) : Openings × Writer := Id.run do
  let word := proveQuadratics writer words wordWeights 1 1 middle 6
  let writer := word.writer.write word.a[0]!
  let weights := inputWeights claim
  let folded := inputBits committed n (claim.point.extract 0 (claim.point.size-1))
  let perInstance := Array.ofFn fun i : Fin 16 => Id.run do
    let mut a : W := 0
    for slot in [:64] do
      for z in [:64] do a := a+folded[(i.val+16*slot)*64+z]!*weights[slot*64+z]!
    return a
  let low := proveQuadratics writer perInstance claim.mu 1 1 claim.value 4
  let eq := eqTable low.point
  let atInstance := Array.ofFn fun offset : Fin 4096 => Id.run do
    let slot := offset.val/64
    let z := offset.val%64
    let mut a : W := 0
    for i in [:16] do a := a+eq[i]!*folded[(i+16*slot)*64+z]!
    return a
  let slot := proveQuadratics low.writer atInstance weights 64 low.b[0]! low.value 6
  return (⟨word.messages, word.point, word.a[0]!, low.messages++slot.messages, low.point++slot.point, slot.a⟩,
    slot.writer.writeAll slot.a)

/-- Full reduction result, retaining the witness, authored messages and final claim. -/
structure Reduction where
  /-- Initial instance point, supplied by the enclosing protocol. -/
  batchPoint : Array W
  /-- Segment and lane batching coordinates. -/
  segment : W
  /-- Five lane coordinates. -/
  lanes : Array W
  /-- Weighted middle-state claim transmitted before the layers. -/
  middle : W
  /-- Twelve layer transcripts. -/
  layers : Array Layer
  /-- Input claim after all twelve layers. -/
  finalClaim : Claim
  /-- Terminal commitment reductions. -/
  openings : Openings
  /-- Final transport and challenge trace. -/
  writer : Writer

/-- Honest two-segment GKR reduction of a fixed committed block and output claim. -/
def proveM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit) (writer : Writer) (w : SlicedWitness) (committed : Array UInt64)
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
    let (layer, nextClaim, next) ← proveLayerM mark writer w d claim products
    layers := layers.push layer
    claim := nextClaim
    writer := next
  mark .openings true
  let (openings, finalWriter) := proveOpenings writer committed (2^w.nLog) words wordWeights middle claim
  mark .openings false
  return ⟨batchPoint, segment, lanes, middle, layers, claim, openings, finalWriter⟩

/-- Pure production reduction, sharing its complete implementation with the phase observer. -/
def prove (writer : Writer) (w : SlicedWitness) (committed : Array UInt64)
    (batchPoint output : Array W) : Reduction :=
  Id.run (proveM (fun _ _ => pure ()) writer w committed batchPoint output)

end LeanVmSecurity.Prover.Keccak
