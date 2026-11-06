/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision
9d8bce818aa7c7e18e67026e522a9b1539d0a57d, crates/keccak_gkr/src/{witness,prover,open,protocol}.rs.
-/
module

public import LeanVmSecurity.Prover.Keccak.Kernels
public import CompStark.Keccak.Duplex
public import LeanVmSecurity.Field.Basic

/-! Word-backed two-segment Keccak GKR messages and retained opening claims. -/

set_option maxRecDepth 32768
set_option compiler.maxRecInline 0

@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open LeanVmSecurity.Keccak BF64

/-- The proven three-word extension-field carrier. -/
abbrev W := WordExt3

/-- Embed a polynomial-basis lane as the constant extension coefficient. -/
@[inline] def lane (w : UInt64) : W := ⟨⟨w⟩, ⟨0⟩, ⟨0⟩⟩

/-- Row shift with little-endian slices and `x+5*y` lanes. -/
@[inline] def shift (j k : Nat) : Nat :=
  64 * ((j / 64 % 5 + k) % 5 + 5 * (j / 64 / 5)) + j % 64

/-- All Boolean equality weights, in little-endian variable order. -/
def eqTable (point : Array W) : Array W := Id.run do
  let mut out := #[1]
  for r in point do
    let lo := out.map fun a => a * (1+r)
    let hi := out.map fun a => a * r
    out := lo ++ hi
  return out

/-- Horner evaluation, constant coefficient first. -/
def evaluate (coeffs : Array W) (r : W) : W :=
  coeffs.foldr (fun c acc => c+r*acc) 0

/-- Dot product of equally shaped field vectors. -/
def dot (a b : Array W) : W := Id.run do
  let mut out : W := 0
  for i in [:a.size] do out := out+a[i]!*b[i]!
  return out

/-- Sum of a field buffer. -/
def sum (a : Array W) : W := a.foldl (·+·) 0

/-- Subset sums of sixteen entries, indexed by a packed Boolean assignment. -/
def subsets (values : Array W) : Array W := Id.run do
  let mut out := #[0]
  for value in values do
    out := out ++ out.map (·+value)
  return out

/-- Binary RMFE lookup table, through the certified embedding columns. -/
def embeddings : Array UInt64 := Id.run do
  let mut out : Array UInt64 := #[0]
  for i in List.finRange 16 do
    let column := (Embedding.embeddingWords i).toUInt64
    out := out ++ out.map (· ^^^ column)
  return out

/-- Carry-less multiplication of two degree-offset-most-23 binary polynomials. -/
def binaryProduct (a b : UInt64) : UInt64 := Id.run do
  let mut out : UInt64 := 0
  for i in [:24] do
    if b &&& (1 <<< i.toUInt64) != 0 then out := out ^^^ (a <<< i.toUInt64)
  return out

/-- Evaluate every RMFE unit column at the layer challenge. -/
def instanceWeights (s : W) : Array W := Array.ofFn (mu s)

/-- A sliced round occupies one word per position and group of 64 instances. -/
structure SlicedWitness where
  /-- Logarithmic number of padded permutations, at least nine. -/
  nLog : Nat
  /-- Input bits followed by each round's pre-chi bits. -/
  layers : Array (Array UInt64)
  /-- Final output lanes, in slot-major order. -/
  outputs : Array UInt64

/-- Materialized lane rotations share the protocol's finite lookup table. -/
def rotations : Array Nat := Array.ofFn Gkr.rho

/-- Materialized public round constants, in zero-indexed round order. -/
def constants : Array UInt64 := Array.ofFn fun r : Fin 24 => (Gkr.roundConstants r).toUInt64

/-- Theta, rho and pi on 64 simultaneous states per word. -/
def linearSlices (state : Array UInt64) (groups : Nat) : Array UInt64 :=
  let columns := Array.ofFn fun i : Fin (320*groups) =>
    let c := i.val/groups
    let g := i.val%groups
    state[c*groups+g]! ^^^ state[(c+320)*groups+g]! ^^^
      state[(c+640)*groups+g]! ^^^ state[(c+960)*groups+g]! ^^^ state[(c+1280)*groups+g]!
  Array.ofFn fun i : Fin (1600*groups) =>
    let j := i.val/groups
    let g := i.val%groups
    let l := (Gkr.inversePi (j/64)).val
    let z := (j%64+64-rotations[l]!)%64
    state[(64*l+z)*groups+g]! ^^^
      columns[(64*((l%5+4)%5)+z)*groups+g]! ^^^
      columns[(64*((l%5+1)%5)+(z+63)%64)*groups+g]!

/-- Chi and the numbered iota constant on a sliced state. -/
def chiSlices (state : Array UInt64) (groups round : Nat) : Array UInt64 :=
  Array.ofFn fun i : Fin (1600*groups) =>
    let j := i.val/groups
    let g := i.val%groups
    let a := state[i.val]! ^^^
      (~~~state[shift j 1*groups+g]! &&& state[shift j 2*groups+g]!)
    if j < 64 && (constants[round%24]!.toNat).testBit j then ~~~a else a

/-- Slice the input lanes, run all 24 rounds, and retain each pre-chi state. -/
def buildWitness (nLog : Nat) (committed : Array UInt64) : SlicedWitness := Id.run do
  let n := 2^nLog
  let groups := n/64
  let mut state := Array.replicate (1600*groups) (0 : UInt64)
  for l in [:25] do
    for z in [:64] do
      for g in [:groups] do
        let mut word : UInt64 := 0
        for b in [:64] do
          word := word ||| (((committed[l*n+64*g+b]! >>> z.toUInt64) &&& 1) <<< b.toUInt64)
        state := state.set! ((64*l+z)*groups+g) word
  let mut layers := #[state]
  for r in [:24] do
    let preChi := linearSlices state groups
    layers := layers.push preChi
    state := chiSlices preChi groups r
  let outputs := Array.ofFn fun i : Fin (25*n) => Id.run do
    let l := i.val/n
    let b := i.val%n
    let mut word : UInt64 := 0
    for z in [:64] do
      word := word ||| (((state[(64*l+z)*groups+b/64]! >>> (b%64).toUInt64) &&& 1) <<< z.toUInt64)
    return word
  return ⟨nLog, layers, outputs⟩

/-- One sixteen-instance assignment from a sliced pre-chi state. -/
@[inline] def packBits (w : SlicedWitness) (d row j : Nat) : Nat :=
  let packs := 2^(w.nLog-4)
  let b := row%packs
  let m := row/packs
  let state := w.layers[12*(m+1)-d]!
  ((state[j*(2^w.nLog/64)+b/4]! >>> (16*(b%4)).toUInt64) &&& 65535).toNat

/-- Mutable transcript transport, retaining every challenge for conformance checks. -/
structure Writer where
  /-- Pending scalar framing and carried Keccak capacity. -/
  state : CompStark.Keccak.Duplex.State ⟨16, by decide, by decide⟩ Unit
  /-- Sent scalars, excluding challenges and reconstructed coefficients. -/
  stream : Array W := #[]
  /-- Challenges in squeeze order. -/
  challenges : Array W := #[]

/-- Seed with the two fixed statement digests, without absorbing derived lane claims. -/
def Writer.seed (iv input : Array UInt64) : Writer := Id.run do
  let s := CompStark.Keccak.f1600 (Array.ofFn fun i : Fin 25 =>
    if i.val < 4 then iv[i.val]! else if i.val < 8 then input[i.val-4]! else 0)
  let cleared := s.mapIdx fun i a => if i < 16 then 0 else a
  return ⟨⟨cleared, by simp only [cleared, Array.size_mapIdx, s, CompStark.Keccak.Duplex.fast_width],
    0, by decide, ()⟩, #[], #[]⟩

/-- Transmit and bind one scalar with domain tag one. -/
def Writer.write (writer : Writer) (a : W) : Writer :=
  let lanes := #[a.c0.val, a.c1.val, a.c2.val, 1]
  { writer with
    state := CompStark.Keccak.Duplex.absorb _ (fun _ _ _ => ()) writer.state lanes
    stream := writer.stream.push a }

/-- Transmit a buffer in scalar order. -/
def Writer.writeAll (writer : Writer) (a : Array W) : Writer := a.foldl Writer.write writer

/-- Each sample permutes independently and returns its first three output lanes. -/
def Writer.sample (writer : Writer) : W × Writer :=
  let (out, state) := CompStark.Keccak.Duplex.sample _ (fun _ _ _ => ()) writer.state 3 (by decide)
  let a : W := ⟨⟨out[0]!⟩, ⟨out[1]!⟩, ⟨out[2]!⟩⟩
  (a, {writer with state := state, challenges := writer.challenges.push a})

/-- Draw separate permutations for a vector of field challenges. -/
def Writer.sampleMany (writer : Writer) (n : Nat) : Array W × Writer := Id.run do
  let mut writer := writer
  let mut out := #[]
  for _ in [:n] do
    let (r, next) := writer.sample
    writer := next
    out := out.push r
  return (out, writer)

/-- Numeric form of the protocol's running weighted claim. -/
structure Claim where
  /-- Claimed field value. -/
  value : W
  /-- Sixteen instance weights. -/
  mu : Array W
  /-- Pack coordinates followed by segment coordinate. -/
  point : Array W
  /-- The 1600 position weights. -/
  weights : Array W

/-- The 47 product coefficients before the fresh product-evaluation challenge. -/
def product (w : SlicedWitness) (d : Nat) (claim : Claim) (embed : Array UInt64) : Array W := Id.run do
  let rows := 2^(w.nLog-3)
  let eq := eqTable claim.point
  let ones := embed[65535]!
  let mut result := Array.replicate 47 (0 : W)
  for row in [:rows] do
    let mut coeffs := Array.replicate 47 (0 : W)
    for j in [:1600] do
      let a := embed[packBits w d row j]!
      let b := embed[packBits w d row (shift j 1)]!
      let c := embed[packBits w d row (shift j 2)]!
      let p := binaryProduct ones a ^^^ binaryProduct (ones ^^^ b) c
      for k in [:47] do
        if p &&& (1 <<< k.toUInt64) != 0 then
          coeffs := coeffs.set! k (coeffs[k]!+claim.weights[j]!)
    for k in [:47] do result := result.set! k (result[k]!+eq[row]!*coeffs[k]!)
  return result

/-- Evaluate all packed linear states at the product challenge. -/
def packedTable (w : SlicedWitness) (d : Nat) (mu : Array W) : Array W :=
  let lut := subsets mu
  Array.ofFn fun i : Fin (2^(w.nLog-3)*1600) => lut[packBits w d (i.val/1600) (i.val%1600)]!

/-- Quadratic cofactor of the pack summand, summed over the remaining rows. -/
def packRound (table : Array W) (weights eq : Array W) (kappa : W) : Array W := Id.run do
  let mut coeffs := Array.replicate 3 (0 : W)
  for row in [:table.size/3200] do
    let mut h := Array.replicate 3 (0 : W)
    for j in [:1600] do
      let a := table[3200*row+j]!
      let da := a+table[3200*row+1600+j]!
      let b := table[3200*row+shift j 1]!
      let db := b+table[3200*row+1600+shift j 1]!
      let c := table[3200*row+shift j 2]!
      let dc := c+table[3200*row+1600+shift j 2]!
      h := h.set! 0 (h[0]!+weights[j]!*(kappa*a+(kappa+b)*c))
      h := h.set! 1 (h[1]!+weights[j]!*(kappa*da+(kappa+b)*dc+db*c))
      h := h.set! 2 (h[2]!+weights[j]!*db*dc)
    for k in [:3] do coeffs := coeffs.set! k (coeffs[k]!+eq[row]!*h[k]!)
  return coeffs

/-- Position cubic, with zero padding through the full eleven-dimensional cube. -/
def positionRound (weights : Array W) (t : Array (Array W)) (kappa : W) : Array W := Id.run do
  let mut h := Array.replicate 4 (0 : W)
  for row in [:weights.size/2] do
    let offset := 2*row
    let w := weights[offset]!
    let dw := w+weights[offset+1]!
    let a := (t[0]!)[offset]!
    let da := a+(t[0]!)[offset+1]!
    let b := (t[1]!)[offset]!
    let db := b+(t[1]!)[offset+1]!
    let c := (t[2]!)[offset]!
    let dc := c+(t[2]!)[offset+1]!
    let cs := cubic w dw a da b db c dc kappa
    for k in List.finRange 4 do h := h.set! k.val (h[k.val]!+cs k)
  return h

/-- Sparse transpose of theta, rho and pi on position weights. -/
def transposeWeights (weights : Array W) : Array W := Id.run do
  let g := Array.ofFn fun i : Fin 1600 =>
    let l := i.val/64
    let x := l%5
    let y := l/5
    let pi := y+5*((2*x+3*y)%5)
    weights[64*pi+(i.val%64+rotations[l]!)%64]!
  let mut columns := Array.replicate 320 (0 : W)
  for j in [:1600] do
    let c := 64*(j/64%5)+j%64
    columns := columns.set! c (columns[c]!+g[j]!)
  return Array.ofFn fun i : Fin 1600 =>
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
  deriving BEq, Repr

/-- Stable labels used by the phase benchmark. -/
def Phase.label : Phase → String
  | .total => "total" | .setup => "setup" | .rmfe => "rmfe" | .product => "product"
  | .pack => "pack" | .position => "position" | .batch => "batch" | .openings => "openings"

/-- Prove one backwards layer and return its batched input claim. -/
def proveLayerM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit) (writer : Writer) (w : SlicedWitness) (d : Nat) (claim : Claim)
    (embed : Array UInt64) : M (Layer × Claim × Writer) := do
  mark .product true
  let prod := product w d claim embed
  let (s, next) := (writer.writeAll prod).sample
  let mut writer := next
  mark .product false
  mark .rmfe true
  let mu := instanceWeights s
  let kappa := sum mu
  let mut table := packedTable w d mu
  mark .rmfe false
  mark .pack true
  let mut scale : W := 1
  let mut point := #[]
  let mut packMessages := #[]
  for i in [:claim.point.size] do
    let later := eqTable (claim.point.extract (i+1) claim.point.size)
    let coeffs := (packRound table claim.weights later kappa).map (scale*·)
    let message := #[coeffs[1]!, coeffs[2]!]
    let (r, next) := (writer.writeAll message).sample
    writer := next
    packMessages := packMessages.push message
    scale := scale*(1+claim.point[i]!+r)
    point := point.push r
    table := fold table 1600 r
  mark .pack false
  mark .position true
  let mut t := Array.ofFn fun k : Fin 3 => Array.ofFn fun j : Fin 2048 =>
    if j.val < 1600 then table[shift j.val k.val]! else 0
  let mut weights := claim.weights ++ Array.replicate 448 0
  let mut positionPoint := #[]
  let mut positionMessages := #[]
  for _ in [:11] do
    let cs := (positionRound weights t kappa).map (scale*·)
    let message := #[cs[0]!, cs[2]!, cs[3]!]
    let (r, next) := (writer.writeAll message).sample
    writer := next
    positionMessages := positionMessages.push message
    positionPoint := positionPoint.push r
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
  return (⟨prod, s, packMessages, point, positionMessages, positionPoint, evaluations, beta⟩, nextClaim, next)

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

/-- Fold the committed bits over packs, retaining the sixteen instances separately. -/
def inputBits (committed : Array UInt64) (n : Nat) (point : Array W) : Array W :=
  let eq := eqTable point
  Array.ofFn fun offset : Fin 65536 => Id.run do
    let z := offset.val%64
    let i := offset.val/64%16
    let slot := offset.val/1024
    let mut a : W := 0
    for b in [:n/16] do
      if committed[slot*n+16*b+i]! &&& (1 <<< z.toUInt64) != 0 then a := a+eq[b]!
    return a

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
  let embed := embeddings
  mark .rmfe false
  for d in [:12] do
    let (layer, nextClaim, next) ← proveLayerM mark writer w d claim embed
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
