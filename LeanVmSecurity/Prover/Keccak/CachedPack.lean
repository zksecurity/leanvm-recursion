/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.FoldMessage
public import LeanVmSecurity.Prover.Keccak.LayerTrace

/-! Certified endpoint caches across fused Keccak pack restrictions. -/
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open BF64

/-- Reconstruct a cofactor from retained unscaled endpoints and the running claim. -/
def packRoundCached (table : PackedE) (weights constants eq : Array W)
    (endpoints : W × W) (entering scale value : W) : Array W :=
  if entering = lane 0 then (packRound table weights constants eq).map (scale*·)
  else
    let c0 := WordExt3.mul scale endpoints.1
    let c2 := WordExt3.mul scale endpoints.2
    let c1 := WordExt3.add (WordExt3.mul (WordExt3.add value c0) (WordExt3.invWord entering)) c2
    #[c0,c1,c2]

/-- A valid cache preserves the complete cofactor, including the zero entering-coordinate branch. -/
theorem packRoundCached_eq (table : PackedE) (weights constants eq : Array W)
    (endpoints : W × W) (entering scale value : W)
    (valid : endpoints = packEndpoints table weights constants eq) :
    packRoundCached table weights constants eq endpoints entering scale value =
      packRoundFromClaim table weights constants eq entering scale value := by
  rw [valid]
  rfl

/-- Endpoint cache for precisely the following indexed pack transition. -/
structure CachedPack (claim : Claim) (constants : Array W) (i : Nat) where
  /-- Entire protocol state retained at this boundary. -/
  state : PackResult
  /-- Unscaled endpoints prepared by the preceding restriction. -/
  endpoints : W × W
  /-- Both retained endpoints equal the complete specification sum. -/
  valid : endpoints = packEndpoints state.table claim.weights constants
    (eqTable (claim.point.extract (i+1) claim.point.size))

/-- Restrict a pack table and retain the following round's unscaled endpoints. -/
def cachedPackRestriction (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W)
    (table : PackedE) (i : Nat) (r : W) (point : Array W) : PackedE × (W × W) :=
  let constants := packConstants claim.weights (sum (instanceWeights s))
  let later := eqTable (claim.point.extract (i+2) claim.point.size)
  if i = 3 then
    let table := packedTable w d (instanceWeights s) point
    (table,packEndpoints table claim.weights constants later)
  else if 4 ≤ i then foldEndpoints table r claim.weights constants later
  else (table,packEndpoints table claim.weights constants later)

/-- The restriction cache equals the next boundary's complete endpoint specification. -/
theorem cachedPackRestriction_valid (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W)
    (table : PackedE) (i : Nat) (r : W) (point : Array W) :
    (cachedPackRestriction w d claim s table i r point).2 =
      packEndpoints (cachedPackRestriction w d claim s table i r point).1 claim.weights
        (packConstants claim.weights (sum (instanceWeights s)))
        (eqTable (claim.point.extract (i+1+1) claim.point.size)) := by
  dsimp only [cachedPackRestriction]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  split
  · rfl
  · split
    · rw [foldEndpoints_table,foldEndpoints_message]
    · rfl

/-- The restriction retains the entire scalar pack table at every indexed boundary. -/
theorem cachedPackRestriction_table (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W)
    (table : PackedE) (i : Nat) (r : W) (point : Array W) :
    (cachedPackRestriction w d claim s table i r point).1 =
      if i = 3 then packedTable w d (instanceWeights s) point
      else if 4 ≤ i then foldPacked table 1600 r else table := by
  dsimp only [cachedPackRestriction]
  split
  · rfl
  · split
    · exact foldEndpoints_table ..
    · rfl

/-- Select the early tensor or the retained late endpoint pair for an indexed pack transition. -/
def cachedPackCoefficients (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) : Array W :=
  let state := cached.state
  if i < 4 then (earlyRound early claim.point state.point).map (state.scale*·)
  else packRoundCached state.table claim.weights (packConstants claim.weights (sum (instanceWeights s)))
    (eqTable (claim.point.extract (i+1) claim.point.size)) cached.endpoints claim.point[i]! state.scale state.value

/-- Indexed coefficient selection preserves every coefficient of the native pack transition. -/
theorem cachedPackCoefficients_eq (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    cachedPackCoefficients claim s early i cached =
      if i < 4 then (earlyRound early claim.point cached.state.point).map (cached.state.scale*·)
      else packRoundFromClaim cached.state.table claim.weights (packConstants claim.weights (sum (instanceWeights s)))
        (eqTable (claim.point.extract (i+1) claim.point.size)) claim.point[i]! cached.state.scale cached.state.value := by
  dsimp only [cachedPackCoefficients]
  rw [packRoundCached_eq _ _ _ _ _ _ _ _ cached.valid]

/-- Restrict a pack table while immediately retaining the following endpoint sum. -/
def cachedPackStep (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) (i+1) :=
  let state := cached.state
  let coefficients := cachedPackCoefficients claim s early i cached
  let message := #[coefficients[1]!,coefficients[2]!]
  let (r,writer) := (state.writer.writeAll message).sample
  let point := state.point.push r
  let next := cachedPackRestriction w d claim s state.table i r point
  ⟨⟨next.1,state.scale*(1+claim.point[i]!+r),
    (1+claim.point[i]!+r)*(coefficients[0]!+r*(coefficients[1]!+r*coefficients[2]!)),
    point,state.messages.push message,writer⟩,next.2,cachedPackRestriction_valid ..⟩

/-- Cached pack transitions preserve the complete state and transcript. -/
theorem cachedPackStep_state (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    (cachedPackStep w d claim s early i cached).state = nativePackStep w d claim s early cached.state i := by
  dsimp only [cachedPackStep,nativePackStep]
  rw [cachedPackCoefficients_eq,cachedPackRestriction_table]

/-- Run an indexed suffix while retaining endpoints between consecutive restrictions. -/
def cachedPackLoop (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W) :
    (count i : Nat) → CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i → PackResult
  | 0,_,cached => cached.state
  | n+1,i,cached => cachedPackLoop w d claim s early n (i+1) (cachedPackStep w d claim s early i cached)

/-- Every fused suffix preserves the exact complete ordered transition sequence. -/
theorem cachedPackLoop_eq (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (count i : Nat) (cached : CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    cachedPackLoop w d claim s early count i cached =
      (List.range' i count).foldl (nativePackStep w d claim s early) cached.state := by
  induction count generalizing i with
  | zero => rfl
  | succ n ih => rw [cachedPackLoop,ih,List.range'_succ,List.foldl_cons,cachedPackStep_state]

/-- Complete pack reduction with one fused restriction and next-message pass per late round. -/
def cachedPackRun (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (writer : Writer) (value : W) : PackResult :=
  let state : PackResult := ⟨PackedE.zeros 0,lane 1,value,#[],#[],writer⟩
  cachedPackLoop w d claim s early claim.point.size 0
    ⟨state,packEndpoints state.table claim.weights (packConstants claim.weights (sum (instanceWeights s)))
      (eqTable (claim.point.extract 1 claim.point.size)),rfl⟩

/-- Fused complete pack reduction preserves every protocol and buffer field. -/
theorem cachedPackRun_eq (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (writer : Writer) (value : W) :
    cachedPackRun w d claim s early writer value = nativePackRun w d claim s early writer value := by
  unfold cachedPackRun
  rw [cachedPackLoop_eq,← List.range_eq_range']
  rfl

end LeanVmSecurity.Prover.Keccak
