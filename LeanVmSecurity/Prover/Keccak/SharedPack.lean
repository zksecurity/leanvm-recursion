/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.SharedRows
public import LeanVmSecurity.Prover.Keccak.ObservedPack

/-! Compact retained-row pack driver with complete state and observer refinement. -/
@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
namespace LeanVmSecurity.Prover.Keccak
open BF64
/-- Compact row buffers and the exact protocol fields at an indexed pack boundary. -/
structure SharedPack (claim : Claim) (constants : Array W) (i : Nat) where
  /-- Shared physical retained rows. -/
  rows : Array PackedE
  /-- Sampled equality-factor product. -/
  scale : W
  /-- Current sumcheck claim. -/
  value : W
  /-- Sampled low-first coordinates. -/
  point : Array W
  /-- Complete transmitted messages. -/
  messages : Array (Array W)
  /-- Transcript duplex state. -/
  writer : Writer
  /-- Exact selected and leading coefficients. -/
  endpoints : W × W
  /-- Endpoint agreement with the complete logical buffer. -/
  valid : endpoints = packEndpoints (expandRows rows) claim.weights constants
    (eqTable (claim.point.extract (i+1) claim.point.size))
/-- The complete specification state represented by the compact physical buffers. -/
def SharedPack.state {claim : Claim} {constants : Array W} {i : Nat}
    (cached : SharedPack claim constants i) : PackResult :=
  ⟨expandRows cached.rows,cached.scale,cached.value,cached.point,cached.messages,cached.writer⟩
/-- Select the complete cofactor without expanding compact rows on the nonzero entering branch. -/
def sharedPackCoefficients (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : SharedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) : Array W :=
  if i < 4 then (earlyRound early claim.point cached.point).map (cached.scale*·)
  else if claim.point[i]! = lane 0 then
    (packRound (expandRows cached.rows) claim.weights (packConstants claim.weights (sum (instanceWeights s)))
      (eqTable (claim.point.extract (i+1) claim.point.size))).map (cached.scale*·)
  else
    let c0 := WordExt3.mul cached.scale cached.endpoints.1
    let c2 := WordExt3.mul cached.scale cached.endpoints.2
    let c1 := WordExt3.add (WordExt3.mul (WordExt3.add cached.value c0) (WordExt3.invWord claim.point[i]!)) c2
    #[c0,c1,c2]
/-- Compact coefficient selection retains every native coefficient, including a zero entering coordinate. -/
theorem sharedPackCoefficients_eq (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : SharedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    sharedPackCoefficients claim s early i cached =
      if i < 4 then (earlyRound early claim.point cached.state.point).map (cached.state.scale*·)
      else packRoundFromClaim cached.state.table claim.weights (packConstants claim.weights (sum (instanceWeights s)))
        (eqTable (claim.point.extract (i+1) claim.point.size)) claim.point[i]! cached.state.scale cached.state.value := by
  have same := cachedPackCoefficients_eq claim s early i
    (⟨cached.state,cached.endpoints,cached.valid⟩ : CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i)
  change sharedPackCoefficients claim s early i cached = _ at same ⊢
  exact same
/-- Generate initial shared rows or restrict and consume complete output pairs locally. -/
def sharedPackRestriction (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W)
    (rows : Array PackedE) (i : Nat) (r : W) (point : Array W) : Array PackedE × (W × W) :=
  let constants := packConstants claim.weights (sum (instanceWeights s))
  let later := eqTable (claim.point.extract (i+2) claim.point.size)
  if i = 3 then
    let rows := packedSharedRows w d (instanceWeights s) point
    (rows,sharedEndpoints rows claim.weights constants later)
  else if 4 ≤ i then foldSharedEndpoints rows r claim.weights constants later
  else (rows,sharedEndpoints rows claim.weights constants later)
/-- Each compact transition retains the following boundary's exact complete endpoint sum. -/
theorem sharedPackRestriction_valid (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W)
    (rows : Array PackedE) (i : Nat) (r : W) (point : Array W) :
    (sharedPackRestriction w d claim s rows i r point).2 =
      packEndpoints (expandRows (sharedPackRestriction w d claim s rows i r point).1) claim.weights
        (packConstants claim.weights (sum (instanceWeights s)))
        (eqTable (claim.point.extract (i+1+1) claim.point.size)) := by
  dsimp only [sharedPackRestriction]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  split
  · exact sharedEndpoints_eq ..
  · split
    · exact foldSharedEndpoints_message ..
    · exact sharedEndpoints_eq ..
/-- Compact row transitions preserve every byte of the native retained table. -/
theorem sharedPackRestriction_table (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W)
    (rows : Array PackedE) (i : Nat) (r : W) (point : Array W) :
    expandRows (sharedPackRestriction w d claim s rows i r point).1 =
      if i = 3 then packedTable w d (instanceWeights s) point
      else if 4 ≤ i then foldPacked (expandRows rows) 1600 r else expandRows rows := by
  dsimp only [sharedPackRestriction]
  split
  · exact packedSharedRows_eq ..
  · split
    · exact foldSharedEndpoints_table ..
    · rfl
/-- A compact observed transition with precisely the production phase-observer effects. -/
def observedSharedStepM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit)
    (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : SharedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    M (SharedPack claim (packConstants claim.weights (sum (instanceWeights s))) (i+1)) := do
  mark .packCoefficients true
  let coefficients := sharedPackCoefficients claim s early i cached
  mark .packCoefficients false
  let message := #[coefficients[1]!,coefficients[2]!]
  let (r,writer) := (cached.writer.writeAll message).sample
  let point := cached.point.push r
  let finish := fun (next : Array PackedE × (W × W))
      (valid : next.2 = packEndpoints (expandRows next.1) claim.weights
        (packConstants claim.weights (sum (instanceWeights s)))
        (eqTable (claim.point.extract (i+1+1) claim.point.size))) =>
    (⟨next.1,cached.scale*(1+claim.point[i]!+r),
      (1+claim.point[i]!+r)*(coefficients[0]!+r*(coefficients[1]!+r*coefficients[2]!)),
      point,cached.messages.push message,writer,next.2,valid⟩ :
        SharedPack claim (packConstants claim.weights (sum (instanceWeights s))) (i+1))
  if i = 3 then
    mark .pack false
    mark .rmfe true
    let next := sharedPackRestriction w d claim s cached.rows i r point
    mark .rmfe false
    mark .pack true
    pure (finish next (sharedPackRestriction_valid ..))
  else if 4 ≤ i then
    mark .packFolds true
    let next := sharedPackRestriction w d claim s cached.rows i r point
    mark .packFolds false
    pure (finish next (sharedPackRestriction_valid ..))
  else pure (finish (sharedPackRestriction w d claim s cached.rows i r point) (sharedPackRestriction_valid ..))
/-- Compact observed transitions preserve the complete native state and every observer effect. -/
theorem observedSharedStepM_state {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : SharedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    SharedPack.state <$> observedSharedStepM mark w d claim s early i cached =
      observedPackStepM mark w d claim s early cached.state i := by
  by_cases h3 : i = 3 <;> by_cases h4 : 4 ≤ i <;>
    simp only [observedSharedStepM,observedPackStepM,sharedPackCoefficients_eq,
      map_bind,map_pure,pure_bind,SharedPack.state,sharedPackRestriction_table,h3,h4,ite_true,ite_false]
/-- Run an observed suffix while retaining shared physical buffers between restrictions. -/
def observedSharedLoopM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit)
    (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W) :
    (count i : Nat) → SharedPack claim (packConstants claim.weights (sum (instanceWeights s))) i → M PackResult
  | 0,_,cached => pure cached.state
  | n+1,i,cached => do
    let next ← observedSharedStepM mark w d claim s early i cached
    observedSharedLoopM mark w d claim s early n (i+1) next
/-- Shared observed suffixes retain the exact complete ordered native transition sequence. -/
theorem observedSharedLoopM_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (count i : Nat) (cached : SharedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    observedSharedLoopM mark w d claim s early count i cached =
      (List.range' i count).foldlM (observedPackStepM mark w d claim s early) cached.state := by
  induction count generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [observedSharedLoopM,ih,List.range'_succ,List.foldlM_cons]
    rw [← observedSharedStepM_state mark w d claim s early i cached]
    simp only [bind_map_left]
/-- The empty compact state has exactly the native empty extension-buffer bytes. -/
theorem expandRows_empty : expandRows #[] = PackedE.zeros 0 := by
  apply PackedE.ext_get
  · rfl
  · intro i hi
    rw [expandRows_size] at hi
    exact (Nat.not_lt_zero i hi).elim
/-- Complete pack reduction with direct shared padding generation and fused local pair restrictions. -/
def observedSharedRunM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit)
    (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (writer : Writer) (value : W) : M PackResult :=
  observedSharedLoopM mark w d claim s early claim.point.size 0
    ⟨#[],lane 1,value,#[],#[],writer,
      sharedEndpoints #[] claim.weights (packConstants claim.weights (sum (instanceWeights s)))
        (eqTable (claim.point.extract 1 claim.point.size)),sharedEndpoints_eq ..⟩
/-- Complete compact reduction preserves every native output field and observer effect. -/
theorem observedSharedRunM_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (writer : Writer) (value : W) :
    observedSharedRunM mark w d claim s early writer value = observedCachedRunM mark w d claim s early writer value := by
  rw [observedSharedRunM,observedSharedLoopM_eq,observedCachedRunM_eq,← List.range_eq_range']
  simp only [SharedPack.state,expandRows_empty]
end LeanVmSecurity.Prover.Keccak
