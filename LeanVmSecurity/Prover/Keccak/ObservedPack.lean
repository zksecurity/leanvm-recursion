/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.CachedPack

/-! Phase-preserving observed pack transitions and fused endpoint caches. -/
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open BF64

/-- The exact scalar pack transition with all production phase boundaries. -/
def observedPackStepM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit)
    (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (state : PackResult) (i : Nat) : M PackResult := do
  mark .packCoefficients true
  let coefficients := if i < 4 then (earlyRound early claim.point state.point).map (state.scale*·)
    else packRoundFromClaim state.table claim.weights (packConstants claim.weights (sum (instanceWeights s)))
      (eqTable (claim.point.extract (i+1) claim.point.size)) claim.point[i]! state.scale state.value
  mark .packCoefficients false
  let message := #[coefficients[1]!,coefficients[2]!]
  let (r,writer) := (state.writer.writeAll message).sample
  let point := state.point.push r
  let table ← if i = 3 then do
      mark .pack false
      mark .rmfe true
      let table := packedTable w d (instanceWeights s) point
      mark .rmfe false
      mark .pack true
      pure table
    else if 4 ≤ i then do
      mark .packFolds true
      let table := foldPacked state.table 1600 r
      mark .packFolds false
      pure table
    else pure state.table
  pure ⟨table,state.scale*(1+claim.point[i]!+r),
    (1+claim.point[i]!+r)*(coefficients[0]!+r*(coefficients[1]!+r*coefficients[2]!)),
    point,state.messages.push message,writer⟩

/-- Fused transition with the same observer sequence and a certified next-message cache. -/
def observedCachedStepM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit)
    (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    M (CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) (i+1)) := do
  mark .packCoefficients true
  let state := cached.state
  let coefficients := cachedPackCoefficients claim s early i cached
  mark .packCoefficients false
  let message := #[coefficients[1]!,coefficients[2]!]
  let (r,writer) := (state.writer.writeAll message).sample
  let point := state.point.push r
  let finish := fun (next : PackedE × (W × W))
      (valid : next.2 = packEndpoints next.1 claim.weights
        (packConstants claim.weights (sum (instanceWeights s)))
        (eqTable (claim.point.extract (i+1+1) claim.point.size))) =>
    (⟨⟨next.1,state.scale*(1+claim.point[i]!+r),
      (1+claim.point[i]!+r)*(coefficients[0]!+r*(coefficients[1]!+r*coefficients[2]!)),
      point,state.messages.push message,writer⟩,next.2,valid⟩ :
        CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) (i+1))
  if i = 3 then
    mark .pack false
    mark .rmfe true
    let next := cachedPackRestriction w d claim s state.table i r point
    mark .rmfe false
    mark .pack true
    pure (finish next (cachedPackRestriction_valid ..))
  else if 4 ≤ i then
    mark .packFolds true
    let next := cachedPackRestriction w d claim s state.table i r point
    mark .packFolds false
    pure (finish next (cachedPackRestriction_valid ..))
  else pure (finish (cachedPackRestriction w d claim s state.table i r point) (cachedPackRestriction_valid ..))

/-- The observed fused transition preserves the entire state and every observer effect. -/
theorem observedCachedStepM_state {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (cached : CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    CachedPack.state <$> observedCachedStepM mark w d claim s early i cached =
      observedPackStepM mark w d claim s early cached.state i := by
  by_cases h3 : i = 3 <;> by_cases h4 : 4 ≤ i <;>
    simp only [observedCachedStepM,observedPackStepM,cachedPackCoefficients_eq,
      map_bind,map_pure,pure_bind,cachedPackRestriction_table,h3,h4,ite_true,ite_false]

/-- Run all remaining observed transitions with the certified endpoint cache. -/
def observedCachedLoopM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit)
    (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W) :
    (count i : Nat) → CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i → M PackResult
  | 0,_,cached => pure cached.state
  | n+1,i,cached => do
    let next ← observedCachedStepM mark w d claim s early i cached
    observedCachedLoopM mark w d claim s early n (i+1) next

/-- Fused observed suffixes preserve all complete state and phase-observer effects. -/
theorem observedCachedLoopM_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (count i : Nat) (cached : CachedPack claim (packConstants claim.weights (sum (instanceWeights s))) i) :
    observedCachedLoopM mark w d claim s early count i cached =
      (List.range' i count).foldlM (observedPackStepM mark w d claim s early) cached.state := by
  induction count generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [observedCachedLoopM,ih,List.range'_succ,List.foldlM_cons]
    rw [← observedCachedStepM_state mark w d claim s early i cached]
    simp only [bind_map_left]

/-- Complete observed pack reduction retaining the next message during each late restriction. -/
def observedCachedRunM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit)
    (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (writer : Writer) (value : W) : M PackResult :=
  let state : PackResult := ⟨PackedE.zeros 0,lane 1,value,#[],#[],writer⟩
  observedCachedLoopM mark w d claim s early claim.point.size 0
    ⟨state,packEndpoints state.table claim.weights (packConstants claim.weights (sum (instanceWeights s)))
      (eqTable (claim.point.extract 1 claim.point.size)),rfl⟩

/-- Complete observed fusion preserves the exact ordered scalar pack reduction. -/
theorem observedCachedRunM_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (writer : Writer) (value : W) :
    observedCachedRunM mark w d claim s early writer value =
      (List.range claim.point.size).foldlM (observedPackStepM mark w d claim s early)
        ⟨PackedE.zeros 0,lane 1,value,#[],#[],writer⟩ := by
  unfold observedCachedRunM
  rw [observedCachedLoopM_eq,← List.range_eq_range']

/-- Project an ordered monadic fold through a state refinement. -/
theorem foldlM_project {M : Type → Type} [Monad M] [LawfulMonad M]
    {α β ι : Type} (project : α → β) (fast : α → ι → M α) (spec : β → ι → M β)
    (same : ∀ state index, project <$> fast state index = spec (project state) index)
    (indices : List ι) (state : α) :
    project <$> indices.foldlM fast state = indices.foldlM spec (project state) := by
  induction indices generalizing state with
  | nil => simp only [List.foldlM_nil,map_pure]
  | cons i indices ih =>
    simp only [List.foldlM_cons,map_bind,ih]
    rw [← same state i]
    simp only [bind_map_left]

/-- The scalar observed transition in the production mutable-tuple order. -/
def observedPackTupleStepM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit)
    (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (state : PackTuple) (i : Nat) : M PackTuple := do
  let mut writer := state.1
  let mut value := state.2.1
  let mut table := state.2.2.1
  let mut scale := state.2.2.2.1
  let mut point := state.2.2.2.2.1
  let mut packMessages := state.2.2.2.2.2
  let constants := packConstants claim.weights (sum (instanceWeights s))
  let mu := instanceWeights s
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
  return (writer,value,table,scale,point,packMessages)

/-- Scalar observed transitions preserve every mutable-tuple field. -/
theorem observedPackTupleStepM_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (state : PackResult) (i : Nat) :
    PackResult.toTuple <$> observedPackStepM mark w d claim s early state i =
      observedPackTupleStepM mark w d claim s early state.toTuple i := by
  by_cases h3 : i = 3 <;> by_cases h4 : 4 ≤ i <;>
    simp only [observedPackStepM,observedPackTupleStepM,PackResult.toTuple,
      h3,h4,ite_true,ite_false,map_bind,map_pure,pure_bind]

/-- The observed structural fold preserves the complete production mutable tuple. -/
theorem observedPackRunM_tuple {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (writer : Writer) (value : W) :
    PackResult.toTuple <$> observedCachedRunM mark w d claim s early writer value =
      (List.range claim.point.size).foldlM (observedPackTupleStepM mark w d claim s early)
        (writer,value,PackedE.zeros 0,lane 1,#[],#[]) := by
  rw [observedCachedRunM_eq]
  exact foldlM_project PackResult.toTuple _ _ (observedPackTupleStepM_eq mark w d claim s early) _ _
/-- The yielding production loop transition in its exact mutable-tuple order. -/
def observedPackTupleYieldM {M : Type → Type} [Monad M] (mark : Phase → Bool → M Unit)
    (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (state : PackTuple) : M (ForInStep PackTuple) := do
  let mut writer := state.1
  let mut value := state.2.1
  let mut table := state.2.2.1
  let mut scale := state.2.2.2.1
  let mut point := state.2.2.2.2.1
  let mut packMessages := state.2.2.2.2.2
  let constants := packConstants claim.weights (sum (instanceWeights s))
  let mu := instanceWeights s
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
  return .yield (writer,value,table,scale,point,packMessages)


/-- The yielding loop performs exactly one complete observed tuple transition. -/
theorem observedPackTupleYieldM_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (i : Nat) (state : PackTuple) :
    observedPackTupleYieldM mark w d claim s early i state =
      ForInStep.yield <$> observedPackTupleStepM mark w d claim s early state i := by
  by_cases h3 : i = 3 <;> by_cases h4 : 4 ≤ i <;>
    simp only [observedPackTupleYieldM,observedPackTupleStepM,
      h3,h4,ite_true,ite_false,map_bind,map_pure]

/-- The complete yielding production loop is its ordered monadic tuple fold. -/
theorem observedPackForIn_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (count : Nat) (state : PackTuple) :
    forIn (List.range count) state (observedPackTupleYieldM mark w d claim s early) =
      (List.range count).foldlM (observedPackTupleStepM mark w d claim s early) state := by
  change forIn (List.range count) state (fun i state => observedPackTupleYieldM mark w d claim s early i state) = _
  simp only [observedPackTupleYieldM_eq]
  simpa only [id_map'] using List.forIn_yield_eq_foldlM (l := List.range count)
    (fun i state => observedPackTupleStepM mark w d claim s early state i) (fun _ _ next => next) state

/-- Recover the complete structural pack state from its production mutable tuple. -/
def PackTuple.toResult (state : PackTuple) : PackResult :=
  ⟨state.2.2.1,state.2.2.2.1,state.2.1,state.2.2.2.2.1,state.2.2.2.2.2,state.1⟩

/-- Tuple reconstruction retains every pack-state field. -/
theorem PackResult.toTuple_toResult (state : PackResult) : state.toTuple.toResult = state := rfl

/-- The fused run reconstructs exactly the observed production tuple fold. -/
theorem observedCachedRunM_as_tuple {M : Type → Type} [Monad M] [LawfulMonad M]
    (mark : Phase → Bool → M Unit) (w : SlicedWitness) (d : Nat) (claim : Claim) (s : W) (early : Array W)
    (writer : Writer) (value : W) :
    observedCachedRunM mark w d claim s early writer value =
      PackTuple.toResult <$> (List.range claim.point.size).foldlM
        (observedPackTupleStepM mark w d claim s early) (writer,value,PackedE.zeros 0,lane 1,#[],#[]) := by
  rw [← observedPackRunM_tuple mark w d claim s early writer value,Functor.map_map]
  simp only [PackResult.toTuple_toResult,id_map']

end LeanVmSecurity.Prover.Keccak
