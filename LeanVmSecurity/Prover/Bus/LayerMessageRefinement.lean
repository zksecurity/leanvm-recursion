/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.MessageRefinement

/-! Honest child openings and transcript composition across complete GKR layers. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- The retained four-child opening at a complete sampled parent point. -/
def honestGkrChildren (depth count : Nat) (leaves : Fin 3 → Nat → E) (point : Array Scalar) :
    Vector (Array Scalar) 3 :=
  Vector.ofFn fun side => Array.ofFn fun c : Fin 4 => BF64.WordExt3.ofField
    (GrandProduct.childValue depth count 2 leaves side c.val (point.toList.map BF64.WordExt3.toField))

/-- Terminal packed children are precisely the retained protocol's honest opening block. -/
theorem childRestriction_protocol_children (depth count : Nat) (leaves : Fin 3 → Nat → E)
    (side : Fin 3) (point : Array Scalar) (values : ScalarBuffer) (length : point.size = count)
    (restricted : ChildRestriction (GrandProduct.level depth (count + 2) leaves side)
      point.toList 0 values.toArray) :
    values.toArray = (honestGkrChildren depth count leaves point)[side] := by
  have size : values.toArray.size = 4 := by simpa only [pow_zero, Nat.mul_one] using restricted.1
  apply Array.ext
  · simp only [honestGkrChildren, Fin.getElem_fin, Vector.getElem_ofFn, Array.size_ofFn, size]
  · intro c hc hd
    have hc : c < 4 := by omega
    simp only [honestGkrChildren, Fin.getElem_fin, Vector.getElem_ofFn, Array.getElem_ofFn]
    apply BF64.WordExt3.toField_injective
    rw [BF64.WordExt3.toField_ofField]
    have value := restricted.2 0 (by decide) c hc
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Array.length_toList, length,
      getElem!_pos values.toArray c (by omega)] at value
    exact value

/-- The retained two-child opening at an odd product root. -/
def honestGkrBinaryChildren (depth : Nat) (leaves : Fin 3 → Nat → E) :
    Vector (Vector Scalar 2) 3 :=
  Vector.ofFn fun side => #v[BF64.WordExt3.ofField (GrandProduct.level depth 1 leaves side 0),
    BF64.WordExt3.ofField (GrandProduct.level depth 1 leaves side 1)]

/-- One honest product-tree layer: normalized protocol messages, child openings, and a true next claim. -/
def honestGkrLayer (depth : Nat) (leaves : Fin 3 → Nat → E) (state : GkrLayerState) : GkrLayerState :=
  let (lambda, sampled) := state.writer.sample
  let count := depth - state.layer
  if state.layer % 2 == 1 then
    let tails := honestGkrBinaryChildren depth leaves
    let writer := tails.toArray.foldl (fun w tail => w.writeAll tail.toArray) sampled
    let (r, writer) := writer.sample
    let point := #[r]
    ⟨state.layer - 1, point, Vector.ofFn (fun side => interpolate (tails[side])[0] (tails[side])[1] r), writer⟩
  else
    let rounds := honestGkrRounds depth count leaves state.point lambda count (#[], sampled)
    let tails := honestGkrChildren depth count leaves rounds.1
    let writer := tails.toArray.foldl Writer.writeAll rounds.2
    let (low, writer) := writer.sample
    let (high, writer) := writer.sample
    let point := #[low, high] ++ rounds.1
    ⟨state.layer - 2, point, Vector.ofFn (fun side => BF64.WordExt3.ofField
      (Protocol.mle (count + 2) (GrandProduct.level depth (count + 2) leaves side)
        (point.toList.map BF64.WordExt3.toField))), writer⟩

/-- The retained honest strategy follows the complete binary/radix-four layer schedule. -/
def honestGkrLayers (depth : Nat) (leaves : Fin 3 → Nat → E) : Nat → GkrLayerState → GkrLayerState
  | 0, state => state
  | count + 1, state => honestGkrLayers depth leaves count (honestGkrLayer depth leaves state)

set_option maxHeartbeats 1600000 in
/-- A successful radix-four layer sends the exact honest protocol transcript and exports its true next claim. -/
theorem gkrLayer_even_honest (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (inside : state.layer ≤ depth) (positive : 2 ≤ state.layer)
    (even : state.layer % 2 = 0) (length : state.point.size = depth - state.layer)
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth)
    (success : gkrLayer depth (leaves.map (productTree depth)) state = .ok result) :
    result = honestGkrLayer depth (fun side i => (leaves[side][i]?.getD one).toField) state := by
  let source : Fin 3 → Nat → E := fun side i => (leaves[side][i]?.getD one).toField
  let count := depth - state.layer
  let tables : Vector (Array Scalar) 3 := Vector.ofFn fun side =>
    let explicit := ((leaves.map (productTree depth))[side])[state.layer - 2]!
    explicit ++ Array.replicate (4 * 2 ^ count - explicit.size) one
  simp only [gkrLayer, even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at success
  cases packed : tables.mapM ScalarBuffer.ofArray with
  | error e =>
    simp only [tables, count] at packed
    simp only [packed, bind, Except.bind] at success
    cases success
  | ok children =>
    have coordinates := vectorMapM_coordinates ScalarBuffer.ofArray tables children packed
    have initial : ∀ side, ChildRestriction (GrandProduct.level depth (count + 2) source side)
        [] count children[side].toArray := by
      intro side
      rw [ScalarBuffer.ofArray_refines _ _ (coordinates side)]
      simpa only [tables, source, count, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map] using
        productTree_children_restricts depth state.layer leaves side inside positive even (fits side)
    simp only [tables, count] at packed
    simp only [packed, bind, Except.bind] at success
    cases descended : gkrRounds state.point state.writer.sample.1 count
        ⟨children, #[], state.writer.sample.2⟩ with
    | error e =>
      simp only [count] at descended
      simp only [descended] at success
      cases success
    | ok rounds =>
      have honest := gkrRounds_honest depth count source state.point state.writer.sample.1 children
        state.writer.sample.2 rounds length initial descended
      obtain ⟨terminalLength, restricted⟩ := gkrRounds_restricts _ state.point state.writer.sample.1
        count children state.writer.sample.2 rounds initial descended
      have tails : rounds.children.map ScalarBuffer.toArray = honestGkrChildren depth count source rounds.point := by
        apply Vector.ext
        intro side hs
        have hs : side < 3 := by simpa only [Vector.size] using hs
        simp only [Vector.getElem_map]
        exact childRestriction_protocol_children depth count source ⟨side, hs⟩ rounds.point
          rounds.children[side] terminalLength (restricted ⟨side, hs⟩)
      have written : rounds.children.toArray.foldl (fun w tail => w.writeAll tail.toArray) rounds.writer =
          (honestGkrChildren depth count source rounds.point).toArray.foldl Writer.writeAll rounds.writer := by
        rw [← tails, Vector.toArray_map, Array.foldl_map]
      have values (low high : Scalar) :
          (Vector.ofFn fun side : Fin 3 => interpolate
            (interpolate rounds.children[side].toArray[0]! rounds.children[side].toArray[1]! low)
            (interpolate rounds.children[side].toArray[2]! rounds.children[side].toArray[3]! low) high) =
          Vector.ofFn (fun side : Fin 3 => BF64.WordExt3.ofField
            (Protocol.mle (count + 2) (GrandProduct.level depth (count + 2) source side)
              ((#[low, high] ++ rounds.point).toList.map BF64.WordExt3.toField))) := by
        apply Vector.ext
        intro side hs
        have hs : side < 3 := by simpa only [Vector.size] using hs
        simp only [Vector.getElem_ofFn, Fin.getElem_fin]
        apply BF64.WordExt3.toField_injective
        rw [BF64.WordExt3.toField_ofField]
        simpa only [Array.length_toList, terminalLength, Array.toList_append, List.toList_toArray] using
          childRestriction_interpolate (GrandProduct.level depth (count + 2) source ⟨side, hs⟩)
            rounds.point.toList rounds.children[side].toArray (restricted ⟨side, hs⟩) low high
      simp only [count] at descended
      simp only [descended, pure, Except.pure] at success
      cases success
      simp only [honestGkrLayer, even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [← honest]
      simp only
      rw [values, written]

/-- The two transmitted children of an odd product root are the protocol's exact opening block. -/
theorem productTree_binary_children_honest (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (odd : depth % 2 = 1) :
    (Vector.ofFn fun side : Fin 3 =>
      #v[(((leaves.map (productTree depth))[side])[depth - 1]!)[0]?.getD one,
        (((leaves.map (productTree depth))[side])[depth - 1]!)[1]?.getD one]) =
      honestGkrBinaryChildren depth (fun side i => (leaves[side][i]?.getD one).toField) := by
  apply Vector.ext
  intro side hs
  have hs : side < 3 := by simpa only [Vector.size] using hs
  apply Vector.ext
  intro child hc
  have hc : child < 2 := by simpa only [Vector.size] using hc
  interval_cases child <;>
    simp only [honestGkrBinaryChildren, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_mk,
      Vector.getElem_map, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] <;>
    apply BF64.WordExt3.toField_injective <;> rw [BF64.WordExt3.toField_ofField]
  all_goals
    have index : 2 * ((depth - 1) / 2) = depth - 1 := by omega
    have dimension : depth - (depth - 1) = 1 := by omega
    first
    | simpa only [index, dimension, Fin.getElem_fin] using
        productTree_even_refines depth leaves ⟨side, hs⟩ ((depth - 1) / 2) 0 (by omega)
    | simpa only [index, dimension, Fin.getElem_fin] using
        productTree_even_refines depth leaves ⟨side, hs⟩ ((depth - 1) / 2) 1 (by omega)

set_option maxHeartbeats 800000 in
/-- The initial binary layer has the exact honest openings, challenge, next claim and writer. -/
theorem gkrLayer_odd_honest (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (layer : state.layer = depth) (odd : depth % 2 = 1)
    (success : gkrLayer depth (leaves.map (productTree depth)) state = .ok result) :
    result = honestGkrLayer depth (fun side i => (leaves[side][i]?.getD one).toField) state := by
  simp only [gkrLayer, layer, odd, beq_self_eq_true, ↓reduceIte, pure, Except.pure] at success
  cases success
  simp only [honestGkrLayer, layer, odd, beq_self_eq_true, ↓reduceIte,
    productTree_binary_children_honest depth leaves odd]

/-- An even sequence of successful native layers has the retained strategy's complete transcript. -/
theorem gkrLayers_even_honest (depth count : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (layer : state.layer = 2 * count)
    (initial : state.Complete depth (fun side i => (leaves[side][i]?.getD one).toField))
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth)
    (success : gkrLayers depth (leaves.map (productTree depth)) count state = .ok result) :
    result = honestGkrLayers depth (fun side i => (leaves[side][i]?.getD one).toField) count state := by
  induction count generalizing state with
  | zero =>
    simp only [gkrLayers] at success
    cases success
    rfl
  | succ count ih =>
    simp only [gkrLayers] at success
    cases step : gkrLayer depth (leaves.map (productTree depth)) state with
    | error e =>
      simp only [step, bind, Except.bind] at success
      cases success
    | ok next =>
      simp only [step, bind, Except.bind] at success
      have length : state.point.size = depth - state.layer := by
        simpa only [GkrLayerState.claim, List.length_map, Array.length_toList] using initial.2.1
      have honest := gkrLayer_even_honest depth leaves state next initial.1 (by omega)
        (by omega) length fits step
      obtain ⟨nextLayer, complete⟩ := gkrLayer_even_complete depth leaves state next initial.1
        (by omega) (by omega) fits step
      have rest := ih next (by omega) complete fits success
      rw [rest, honest]
      rfl

/-- The whole executable binary/radix-four schedule has the retained honest strategy's exact transcript. -/
theorem gkrLayers_honest (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (state result : GkrLayerState) (layer : state.layer = depth)
    (initial : state.Complete depth (fun side i => (leaves[side][i]?.getD one).toField))
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth)
    (success : gkrLayers depth (leaves.map (productTree depth)) ((depth + 1) / 2) state = .ok result) :
    result = honestGkrLayers depth (fun side i => (leaves[side][i]?.getD one).toField)
      ((depth + 1) / 2) state := by
  by_cases odd : depth % 2 = 1
  · have count : (depth + 1) / 2 = depth / 2 + 1 := by omega
    rw [count, gkrLayers] at success
    cases step : gkrLayer depth (leaves.map (productTree depth)) state with
    | error e =>
      simp only [step, bind, Except.bind] at success
      cases success
    | ok next =>
      simp only [step, bind, Except.bind] at success
      have honest := gkrLayer_odd_honest depth leaves state next layer odd step
      obtain ⟨nextLayer, complete⟩ := gkrLayer_odd_complete depth leaves state next layer odd step
      have rest := gkrLayers_even_honest depth (depth / 2) leaves next result (by omega) complete fits success
      rw [rest, honest, count]
      rfl
  · have count : (depth + 1) / 2 = depth / 2 := by omega
    rw [count] at success ⊢
    exact gkrLayers_even_honest depth (depth / 2) leaves state result (by omega) initial fits success

/-- Honest announced roots, child openings and normalized messages for the complete GKR descent. -/
def honestProveGkr (depth : Nat) (leaves : Fin 3 → Nat → E) (writer : Writer) : GkrResult × Writer :=
  let roots := Vector.ofFn fun side => BF64.WordExt3.ofField (GrandProduct.level depth 0 leaves side 0)
  let finalState := honestGkrLayers depth leaves ((depth + 1) / 2)
    ⟨depth, #[], roots, writer.writeAll #[roots[0], roots[2]]⟩
  (⟨roots, finalState.point, finalState.values⟩, finalState.writer)

/-- Every successful native GKR proof has exactly the retained honest roots, coefficients, openings and challenges. -/
theorem proveGkr_honest (depth : Nat) (leaves : Vector (Array Scalar) 3) (writer finalWriter : Writer)
    (result : GkrResult) (success : proveGkr depth leaves writer = .ok (result, finalWriter)) :
    (result, finalWriter) = honestProveGkr depth (fun side i => (leaves[side][i]?.getD one).toField) writer := by
  have roots : (Vector.ofFn fun side : Fin 3 =>
      (((leaves.map (productTree depth))[side])[depth]!)[0]?.getD one) =
      Vector.ofFn (fun side : Fin 3 => BF64.WordExt3.ofField
        (GrandProduct.level depth 0 (fun side i => (leaves[side][i]?.getD one).toField) side 0)) := by
    apply Vector.ext
    intro side hs
    have hs : side < 3 := by simpa only [Vector.size] using hs
    simp only [Vector.getElem_ofFn, Fin.getElem_fin]
    apply BF64.WordExt3.toField_injective
    rw [BF64.WordExt3.toField_ofField]
    simpa only [Vector.getElem_map, Fin.getElem_fin] using productTree_root_protocol depth leaves ⟨side, hs⟩
  unfold proveGkr at success
  split at success
  · cases success
  · rename_i oversized
    have fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth := by
      have all := Array.any_eq_false.mp (Bool.eq_false_iff.mpr oversized)
      intro side
      have bound := all side.val (by simpa only [Vector.size_toArray] using side.isLt)
      simp only [Vector.getElem_toArray, decide_eq_true_eq] at bound
      exact Nat.le_of_not_lt bound
    simp only [pure, Except.pure, bind, Except.bind] at success
    split at success
    · split at success
      · cases success
      · rename_i state descended
        cases success
        have honest := gkrLayers_honest depth leaves _ state rfl (gkrInitial_complete depth leaves _) fits descended
        simp only [honestProveGkr]
        rw [honest]
        simp only [roots]
    · cases success

end
end LeanVmSecurity.Prover.Bus
