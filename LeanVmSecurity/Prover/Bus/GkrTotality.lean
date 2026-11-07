/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.BusTranscriptRefinement
public import LeanVmSecurity.Prover.Bus.TableTranscriptRefinement
public import LeanVmSecurity.Instance.Bounds
/-! Native prover totality under the public witness caps. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A successful result exists for an exception-valued computation. -/
def Succeeds {α : Type} (computation : Except String α) : Prop := ∃ value, computation = .ok value

/-- Effectful list traversal succeeds when each step succeeds at every accumulator. -/
theorem foldlM_succeeds {α β : Type} (xs : List α) (f : β → α → Except String β)
    (total : ∀ state item, Succeeds (f state item)) (state : β) : Succeeds (xs.foldlM f state) := by
  induction xs generalizing state with
  | nil => exact ⟨state, rfl⟩
  | cons x xs ih =>
    obtain ⟨next, step⟩ := total state x
    simpa only [List.foldlM_cons, step, bind, Except.bind] using ih next

/-- Effectful vector traversal succeeds if every coordinate succeeds. -/
theorem vectorMapM_succeeds {α β : Type} {n : Nat} (xs : Vector α n) (f : α → Except String β)
    (total : ∀ i : Fin n, Succeeds (f xs[i])) : Succeeds (xs.mapM f) := by
  let values : Vector β n := Vector.ofFn fun i => Classical.choose (total i)
  have each (i : Fin n) : f xs[i] = .ok values[i] := by
    simpa only [values, Fin.getElem_fin, Vector.getElem_ofFn] using Classical.choose_spec (total i)
  have eq : xs.map f = values.map Except.ok := by
    apply Vector.ext
    intro i hi
    simpa only [Fin.getElem_fin, Vector.getElem_map] using each ⟨i, hi⟩
  refine ⟨values, ?_⟩
  calc
    xs.mapM f = (xs.map f).mapM id := by simpa only [Function.comp_def, id] using (Vector.mapM_map (xs := xs) (f := f) (g := id)).symm
    _ = (values.map Except.ok).mapM id := congrArg (Vector.mapM id) eq
    _ = .ok values := by rw [Vector.mapM_map]; simpa only [Vector.map_id, Function.comp_def, id, pure, Except.pure] using (Vector.mapM_pure (m := Except String) (xs := values) id)

/-- Packed scalar allocation succeeds below its native address-space guard. -/
theorem scalarBuffer_succeeds (values : Array Scalar) (fits : 8 * values.size < USize.size) :
    Succeeds (ScalarBuffer.ofArray values) := by
  unfold Succeeds
  simp only [ScalarBuffer.ofArray, dite_eq_left fits]
  exact ⟨_, rfl⟩

/-- Packed equality weights fit whenever their point has at most forty coordinates. -/
theorem equalityBuffer_succeeds (point : Array Scalar) (bound : point.size ≤ 40) (native : 8 * 2 ^ 40 < USize.size) :
    Succeeds (ScalarBuffer.ofArray (equalityTable point)) := by
  apply scalarBuffer_succeeds
  rw [equalityTable_size]
  have power := Nat.pow_le_pow_right (by decide : 1 ≤ 2) bound
  omega

/-- Every round succeeds when the recycled point fits the capped equality buffer. -/
theorem gkrRound_succeeds (recycled : Array Scalar) (lambda : Scalar) (state : GkrRoundState)
    (round : Nat) (bound : recycled.size ≤ 40) (native : 8 * 2 ^ 40 < USize.size) : Succeeds (gkrRound recycled lambda state round) := by
  obtain ⟨equality, packed⟩ := equalityBuffer_succeeds (recycled.extract (round + 1) recycled.size)
    (by simp only [Array.size_extract]; omega) native
  unfold Succeeds
  simp only [gkrRound, packed, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- The round-message loop has no failure branch for a capped recycled point. -/
theorem gkrRounds_succeeds (recycled : Array Scalar) (lambda : Scalar) (count : Nat)
    (state : GkrRoundState) (bound : recycled.size ≤ 40) (native : 8 * 2 ^ 40 < USize.size) :
    Succeeds (gkrRounds recycled lambda count state) :=
  foldlM_succeeds _ _ (fun state round => gkrRound_succeeds recycled lambda state round bound native) state

/-- An even layer can allocate all child tables and complete its round loop within the caps. -/
theorem gkrLayer_even_succeeds (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (state : GkrLayerState) (inside : state.layer ≤ depth) (positive : 2 ≤ state.layer)
    (even : state.layer % 2 = 0) (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth)
    (depthBound : depth ≤ 40) (pointBound : state.point.size ≤ 40)
    (native : 8 * 2 ^ 40 < USize.size) :
    Succeeds (gkrLayer depth (leaves.map (productTree depth)) state) := by
  let tables : Vector (Array Scalar) 3 := Vector.ofFn fun side =>
    let explicit := ((leaves.map (productTree depth))[side])[state.layer - 2]!
    explicit ++ Array.replicate (4 * 2 ^ (depth - state.layer) - explicit.size) one
  obtain ⟨children, packed⟩ := vectorMapM_succeeds tables ScalarBuffer.ofArray (by
    intro side
    apply scalarBuffer_succeeds
    have size := (productTree_children_restricts depth state.layer leaves side inside positive even (fits side)).1
    simp only [tables, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map]
    simp only [Fin.getElem_fin] at size
    rw [size]
    have power : 4 * 2 ^ (depth - state.layer) = 2 ^ (depth - state.layer + 2) := by rw [pow_add]; ring
    rw [power]
    have small : 2 ^ (depth - state.layer + 2) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (show depth - state.layer + 2 ≤ 40 by omega)
    omega)
  obtain ⟨rounds, descended⟩ := gkrRounds_succeeds state.point state.writer.sample.1
    (depth - state.layer) ⟨children, #[], state.writer.sample.2⟩ pointBound native
  unfold Succeeds
  simp only [gkrLayer, even, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    show (Vector.ofFn fun side : Fin 3 =>
      let explicit := ((leaves.map (productTree depth))[side])[state.layer - 2]!
      explicit ++ Array.replicate (4 * 2 ^ (depth - state.layer) - explicit.size) one).mapM ScalarBuffer.ofArray = .ok children from packed,
    bind, Except.bind, descended, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- Every even descent schedule succeeds from its true capped layer claim. -/
theorem gkrLayers_even_succeeds (depth count : Nat) (leaves : Vector (Array Scalar) 3)
    (state : GkrLayerState) (layer : state.layer = 2 * count)
    (initial : state.Complete depth (fun side i => (leaves[side][i]?.getD one).toField))
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth) (depthBound : depth ≤ 40)
    (native : 8 * 2 ^ 40 < USize.size) :
    Succeeds (gkrLayers depth (leaves.map (productTree depth)) count state) := by
  induction count generalizing state with
  | zero => exact ⟨state, rfl⟩
  | succ count ih =>
    have pointBound : state.point.size ≤ 40 := by
      have length := initial.2.1
      simp only [GkrLayerState.claim, List.length_map, Array.length_toList] at length
      omega
    obtain ⟨next, step⟩ := gkrLayer_even_succeeds depth leaves state initial.1 (by omega)
      (by omega) fits depthBound pointBound native
    obtain ⟨nextLayer, complete⟩ := gkrLayer_even_complete depth leaves state next initial.1
      (by omega) (by omega) fits step
    obtain ⟨result, rest⟩ := ih next (by omega) complete fits
    exact ⟨result, by simp only [gkrLayers, step, bind, Except.bind, rest]⟩

/-- The odd binary head and every following radix-four layer succeed within the public cap. -/
theorem gkrLayers_succeeds (depth : Nat) (leaves : Vector (Array Scalar) 3)
    (state : GkrLayerState) (layer : state.layer = depth)
    (initial : state.Complete depth (fun side i => (leaves[side][i]?.getD one).toField))
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth) (depthBound : depth ≤ 40)
    (native : 8 * 2 ^ 40 < USize.size) :
    Succeeds (gkrLayers depth (leaves.map (productTree depth)) ((depth + 1) / 2) state) := by
  by_cases odd : depth % 2 = 1
  · have count : (depth + 1) / 2 = depth / 2 + 1 := by omega
    have step : Succeeds (gkrLayer depth (leaves.map (productTree depth)) state) :=
      by
        unfold Succeeds
        simp only [gkrLayer, layer, odd, beq_self_eq_true, ↓reduceIte, pure, Except.pure]
        exact ⟨_, rfl⟩
    obtain ⟨next, step⟩ := step
    obtain ⟨nextLayer, complete⟩ := gkrLayer_odd_complete depth leaves state next layer odd step
    obtain ⟨result, rest⟩ := gkrLayers_even_succeeds depth (depth / 2) leaves next
      (by omega) complete fits depthBound native
    exact ⟨result, by simp only [count, gkrLayers, step, bind, Except.bind, rest]⟩
  · have count : (depth + 1) / 2 = depth / 2 := by omega
    rw [count]
    exact gkrLayers_even_succeeds depth (depth / 2) leaves state (by omega) initial fits depthBound native

/-- Capped balanced leaf arrays always produce a native GKR proof. -/
theorem proveGkr_succeeds (depth : Nat) (leaves : Vector (Array Scalar) 3) (writer : Writer)
    (fits : ∀ side : Fin 3, leaves[side].size ≤ 2 ^ depth) (depthBound : depth ≤ 40) (native : 8 * 2 ^ 40 < USize.size)
    (balanced : (∏ i : Fin (2 ^ depth), (leaves[0][i.val]?.getD one).toField) =
      ∏ i : Fin (2 ^ depth), (leaves[1][i.val]?.getD one).toField) :
    Succeeds (proveGkr depth leaves writer) := by
  have prefixes : leaves.toArray.any (fun values => 2 ^ depth < values.size) = false := by
    apply Array.any_eq_false.mpr
    intro i hi
    simpa only [Vector.getElem_toArray, Fin.getElem_fin, decide_eq_true_eq] using not_lt.mpr (fits ⟨i, by simpa only [Vector.size_toArray] using hi⟩)
  have roots : equal ((((leaves.map (productTree depth))[0])[depth]!)[0]?.getD one)
      ((((leaves.map (productTree depth))[1])[depth]!)[0]?.getD one) = true := by
    apply (equal_iff _ _).mpr
    simpa only [Vector.getElem_map, productTree_root_refines] using balanced
  let rootValues := Vector.ofFn fun side : Fin 3 => (((leaves.map (productTree depth))[side])[depth]!)[0]?.getD one
  obtain ⟨result, descended⟩ := gkrLayers_succeeds depth leaves
    ⟨depth, #[], rootValues, writer.writeAll #[rootValues[0], rootValues[2]]⟩ rfl
    (gkrInitial_complete depth leaves _) fits depthBound native
  simp only [rootValues, Fin.getElem_fin, Vector.getElem_ofFn] at descended
  unfold Succeeds
  simp only [proveGkr, prefixes, Bool.false_eq_true, ↓reduceIte, Vector.getElem_ofFn, Fin.getElem_fin, roots, bind, Except.bind, pure, Except.pure, descended]
  exact ⟨_, rfl⟩

end
end LeanVmSecurity.Prover.Bus
