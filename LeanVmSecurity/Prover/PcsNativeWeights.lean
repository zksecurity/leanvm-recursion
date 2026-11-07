/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeBoundary

/-! Physical placement and field interpretation of native opening weights. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 2048
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus

/-- Ordered finite claim families use precisely the geometric coefficient at each position. -/
theorem batch_ofFn_weight {n count : Nat} (claims : Fin count → Whir.Claim E n) (lambda : E) :
    (Whir.batch (List.ofFn claims) lambda).weight =
      fun u => ∑ q : Fin count, lambda^q.val * (claims q).weight u := by
  induction count with
  | zero => simp only [List.ofFn_zero, Whir.batch, List.zipIdx_nil, List.map_nil,
      List.sum_nil, Fin.sum_univ_zero]
  | succ count ih =>
    rw [List.ofFn_succ, Pcs.boundaryBatch_weight, ih]
    funext u
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
    apply congrArg (fun x : E => (claims 0).weight u + x)
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The shared native power table has exactly the ordinary increasing field powers. -/
theorem powers_eq (lambda : Scalar) (count : Nat) :
    powers lambda count = ((List.range count).map fun i => lambda^i).toArray := by
  have identity : one = lambda^0 := by
    apply WordExt3.toField_injective
    change (1 : E) = WordExt3.ringEquiv (lambda^0)
    rw [map_pow, pow_zero]
  rw [powers, identity, CompStark.Pcs.powersFrom_eq, ← List.range_eq_range']

/-- Every requested shared batching power is retained. -/
theorem powers_size (lambda : Scalar) (count : Nat) : (powers lambda count).size = count := by
  simp only [powers_eq, List.size_toArray, List.length_map, List.length_range]

/-- Each native shared batching power has the exact protocol field value. -/
theorem powers_refines (lambda : Scalar) (count : Nat) (i : Fin count) :
    (powers lambda count)[i.val]!.toField = lambda.toField^i.val := by
  rw [powers_eq]
  rw [getElem!_pos _ i.val (by
    simpa only [List.size_toArray, List.length_map, List.length_range] using i.isLt)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
  exact WordExt3.ringEquiv.map_pow lambda i.val

/-- Scattering into a fixed physical stack preserves its complete shape. -/
theorem scatter_size (out : Array Scalar) (offset : Nat) (values : Array Scalar) (scale : Scalar) :
    (scatter out offset values scale).size = out.size := by
  simp only [scatter, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure]
  have loop (items : List Nat) (acc : Array Scalar) :
      (items.foldl (fun acc i => acc.set! (offset+i) (add acc[offset+i]! (mul scale values[i]!))) acc).size =
        acc.size := by
    induction items generalizing acc with
    | nil => rfl
    | cons i items ih => rw [List.foldl_cons, ih, Array.size_set!]
  exact loop _ out

/-- One physical scatter adds its scaled tensor precisely on the intersecting stack range. -/
theorem scatter_refines (out : Array Scalar) (offset : Nat) (values : Array Scalar)
    (scale : Scalar) (i : Fin out.size) :
    (scatter out offset values scale)[i.val]!.toField = out[i.val]!.toField +
      if offset ≤ i.val ∧ i.val < offset+values.size then
        scale.toField * values[i.val-offset]!.toField else 0 := by
  have step (acc : Array Scalar) (valid : i.val < acc.size) (k : Nat) :
      (acc.set! (offset+k) (add acc[offset+k]! (mul scale values[k]!)))[i.val]!.toField =
        acc[i.val]!.toField + if offset+k = i.val then scale.toField * values[k]!.toField else 0 := by
    by_cases same : offset+k = i.val
    · rw [same, Array.getElem!_set!_self _ _ _ valid, add_toField, mul_toField]
      simp only [↓reduceIte]
    · rw [Array.getElem!_set!_ne _ _ _ _ same]
      simp only [same, ↓reduceIte, add_zero]
  let term (k : Nat) := if offset+k = i.val then scale.toField * values[k]!.toField else 0
  have loop (items : List Nat) (acc : Array Scalar) (valid : i.val < acc.size) :
      ((items.foldl (fun acc k => acc.set! (offset+k) (add acc[offset+k]! (mul scale values[k]!))) acc)[i.val]!).toField =
        acc[i.val]!.toField + (items.map term).sum := by
    induction items generalizing acc with
    | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    | cons k items ih =>
      rw [List.foldl_cons, ih _ (by simpa only [Array.size_set!] using valid), step acc valid k,
        List.map_cons, List.sum_cons, add_assoc]
  have range (n : Nat) : ((List.range n).map term).sum = ∑ k ∈ Finset.range n, term k := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]
  simp only [scatter, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← List.range_eq_range', loop _ out i.isLt, range]
  congr 1
  by_cases low : offset ≤ i.val
  · have hit (k : Nat) : offset+k = i.val ↔ k = i.val-offset := by omega
    simp only [term, hit, Finset.sum_ite_eq', Finset.mem_range, low, true_and]
    have high : i.val-offset < values.size ↔ i.val < offset+values.size := by omega
    simp only [high]
  · have misses (k : Nat) : offset+k ≠ i.val := by omega
    simp only [term, misses, ↓reduceIte, Finset.sum_const_zero, low, false_and]

/-- Place a local Boolean table in its exact physical stack interval, with zeros elsewhere. -/
def placedTable (n m offset : Nat) (table : Whir.Table E m) : Whir.Table E n := fun u =>
  let index := (LeanVmSecurity.Pcs.cubeIndex n u).val
  if h : offset ≤ index ∧ index < offset+2^m then
    table (LeanVmSecurity.Pcs.mask m ⟨index-offset, by omega⟩) else 0

/-- Native scattering implements scaled physical placement of a complete local Boolean table. -/
theorem scatter_arrayTable (n m : Nat) (out : Array Scalar) (offset : Nat)
    (values : Array Scalar) (scale : Scalar) (outSize : out.size = 2^n)
    (valuesSize : values.size = 2^m) :
    arrayTable n (scatter out offset values scale) =
      fun u => arrayTable n out u + scale.toField * placedTable n m offset (arrayTable m values) u := by
  funext u
  let index := LeanVmSecurity.Pcs.cubeIndex n u
  have valid : index.val < out.size := by rw [outSize]; exact index.isLt
  change (scatter out offset values scale)[index.val]!.toField = _
  rw [scatter_refines out offset values scale ⟨index.val, valid⟩]
  simp only [valuesSize]
  by_cases region : offset ≤ (LeanVmSecurity.Pcs.cubeIndex n u).val ∧
      (LeanVmSecurity.Pcs.cubeIndex n u).val < offset+2^m
  · have inverse (j : Fin (2^m)) :
        LeanVmSecurity.Pcs.cubeIndex m (LeanVmSecurity.Pcs.mask m j) = j :=
      (LeanVmSecurity.Pcs.cubeEquiv m).symm_apply_apply j
    simp only [index, placedTable, arrayTable, region, and_self, ↓reduceIte, ↓reduceDIte, inverse]
  · simp only [index, placedTable, arrayTable, region, ↓reduceIte, ↓reduceDIte, mul_zero]

/-- A placed native equality tensor has the mathematical point-opening weight on its physical interval. -/
theorem scatter_equality (n : Nat) (out : Array Scalar) (offset : Nat)
    (point : Array Scalar) (scale : Scalar) (size : out.size = 2^n) :
    arrayTable n (scatter out offset (equalityTable point) scale) =
      fun u => arrayTable n out u + scale.toField * placedTable n point.size offset
        (Whir.eqWeight (fun i => point[i.val]!.toField)) u := by
  rw [scatter_arrayTable n point.size out offset _ scale size (equalityTable_size point),
    equality_arrayTable point.size point rfl]

/-- The exact point-opening tensor at its physical stack placement. -/
def pointWeight (n : Nat) (claim : PointClaim) : Whir.Table E n :=
  placedTable n claim.point.size claim.offset (Whir.eqWeight (fun i => claim.point[i.val]!.toField))

/-- Shared coordinate images implement the specified six-stage map on every equality coefficient. -/
theorem mapped_equality (maps : Vector Scalar 6) (point : Array Scalar) :
    arrayTable point.size ((equalityTable point).map
      (CompStark.Pcs.applyCoordinates (CompStark.Pcs.coordinateWeights maps))) =
      fun u => CompStark.Pcs.frobeniusMap
        ((CompStark.Pcs.binary64Stages maps).map fun stage => (stage.1, stage.2.toField))
        (Whir.eqWeight (fun i => point[i.val]!.toField) u) := by
  funext u
  let index := LeanVmSecurity.Pcs.cubeIndex point.size u
  have valid : index.val < (equalityTable point).size := by
    rw [equalityTable_size]; exact index.isLt
  change (((equalityTable point).map
    (CompStark.Pcs.applyCoordinates (CompStark.Pcs.coordinateWeights maps)))[index.val]!).toField = _
  rw [getElem!_pos _ index.val (by simpa only [Array.size_map] using valid),
    Array.getElem_map, ← getElem!_pos _ index.val valid, CompStark.Pcs.applyCoordinates_refines,
    CompStark.Pcs.binary64Map, CompStark.Pcs.wordMap_refines]
  have equality := congrFun (equality_arrayTable point.size point rfl) u
  change (equalityTable point)[index.val]!.toField = _ at equality
  rw [equality]

/-- Materializing all physical point tensors is the exact scaled sum of their mathematical placements. -/
theorem buildWeight_arrayTable (n : Nat) (points : Array PointClaim) (ringPoint : Array Scalar)
    (offset : Nat) (prepared : Setup) :
    let ring := (equalityTable ringPoint).map (CompStark.Pcs.applyCoordinates prepared.coordinates)
    arrayTable n (buildWeight n points ringPoint offset prepared) =
      fun u => prepared.scales[0]!.toField *
        placedTable n ringPoint.size offset (arrayTable ringPoint.size ring) u +
        ((List.range points.size).map fun i =>
          prepared.scales[i+1]!.toField * pointWeight n points[i]! u).sum := by
  dsimp only
  let ring := (equalityTable ringPoint).map (CompStark.Pcs.applyCoordinates prepared.coordinates)
  let start := scatter (Array.replicate (2^n) zero) offset ring prepared.scales[0]!
  have ringSize : ring.size = 2^ringPoint.size := by
    simp only [ring, Array.size_map, equalityTable_size]
  have startSize : start.size = 2^n := by
    simp only [start, scatter_size, Array.size_replicate]
  let step (acc : Array Scalar) (i : Nat) :=
    scatter acc (points[i]!).offset (equalityTable (points[i]!).point) prepared.scales[i+1]!
  have loop (items : List Nat) (acc : Array Scalar) (size : acc.size = 2^n) (u : Whir.Cube n) :
      arrayTable n (items.foldl step acc) u = arrayTable n acc u +
        (items.map fun i => prepared.scales[i+1]!.toField * pointWeight n points[i]! u).sum := by
    induction items generalizing acc with
    | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    | cons i items ih =>
      rw [List.foldl_cons, ih _ (by simpa only [step, scatter_size] using size)]
      rw [show arrayTable n (step acc i) u = arrayTable n acc u +
        prepared.scales[i+1]!.toField * pointWeight n points[i]! u from
          congrFun (scatter_equality n acc _ _ _ size) u]
      rw [List.map_cons, List.sum_cons, add_assoc]
  have initial (u : Whir.Cube n) : arrayTable n start u = prepared.scales[0]!.toField *
      placedTable n ringPoint.size offset (arrayTable ringPoint.size ring) u := by
    have result := congrFun (scatter_arrayTable n ringPoint.size (Array.replicate (2^n) zero)
      offset ring prepared.scales[0]! (Array.size_replicate ..) ringSize) u
    have empty : arrayTable n (Array.replicate (2^n) zero) u = 0 := by
      unfold arrayTable
      rw [getElem!_pos _ _ (by simpa only [Array.size_replicate] using
        (LeanVmSecurity.Pcs.cubeIndex n u).isLt), Array.getElem_replicate]
      rfl
    simpa only [empty, zero_add] using result
  funext u
  simp only [buildWeight, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, ← List.range_eq_range']
  exact (loop (List.range points.size) start startSize u).trans (congrArg
    (fun a => a + ((List.range points.size).map fun i =>
      prepared.scales[i+1]!.toField * pointWeight n points[i]! u).sum) (initial u))

/-- Every physical point scatter retains the complete initial weight's shape. -/
theorem buildWeight_size (n : Nat) (points : Array PointClaim) (ringPoint : Array Scalar)
    (offset : Nat) (prepared : Setup) :
    (buildWeight n points ringPoint offset prepared).size = 2^n := by
  have loop (items : List Nat) (acc : Array Scalar) :
      (items.foldl (fun acc i => scatter acc (points[i]!).offset
        (equalityTable (points[i]!).point) prepared.scales[i+1]!) acc).size = acc.size := by
    induction items generalizing acc with
    | nil => rfl
    | cons i items ih => rw [List.foldl_cons, ih, scatter_size]
  simp only [buildWeight, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, loop, scatter_size, Array.size_replicate]

/-- The mapped ring tensor at the precise committed physical stack interval. -/
def ringWeight (n : Nat) (point : Array Scalar) (offset : Nat) (maps : Vector Scalar 6) :
    Whir.Table E n :=
  placedTable n point.size offset (fun u => CompStark.Pcs.frobeniusMap
    ((CompStark.Pcs.binary64Stages maps).map fun stage => (stage.1, stage.2.toField))
    (Whir.eqWeight (fun i => point[i.val]!.toField) u))

/-- Initial batching gives the mapped ring claim coefficient one and shifts every point claim once. -/
theorem buildWeight_batch (n : Nat) (points : Array PointClaim) (ringPoint : Array Scalar)
    (offset : Nat) (maps : Vector Scalar 6) (lambda : Scalar) (ringValue : E) :
    arrayTable n (buildWeight n points ringPoint offset
      ⟨CompStark.Pcs.coordinateWeights maps, powers lambda (points.size+1)⟩) =
      (Whir.batch (⟨ringWeight n ringPoint offset maps, ringValue⟩ :: List.ofFn
        (fun i : Fin points.size => ⟨pointWeight n points[i.val]!, points[i.val]!.value.toField⟩))
        lambda.toField).weight := by
  rw [buildWeight_arrayTable, Pcs.boundaryBatch_weight, batch_ofFn_weight]
  funext u
  simp only [powers_refines lambda (points.size+1) ⟨0, by omega⟩, pow_zero, one_mul]
  rw [mapped_equality]
  change ringWeight n ringPoint offset maps u + _ = _
  congr 1
  have range (count : Nat) (f : Nat → E) :
      ((List.range count).map f).sum = ∑ i : Fin count, f i.val := by
    induction count with
    | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Fin.sum_univ_zero]
    | succ count ih => rw [List.sum_range_succ, Fin.sum_univ_castSucc, ih]; rfl
  rw [range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [powers_refines lambda (points.size+1) ⟨i.val+1, by omega⟩]
  simp only [pow_succ]
  ring

end LeanVmSecurity.Prover.PcsNative
