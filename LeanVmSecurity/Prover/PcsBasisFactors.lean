/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsBasisPoint
public import LeanVmSecurity.Prover.PcsBasisLanes
public import LeanVmSecurity.Prover.PcsNativeCommitment

/-! Physical factorization of the prepared production Basis. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field LeanVmSecurity.Protocol BF64 Bus CompStark.Pcs
attribute [local irreducible] WordExt3.toField Word.toField

/-- Successful list traversal retains the successful computation at every occupied index. -/
private theorem list_mapM_get {α β ε : Type} (f : α → Except ε β) (xs : List α) (ys : List β)
    (success : xs.mapM f = .ok ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    f xs[i] = .ok ys[i] := by
  induction xs generalizing ys i with
  | nil => cases hx
  | cons x xs ih =>
    rw [List.mapM_cons] at success
    cases head : f x with
    | error e => simp only [head, bind, Except.bind, reduceCtorEq] at success
    | ok y =>
      cases tail : xs.mapM f with
      | error e => simp only [head, tail, bind, Except.bind, reduceCtorEq] at success
      | ok zs =>
        simp only [head, tail, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at success
        subst ys
        cases i with
        | zero => exact head
        | succ i =>
          exact ih zs tail i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hx)
            (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hy)

/-- Vector traversal retains each checked point window at its original claim index. -/
theorem vector_mapM_get {α β ε : Type} {n : Nat} (f : α → Except ε β)
    (xs : Vector α n) (ys : Vector β n) (success : xs.mapM f = .ok ys) (i : Fin n) :
    f xs[i] = .ok ys[i] := by
  have arrays := congrArg (fun result => Vector.toArray <$> result) success
  rw [Vector.toArray_mapM, Array.mapM_eq_mapM_toList] at arrays
  change (xs.toList.mapM f).map List.toArray = .ok ys.toArray at arrays
  have lists : xs.toList.mapM f = .ok ys.toList := by
    cases result : xs.toList.mapM f with
    | error e => simp only [result, Except.map, reduceCtorEq] at arrays
    | ok values =>
      have eq : values.toArray = ys.toArray := by
        simpa only [result, Functor.map, Except.map, Except.ok.injEq] using arrays
      have same : values = ys.toList := by
        simpa only [List.toList_toArray, Vector.toList] using congrArg Array.toList eq
      rw [same]
  have entry := list_mapM_get f xs.toList ys.toList lists i.val
    (by simpa only [Vector.length_toList] using i.isLt)
    (by simpa only [Vector.length_toList] using i.isLt)
  simpa only [Vector.getElem_toList, Fin.getElem_fin] using entry

/-- Lane-major tables use the physical low bits followed by the lane bits. -/
theorem blockedTable_physical (lanes vars : Nat) (values : Array Scalar)
    (l : Whir.Cube lanes) (x : Whir.Cube vars) :
    blockedTable lanes vars values (Fin.addCases l x) =
      arrayTable (vars+lanes) values (Fin.addCases x l) := by
  rw [blockedTable_append]
  simp only [arrayTable, cubeIndex_append, Algebra.cubeIndex]
  rw [Nat.mul_comm, Nat.add_comm]

/-- The native lane selector is the complete high-point equality tensor. -/
theorem pointBasisLanes_weight (vars offset : Nat) (point : Array Scalar) :
    arrayTable 6 (pointBasisLanes vars offset point) =
      Whir.eqWeight (fun i =>
        (liftPoint 6 (offset/2^vars) (point.extract vars point.size))[i].toField) := by
  rw [pointBasisLanes, equality_arrayTable 6 _ (Vector.size_toArray _)]
  rfl

/-- Checked point factors reconstruct the complete physical point-opening weight. -/
theorem pointBasis_factors (vars offset : Nat) (point : Array Scalar)
    (window : BasisWindow (2^vars))
    (success : pointBasisWindow vars (vars+6) offset point = .ok window)
    (x : Whir.Cube vars) (l : Whir.Cube 6) :
    window.expand[LeanVmSecurity.Pcs.cubeIndex vars x].toField *
      arrayTable 6 (pointBasisLanes vars offset point) l =
      placedTable (vars+6) point.size offset
        (Whir.eqWeight (fun i => point[i.val]!.toField)) (Fin.addCases x l) := by
  have valid := pointBasisWindow_valid vars (vars+6) offset point window success
  rw [congrFun (pointBasisWindow_weight vars (vars+6) offset point window success) x,
    pointBasisLanes_weight, pointWeight_split vars 6 offset point valid.1 valid.2.1 valid.2.2]

/-- Zero-preserving additive maps commute with physical interval placement. -/
theorem placedTable_map (n m offset : Nat) (table : Whir.Table E m) (f : E →+ E) :
    placedTable n m offset (fun u => f (table u)) =
      fun u => f (placedTable n m offset table u) := by
  funext u
  simp only [placedTable]
  split_ifs
  · rfl
  · exact (map_zero f).symm

/-- The ring weight factors into shared low binary columns and mapped high lane coefficients. -/
theorem ringBasis_factors (vars offset : Nat) (point : Array Scalar) (maps : Vector Scalar 6)
    (window : BasisWindow (2^vars))
    (success : pointBasisWindow vars (vars+6) offset point = .ok window)
    (x : Whir.Cube vars) (l : Whir.Cube 6) :
    ringWeight (vars+6) point offset maps (Fin.addCases x l) =
      ∑ bit : Fin 192,
        (if packedBit (mapLimb window.expand[LeanVmSecurity.Pcs.cubeIndex vars x]
          ⟨bit.val/64, by omega⟩).val ⟨bit.val%64, by omega⟩ then 1 else 0) *
        (applyCoordinates (coordinateWeights maps)
          (mul (coordinateBasis bit)
            (pointBasisLanes vars offset point)[(LeanVmSecurity.Pcs.cubeIndex 6 l).val]!)).toField := by
  have valid := pointBasisWindow_valid vars (vars+6) offset point window success
  let stages := (binary64Stages maps).map fun stage => (stage.1, stage.2.toField)
  have mapped := congrFun (placedTable_map (vars+6) point.size offset
    (Whir.eqWeight (fun i => point[i.val]!.toField)) (frobeniusAddHom stages)) (Fin.addCases x l)
  change ringWeight (vars+6) point offset maps (Fin.addCases x l) =
    frobeniusMap stages (placedTable (vars+6) point.size offset
      (Whir.eqWeight (fun i => point[i.val]!.toField)) (Fin.addCases x l)) at mapped
  rw [mapped, pointWeight_split vars 6 offset point valid.1 valid.2.1 valid.2.2]
  rw [← congrFun (pointBasisWindow_weight vars (vars+6) offset point window success) x,
    ← congrFun (pointBasisLanes_weight vars offset point) l]
  have expanded := basis_mapped_product stages
    (window.expand[LeanVmSecurity.Pcs.cubeIndex vars x])
    (pointBasisLanes vars offset point)[(LeanVmSecurity.Pcs.cubeIndex 6 l).val]!
  simpa only [applyCoordinates_refines, binary64Map, wordMap_refines, mul_toField,
    arrayTable, stages] using expanded

section MatrixCells
variable {count : Nat} (vars : Nat) (stack : ByteArray)
  (windows : Vector (BasisWindow (2^vars)) count) (pointLanes : Vector (Array Scalar) count)
  (ringWindow : BasisWindow (2^vars)) (ringHigh : Array Scalar) (prepared : Setup)

/-- Point lane coefficients retain their exact shared batching scale. -/
theorem combineOpeningBasis_point_coefficient (t : Fin count) (l : Whir.Cube 6) :
    laneMatrix 6 (count+192)
      (combineOpeningBasis vars stack windows pointLanes ringWindow ringHigh prepared).coefficients
      (Fin.castAdd 192 t) l =
      prepared.scales[t.val+1]!.toField * arrayTable 6 pointLanes[t] l := by
  simp only [combineOpeningBasis, openingBasisCells]
  have cell := laneMatrix_initial_cells (count+192) (openingBasisCell pointLanes ringHigh prepared) (Fin.castAdd 192 t) l
  rw [cell]
  simp only [openingBasisCell, Fin.addCases_left, mul_toField, arrayTable]

/-- Ring lane coefficients retain the mapped physical coordinate basis. -/
theorem combineOpeningBasis_ring_coefficient (bit : Fin 192) (l : Whir.Cube 6) :
    laneMatrix 6 (count+192)
      (combineOpeningBasis vars stack windows pointLanes ringWindow ringHigh prepared).coefficients
      (Fin.natAdd count bit) l =
      prepared.scales[0]!.toField *
        (applyCoordinates prepared.coordinates (mul (coordinateBasis bit)
          ringHigh[(LeanVmSecurity.Pcs.cubeIndex 6 l).val]!)).toField := by
  simp only [combineOpeningBasis, openingBasisCells]
  have cell := laneMatrix_initial_cells (count+192) (openingBasisCell pointLanes ringHigh prepared) (Fin.natAdd count bit) l
  rw [cell]
  simp only [openingBasisCell, Fin.addCases_right, mul_toField]

/-- Point columns retain only their checked physical low windows. -/
theorem combineOpeningBasis_point_column (t : Fin count) (x : Whir.Cube vars) :
    columnKernels (combineOpeningBasis vars stack windows pointLanes ringWindow ringHigh prepared).columns
      (Fin.castAdd 192 t) x = windows[t].expand[LeanVmSecurity.Pcs.cubeIndex vars x].toField := by
  change (((windows.map BasisColumn.point ++ Vector.ofFn
    (fun bit : Fin 192 => BasisColumn.binary ringWindow.expand bit)) :
      Vector (BasisColumn (2^vars)) (count+192))[t.val]).expand[LeanVmSecurity.Pcs.cubeIndex vars x].toField = _
  simp only [Vector.getElem_append_left t.isLt, Vector.getElem_map, BasisColumn.expand]
  rfl

/-- Ring columns select precisely one binary coordinate of the shared low tensor. -/
theorem combineOpeningBasis_ring_column (bit : Fin 192) (x : Whir.Cube vars) :
    columnKernels (combineOpeningBasis vars stack windows pointLanes ringWindow ringHigh prepared).columns
      (Fin.natAdd count bit) x =
      if packedBit (mapLimb ringWindow.expand[LeanVmSecurity.Pcs.cubeIndex vars x]
        ⟨bit.val/64, by omega⟩).val ⟨bit.val%64, by omega⟩ then 1 else 0 := by
  change (((windows.map BasisColumn.point ++ Vector.ofFn
    (fun bit : Fin 192 => BasisColumn.binary ringWindow.expand bit)) :
      Vector (BasisColumn (2^vars)) (count+192))[count+bit.val]).expand[LeanVmSecurity.Pcs.cubeIndex vars x].toField = _
  rw [Vector.getElem_append_right _ (by omega)]
  simp only [Nat.add_sub_cancel_left, Vector.getElem_ofFn, BasisColumn.expand, Fin.getElem_fin]
  split_ifs
  · exact map_one WordExt3.ringEquiv
  · exact map_zero WordExt3.ringEquiv

end MatrixCells

/-- Ordered natural-index sums are the same finite claim family used by the Basis matrices. -/
private theorem list_range_sum_fin (count : Nat) (f : Nat → E) :
    ((List.range count).map f).sum = ∑ i : Fin count, f i.val := by
  induction count with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Fin.sum_univ_zero]
  | succ count ih => rw [List.sum_range_succ, Fin.sum_univ_castSucc, ih]; rfl

/-- Checked production point and ring factors reconstruct the exact combined scattered weight. -/
theorem combineOpeningBasis_factorization (vars : Nat) (stack : ByteArray) (points : Array PointClaim)
    (ringPoint : Array Scalar) (offset : Nat) (maps : Vector Scalar 6) (scales : Array Scalar)
    (windows : Vector (BasisWindow (2^vars)) points.size) (ringWindow : BasisWindow (2^vars))
    (pointSuccess : ∀ i : Fin points.size,
      pointBasisWindow vars (vars+6) points[i.val]!.offset points[i.val]!.point = .ok windows[i])
    (ringSuccess : pointBasisWindow vars (vars+6) offset ringPoint = .ok ringWindow) :
    let prepared : Setup := ⟨coordinateWeights maps, scales⟩
    let basis := combineOpeningBasis vars stack windows
      (points.toVector.map fun claim => pointBasisLanes vars claim.offset claim.point)
      ringWindow (pointBasisLanes vars offset ringPoint) prepared
    blockedTable 6 vars (buildWeight (vars+6) points ringPoint offset prepared) =
      basisWeight (laneMatrix 6 basis.terms basis.coefficients) (columnKernels basis.columns) := by
  dsimp only
  funext u
  obtain ⟨⟨l, x⟩, rfl⟩ := (Whir.splitCubeEquiv 6 vars).symm.surjective u
  simp only [Whir.splitCubeEquiv, Equiv.coe_fn_symm_mk]
  rw [blockedTable_physical, buildWeight_arrayTable, mapped_equality]
  change scales[0]!.toField * ringWeight (vars+6) ringPoint offset maps (Fin.addCases x l) +
    ((List.range points.size).map fun i => scales[i+1]!.toField * pointWeight (vars+6) points[i]! (Fin.addCases x l)).sum = _
  rw [ringBasis_factors vars offset ringPoint maps ringWindow ringSuccess,
    list_range_sum_fin]
  simp only [basisWeight, Fin.addCases_left, Fin.addCases_right]
  let basis := combineOpeningBasis vars stack windows
    (points.toVector.map fun claim => pointBasisLanes vars claim.offset claim.point)
    ringWindow (pointBasisLanes vars offset ringPoint) (⟨coordinateWeights maps, scales⟩ : Setup)
  change _ = ∑ t : Fin (points.size+192),
    laneMatrix 6 (points.size+192) basis.coefficients t l * columnKernels basis.columns t x
  rw [Fin.sum_univ_add]
  simp only [basis, combineOpeningBasis_point_coefficient, combineOpeningBasis_ring_coefficient,
    combineOpeningBasis_point_column, combineOpeningBasis_ring_column]
  rw [add_comm]
  apply congrArg₂ (fun a b : E => a+b)
  · apply Finset.sum_congr rfl
    intro i _
    rw [pointWeight, ← pointBasis_factors vars points[i.val]!.offset points[i.val]!.point
      windows[i] (pointSuccess i) x l]
    simp only [Fin.getElem_fin, Vector.getElem_map, Array.toVector, Vector.getElem_mk,
      getElem!_pos points i.val i.isLt]
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro bit _
    ring

end LeanVmSecurity.Prover.PcsNative
