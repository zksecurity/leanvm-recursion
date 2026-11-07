/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsBasisFactors

/-! Complete production preparation invariants for the factored lane driver. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus CompStark.Pcs
attribute [local irreducible] WordExt3.toField Word.toField

/-- The exact matrix, witness and weight invariants consumed by projected lane execution. -/
structure OpeningBasis.Ready {vars : Nat} (basis : OpeningBasis vars) (stack : ByteArray)
    (weight : Array Scalar) : Prop where
  /-- At least one retained point or ring column. -/
  positive : 0 < basis.terms
  /-- One coefficient row per initial lane. -/
  coefficients_size : basis.coefficients.size = 2^6*basis.terms
  /-- One projection row per initial lane. -/
  projections_size : basis.projections.size = 2^6*basis.terms
  /-- The complete zero-padded physical witness shape. -/
  table_size : basis.table.size = 2^(6+vars)
  /-- The complete initial physical weight shape. -/
  weight_size : weight.size = 2^(6+vars)
  /-- The retained witness is the actual committed stack in lane-major order. -/
  witness : basis.table = Array.ofFn (fun i : Fin (2^(6+vars)) =>
    if i.val < stack.size/8 then base ⟨Commit.readWord stack (8*i.val)⟩ else zero)
  /-- Small witness projections use the retained shared columns. -/
  projection : laneMatrix 6 basis.terms basis.projections =
    basisProjection (blockedTable 6 vars basis.table) (columnKernels basis.columns)
  /-- Small lane coefficients reconstruct the exact combined initial weight. -/
  factorization : blockedTable 6 vars weight =
    basisWeight (laneMatrix 6 basis.terms basis.coefficients) (columnKernels basis.columns)

/-- Pure matrix assembly retains the actual padded committed words. -/
theorem combineOpeningBasis_witness {count : Nat} (vars : Nat) (stack : ByteArray)
    (windows : Vector (BasisWindow (2^vars)) count) (pointLanes : Vector (Array Scalar) count)
    (ringWindow : BasisWindow (2^vars)) (ringHigh : Array Scalar) (prepared : Setup) :
    (combineOpeningBasis vars stack windows pointLanes ringWindow ringHigh prepared).table =
      Array.ofFn (fun i : Fin (2^(6+vars)) =>
        if i.val < stack.size/8 then base ⟨Commit.readWord stack (8*i.val)⟩ else zero) := by
  apply Array.ext (by simp only [combineOpeningBasis, Vector.size_toArray, Array.size_ofFn, pow_add]; rfl)
  intro i hi hj
  simp only [combineOpeningBasis, Vector.getElem_toArray, Vector.getElem_map,
    Vector.getElem_ofFn, Array.getElem_ofFn]
  split <;> rfl

/-- Successful checked point and ring preparation discharges every initial matrix invariant. -/
theorem combineOpeningBasis_ready (vars : Nat) (stack : ByteArray) (points : Array PointClaim)
    (ringPoint : Array Scalar) (offset : Nat) (maps : Vector Scalar 6) (scales : Array Scalar)
    (windows : Vector (BasisWindow (2^vars)) points.size) (ringWindow : BasisWindow (2^vars))
    (pointSuccess : ∀ i : Fin points.size,
      pointBasisWindow vars (vars+6) points[i.val]!.offset points[i.val]!.point = .ok windows[i])
    (ringSuccess : pointBasisWindow vars (vars+6) offset ringPoint = .ok ringWindow) :
    let prepared : Setup := ⟨coordinateWeights maps, scales⟩
    let basis := combineOpeningBasis vars stack windows
      (points.toVector.map fun claim => pointBasisLanes vars claim.offset claim.point)
      ringWindow (pointBasisLanes vars offset ringPoint) prepared
    basis.Ready stack (buildWeight (vars+6) points ringPoint offset prepared) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, combineOpeningBasis_witness .., ?_, ?_⟩
  · change 0 < points.size+192
    omega
  · simp only [combineOpeningBasis, Vector.size_toArray]
    rfl
  · simp only [combineOpeningBasis, Vector.size_toArray]
    rfl
  · simp only [combineOpeningBasis, Vector.size_toArray, pow_add]
    rfl
  · rw [buildWeight_size, Nat.add_comm vars 6]
  · simp only [combineOpeningBasis]
    exact projectColumns_projection 6 vars (points.size+192) _ _
  · exact combineOpeningBasis_factorization vars stack points ringPoint offset maps scales
      windows ringWindow pointSuccess ringSuccess

/-- Every successful production preparation certifies the complete factored Basis. -/
theorem prepareOpeningBasis_ready (logN : Nat) (large : 6 ≤ logN) (stack : ByteArray)
    (points : Array PointClaim) (ringPoint : Array Scalar) (offset : Nat)
    (maps : Vector Scalar 6) (scales : Array Scalar) (basis : OpeningBasis (logN-6))
    (success : prepareOpeningBasis logN stack points ringPoint offset
      ⟨coordinateWeights maps, scales⟩ = .ok basis) :
    basis.Ready stack (buildWeight logN points ringPoint offset ⟨coordinateWeights maps, scales⟩) := by
  unfold prepareOpeningBasis at success
  dsimp only at success
  cases windowsResult : points.toVector.mapM
      (fun claim => pointBasisWindow (logN-6) logN claim.offset claim.point) with
  | error e => simp only [windowsResult, bind, Except.bind, reduceCtorEq] at success
  | ok windows =>
    cases ringResult : pointBasisWindow (logN-6) logN offset ringPoint with
    | error e => simp only [windowsResult, ringResult, bind, Except.bind, reduceCtorEq] at success
    | ok ringWindow =>
      simp only [windowsResult, ringResult, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at success
      subst basis
      have pointSuccess (i : Fin points.size) :
          pointBasisWindow (logN-6) ((logN-6)+6) points[i.val]!.offset points[i.val]!.point = .ok windows[i] := by
        have entry := vector_mapM_get
          (fun claim => pointBasisWindow (logN-6) logN claim.offset claim.point)
          points.toVector windows windowsResult i
        simpa only [Nat.sub_add_cancel large, Fin.getElem_fin, Array.toVector,
          Vector.getElem_mk, getElem!_pos points i.val i.isLt] using entry
      have ready := combineOpeningBasis_ready (logN-6) stack points ringPoint offset maps scales
        windows ringWindow pointSuccess (by simpa only [Nat.sub_add_cancel large] using ringResult)
      simpa only [Nat.sub_add_cancel large] using ready

/-- Production preparation and projected execution equal the exact complete dense lane block. -/
theorem preparedLaneRounds_eq (logN : Nat) (large : 6 ≤ logN) (stack : ByteArray)
    (points : Array PointClaim) (ringPoint : Array Scalar) (offset : Nat)
    (maps : Vector Scalar 6) (scales : Array Scalar) (writer : Keccak.Writer)
    (basis : OpeningBasis (logN-6))
    (success : prepareOpeningBasis logN stack points ringPoint offset
      ⟨coordinateWeights maps, scales⟩ = .ok basis) :
    factoredLaneRounds basis writer = laneRounds logN stack
      (buildWeight logN points ringPoint offset ⟨coordinateWeights maps, scales⟩) writer := by
  have ready := prepareOpeningBasis_ready logN large stack points ringPoint offset maps scales basis success
  rw [factoredLaneRounds_refines basis _ writer ready.positive ready.coefficients_size
    ready.projections_size ready.table_size ready.weight_size ready.projection ready.factorization]
  rw [laneRounds, ready.witness]
  have dimension : 6+(logN-6) = logN := by omega
  rw [dimension]
  rfl

/-- Production setup retains precisely the six sampled coordinate-map images. -/
theorem setup_coordinates (count : Nat) (writer : Keccak.Writer) :
    (setup count writer).1.coordinates = coordinateWeights
      (Vector.ofFn fun i => (writer.sampleMany 6).1[i.val]!) := by
  unfold setup
  cases writer.sampleMany 6 with
  | mk maps next =>
    cases next.sample
    rfl

/-- Production setup discharges the map shape needed by projected lane refinement. -/
theorem preparedLaneRounds_setup (logN : Nat) (large : 6 ≤ logN) (stack : ByteArray)
    (points : Array PointClaim) (ringPoint : Array Scalar) (offset : Nat) (writer : Keccak.Writer)
    (basis : OpeningBasis (logN-6))
    (success : prepareOpeningBasis logN stack points ringPoint offset
      (setup points.size writer).1 = .ok basis) :
    factoredLaneRounds basis (setup points.size writer).2 = laneRounds logN stack
      (buildWeight logN points ringPoint offset (setup points.size writer).1)
      (setup points.size writer).2 := by
  have eta (prepared : Setup) : prepared = ⟨prepared.coordinates, prepared.scales⟩ := by
    cases prepared
    rfl
  have shape : (setup points.size writer).1 =
      ⟨coordinateWeights (Vector.ofFn fun i => (writer.sampleMany 6).1[i.val]!),
        (setup points.size writer).1.scales⟩ := by
    rw [eta ((setup points.size writer).1)]
    rw [setup_coordinates]
  rw [shape] at success ⊢
  exact preparedLaneRounds_eq logN large stack points ringPoint offset _ _ _ basis success

end LeanVmSecurity.Prover.PcsNative
