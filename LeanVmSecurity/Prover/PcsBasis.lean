/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Commitment
public import LeanVmSecurity.Prover.Bus.Table
public import LeanVmSecurity.Prover.Bus.Honest
public import LeanVmSecurity.Prover.Keccak.Native
public import CompStark.Pcs.BasisColumnPrepared
public import CompStark.Pcs.DirectSums
public import CompStark.Pcs.Projected
public import CompStark.Pcs.MixedDot

/-! Factored point and ring weights and projected production lane sumchecks. -/
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field LeanVmSecurity.Protocol BF64 Bus

/-- One physical point opening of a contiguous aligned stack range. -/
structure PointClaim where
  /-- First committed word of the range. -/
  offset : Nat
  /-- Low-first local evaluation coordinates. -/
  point : Array Scalar
  /-- Claimed extension evaluation. -/
  value : Scalar
  deriving Inhabited


/-- Prepared common map and disjoint point/ring batching powers. -/
structure Setup where
  /-- Images of every binary coordinate under the sampled map. -/
  coordinates : Vector Scalar 192
  /-- Ring first, then point claims, powers of one sampled scalar. -/
  scales : Array Scalar


/-- Lift a local point with the fixed high-bit selector of its aligned physical interval. -/
def liftPoint (logN offset : Nat) (point : Array Scalar) : Vector Scalar logN :=
  Vector.ofFn fun i => if i.val < point.size then point[i.val]!
    else if (offset / 2^point.size).testBit (i.val-point.size) then one else zero


/-- Adjacent or blocked quadratic coefficients, with zero padding outside the array. -/
def round (table weight : Array Scalar) (width : Nat) : Array Scalar :=
  let rows := table.size / (2*width)
  (CompStark.Pcs.roundCoefficients rows width
    (Vector.ofFn fun i => table[i.val]!) (Vector.ofFn fun i => weight[i.val]!)).toArray

/-- Author both lane coefficients directly from retained arrays in one scalar traversal. -/
def roundScalar (table weight : Array Scalar) (width : Nat) : Array Scalar :=
  let rows := table.size/(2*width)
  (CompStark.Pcs.roundCoefficientsWith rows width
    (fun i => table[i.val]!) (fun i => weight[i.val]!)).toArray

/-- Fused array messages preserve zero padding and both reference coefficients. -/
@[csimp] theorem round_code : round = roundScalar := by
  funext table weight width
  simp only [round, roundScalar, CompStark.Pcs.roundCoefficientsWith_eq,
    CompStark.Pcs.roundCoefficients_code, CompStark.Pcs.roundCoefficientsDirect_code]

/-- Fold a complete pair table with one multiplier shared by both witness and weight. -/
def fold (table weight : Array Scalar) (width : Nat) (r : Scalar) : Array Scalar × Array Scalar :=
  let map := CompStark.Sumcheck.prepare r
  let rows := table.size / (2*width)
  ((CompStark.Sumcheck.fold map rows width (Vector.ofFn fun i => table[i.val]!)).toArray,
    (CompStark.Sumcheck.fold map rows width (Vector.ofFn fun i => weight[i.val]!)).toArray)

/-- Contract original lane rows once using shared prepared equality weights. -/
def materializeLanes (vars count : Nat) (table : Array Scalar) (rs : Vector Scalar count) : Array Scalar :=
  let weights : Vector Scalar (2^count) :=
    (equalityTable rs.toArray).toVector.cast (by rw [equalityTable_size, Vector.size_toArray])
  let maps := weights.map CompStark.Sumcheck.prepare
  (Vector.ofFn fun x : Fin (2^vars) => CompStark.Pcs.sumExt (2^count) fun lane =>
    maps[lane].mul table[lane.val*2^vars+x.val]!).toArray

/-- The residual witness, reconstructed weight and adjacent message after lane challenges. -/
def finishBasis (vars terms : Nat) (table : Array Scalar)
    (lift : Vector Scalar terms → Vector Scalar (2^vars))
    (a : Vector Scalar terms) (rs : Vector Scalar 6) : Array Scalar × Array Scalar × Array Scalar :=
  let survivor := materializeLanes vars 6 table rs
  let weight := (lift a).toArray
  (survivor, weight, round survivor weight 1)

/-- Shared columns and their two small matrices for the six initial lane rounds. -/
structure OpeningBasis (vars : Nat) where
  /-- Shared point-window and binary-coordinate term count. -/
  terms : Nat
  /-- Retained compact column factors. -/
  columns : Vector (CompStark.Pcs.BasisColumn (2^vars)) terms
  /-- Lane coefficients in lane-major term order. -/
  coefficients : Array Scalar
  /-- Base witness projections in the same order. -/
  projections : Array Scalar
  /-- Original zero-padded witness before its lane restrictions. -/
  table : Array Scalar
  /-- Every initial witness has sixty-four complete lane rows. -/
  table_size : table.size = 2^(6+vars)
  /-- Reconstruct the final shared weight from one row of lane coefficients. -/
  lift : Vector Scalar terms → Vector Scalar (2^vars)
  /-- The specialized reconstruction preserves every complete compact-column lift. -/
  lift_eq : ∀ a, lift a = CompStark.Pcs.liftColumns (2^vars) terms a columns
  /-- Joint survivor, weight and residual-message construction. -/
  finish : Vector Scalar terms → Vector Scalar 6 → Array Scalar × Array Scalar × Array Scalar
  /-- The fused finisher retains every output coordinate and message coefficient. -/
  finish_eq : ∀ a rs, finish a rs = finishBasis vars terms table lift a rs

/-- Retain a point's occupied low interval and reject unsupported physical placements. -/
def pointBasisWindow (vars logN offset : Nat) (point : Array Scalar) :
    Except String (CompStark.Pcs.BasisWindow (2^vars)) := do
  if point.size ≤ logN ∧ 2^point.size ∣ offset ∧ offset+2^point.size ≤ 2^logN then
    let values := equalityTable (point.extract 0 vars)
    let start := offset%2^vars
    if fits : start+values.size ≤ 2^vars then
      return ⟨start, values.size, values.toVector, fits⟩
    else throw "point window crosses a lane boundary"
  else throw "point claim requires an aligned physical stack interval"

/-- The complete sixty-four-entry lane selector above a point's low-column prefix. -/
def pointBasisLanes (vars offset : Nat) (point : Array Scalar) : Array Scalar :=
  equalityTable (liftPoint 6 (offset/2^vars) (point.extract vars point.size)).toArray

/-- One scaled point or mapped ring coefficient of the small lane matrix. -/
def openingBasisCell {count : Nat} (pointLanes : Vector (Array Scalar) count)
    (ringHigh : Array Scalar) (prepared : Setup) (lane : Fin 64) (term : Fin (count+192)) : Scalar :=
  Fin.addCases
    (fun t : Fin count => mul prepared.scales[t.val+1]! pointLanes[t][lane.val]!)
    (fun bit : Fin 192 => mul prepared.scales[0]!
      (CompStark.Pcs.applyCoordinates prepared.coordinates
        (mul (CompStark.Pcs.coordinateBasis bit) ringHigh[lane.val]!))) term

/-- Build the complete lane-major coefficient matrix. -/
def openingBasisCells {count : Nat} (pointLanes : Vector (Array Scalar) count)
    (ringHigh : Array Scalar) (prepared : Setup) : Vector Scalar (64*(count+192)) :=
  Vector.ofFn fun i => openingBasisCell pointLanes ringHigh prepared i.divNat i.modNat

/-- Share the sampled binary-linear map across all ring coefficient cells. -/
def openingBasisCellsPrepared {count : Nat} (pointLanes : Vector (Array Scalar) count)
    (ringHigh : Array Scalar) (prepared : Setup) : Vector Scalar (64*(count+192)) :=
  let maps := CompStark.Pcs.prepareCoordinates prepared.coordinates
  Vector.ofFn fun i => Fin.addCases
    (fun t : Fin count => mul prepared.scales[t.val+1]! pointLanes[t][i.divNat.val]!)
    (fun bit : Fin 192 => mul prepared.scales[0]!
      (CompStark.Pcs.applyCoordinateBytes maps
        (mul (CompStark.Pcs.coordinateBasis bit) ringHigh[i.divNat.val]!))) i.modNat

/-- Byte images retain every sampled point/ring coefficient of the small matrix. -/
@[csimp] theorem openingBasisCells_code : @openingBasisCells = @openingBasisCellsPrepared := by
  funext count pointLanes ringHigh prepared
  simp only [openingBasisCells, openingBasisCellsPrepared, openingBasisCell,
    CompStark.Pcs.applyCoordinateBytes_eq]

/-- Assemble compact factors and their two matrices from checked physical selectors. -/
def combineOpeningBasis {count : Nat} (vars : Nat) (stack : ByteArray)
    (windows : Vector (CompStark.Pcs.BasisWindow (2^vars)) count)
    (pointLanes : Vector (Array Scalar) count) (ringWindow : CompStark.Pcs.BasisWindow (2^vars))
    (ringHigh : Array Scalar) (prepared : Setup) : OpeningBasis vars :=
  let ringLow := ringWindow.expand
  let columns := windows.map CompStark.Pcs.BasisColumn.point ++
    Vector.ofFn (fun bit : Fin 192 => CompStark.Pcs.BasisColumn.binary ringLow bit)
  let terms := count+192
  let coefficients := openingBasisCells pointLanes ringHigh prepared
  let words : Vector Word (64*2^vars) := Vector.ofFn fun i =>
    if i.val < stack.size/8 then ⟨Commit.readWord stack (8*i.val)⟩ else ⟨0⟩
  let projections := CompStark.Pcs.projectColumns 64 (2^vars) terms words columns
  ⟨terms, columns, coefficients.toArray, projections.toArray, (words.map base).toArray,
    by simp only [Vector.size_toArray, pow_add]; rfl,
    CompStark.Pcs.liftPointBinary (2^vars) count windows ringLow,
    CompStark.Pcs.liftPointBinary_eq (2^vars) count windows ringLow,
    finishBasis vars terms (words.map base).toArray
      (CompStark.Pcs.liftPointBinary (2^vars) count windows ringLow), fun _ _ => rfl⟩

/-- Assemble the compact Basis with retained byte plans and joint ring-coordinate projection. -/
def combineOpeningBasisProjected {count : Nat} (vars : Nat) (stack : ByteArray)
    (windows : Vector (CompStark.Pcs.BasisWindow (2^vars)) count)
    (pointLanes : Vector (Array Scalar) count) (ringWindow : CompStark.Pcs.BasisWindow (2^vars))
    (ringHigh : Array Scalar) (prepared : Setup) : OpeningBasis vars :=
  let ringLow := ringWindow.expand
  let columns := windows.map CompStark.Pcs.BasisColumn.point ++
    Vector.ofFn (fun bit : Fin 192 => CompStark.Pcs.BasisColumn.binary ringLow bit)
  let terms := count+192
  let coefficients := openingBasisCells pointLanes ringHigh prepared
  let words : Vector Word (64*2^vars) := Vector.ofFn fun i =>
    if i.val < stack.size/8 then ⟨Commit.readWord stack (8*i.val)⟩ else ⟨0⟩
  let projections := CompStark.Pcs.projectPointBinary 64 (2^vars) count words windows ringLow
  ⟨terms, columns, coefficients.toArray, projections.toArray, (words.map base).toArray,
    by simp only [Vector.size_toArray, pow_add]; rfl,
    CompStark.Pcs.liftPointBinary (2^vars) count windows ringLow,
    CompStark.Pcs.liftPointBinary_eq (2^vars) count windows ringLow,
    finishBasis vars terms (words.map base).toArray
      (CompStark.Pcs.liftPointBinary (2^vars) count windows ringLow), fun _ _ => rfl⟩

/-- Shared byte projection preserves every Basis factor, matrix and reconstruction. -/
@[csimp] theorem combineOpeningBasis_code :
    @combineOpeningBasis = @combineOpeningBasisProjected := by
  funext count vars stack windows pointLanes ringWindow ringHigh prepared
  simp only [combineOpeningBasis, combineOpeningBasisProjected, CompStark.Pcs.projectPointBinary_eq]

/-- Build point windows and ring-coordinate columns, and project the actual committed stack. -/
def prepareOpeningBasis (logN : Nat) (stack : ByteArray) (points : Array PointClaim)
    (ringPoint : Array Scalar) (offset : Nat) (prepared : Setup) :
    Except String (OpeningBasis (logN-6)) := do
  let vars := logN-6
  let windows ← points.toVector.mapM fun claim => pointBasisWindow vars logN claim.offset claim.point
  let pointLanes := points.toVector.map fun claim => pointBasisLanes vars claim.offset claim.point
  let ringWindow ← pointBasisWindow vars logN offset ringPoint
  return combineOpeningBasis vars stack windows pointLanes ringWindow
    (pointBasisLanes vars offset ringPoint) prepared

/-- Restrict one complete row-major matrix with a single prepared challenge. -/
def foldMatrix (width : Nat) (values : Array Scalar) (r : Scalar) : Array Scalar :=
  (CompStark.Sumcheck.fold (CompStark.Sumcheck.prepare r) (values.size/(2*width)) width
    (Vector.ofFn fun i => values[i.val]!)).toArray

/-- Restrict a lane matrix directly, retaining the input arrays through the product loop. -/
def foldMatrixScalar (width : Nat) (values : Array Scalar) (r : Scalar) : Array Scalar :=
  let rows := values.size/(2*width)
  let map := CompStark.Sumcheck.prepare r
  (Vector.ofFn fun i : Fin (rows*width) =>
    let lo := 2*(i.val/width)*width+i.val%width
    let hi := (2*(i.val/width)+1)*width+i.val%width
    map.interpolate values[lo]! values[hi]!).toArray

/-- Direct matrix restriction preserves every affine output coordinate. -/
@[csimp] theorem foldMatrix_code : foldMatrix = foldMatrixScalar := by
  funext width values r
  simp only [foldMatrix, foldMatrixScalar, CompStark.Sumcheck.fold, Vector.getElem_ofFn]

/-- Run projected lane rounds and lift the retained column factors exactly once at their boundary. -/
def basisAdvance {vars terms : Nat} (columns : Vector (CompStark.Pcs.BasisColumn (2^vars)) terms)
    (count : Nat) (coefficients projections table : Array Scalar) (writer : Keccak.Writer) :
    Array Scalar × Array Scalar × Keccak.Writer :=
  match count with
  | 0 =>
      let weight := (CompStark.Pcs.liftColumns (2^vars) terms
        (Vector.ofFn fun i => coefficients[i.val]!) columns).toArray
      (table, weight, writer)
  | count+1 =>
      let (r, writer) := writer.sample
      let coefficients := foldMatrix terms coefficients r
      let projections := foldMatrix terms projections r
      let table := foldMatrix (2^vars) table r
      let writer := if count = 0 then writer else writer.writeAll (round projections coefficients terms)
      basisAdvance columns count coefficients projections table writer
termination_by structural count

/-- The actual six projected lane messages followed by the residual scalar introduction. -/
def factoredLaneRounds {vars : Nat} (basis : OpeningBasis vars) (writer : Keccak.Writer) :
    Array Scalar × Array Scalar × Keccak.Writer :=
  let result := basisAdvance basis.columns 6 basis.coefficients basis.projections basis.table
    (writer.writeAll (round basis.projections basis.coefficients basis.terms))
  (result.1, result.2.1, result.2.2.writeAll (round result.1 result.2.1 1))

/-- Advance projected lane rounds with a certified shared-column reconstruction. -/
def basisAdvanceLift {vars terms : Nat} (lift : Vector Scalar terms → Vector Scalar (2^vars))
    (count : Nat) (coefficients projections table : Array Scalar) (writer : Keccak.Writer) :
    Array Scalar × Array Scalar × Keccak.Writer :=
  match count with
  | 0 =>
      let weight := (lift (Vector.ofFn fun i => coefficients[i.val]!)).toArray
      (table, weight, writer)
  | count+1 =>
      let (r, writer) := writer.sample
      let coefficients := foldMatrix terms coefficients r
      let projections := foldMatrix terms projections r
      let table := foldMatrix (2^vars) table r
      let writer := if count = 0 then writer else writer.writeAll (round projections coefficients terms)
      basisAdvanceLift lift count coefficients projections table writer
termination_by structural count

/-- Certified reconstruction retains every lane-round message and both residual tables. -/
theorem basisAdvanceLift_eq {vars terms : Nat}
    (columns : Vector (CompStark.Pcs.BasisColumn (2^vars)) terms)
    (lift : Vector Scalar terms → Vector Scalar (2^vars))
    (correct : ∀ a, lift a = CompStark.Pcs.liftColumns (2^vars) terms a columns)
    (count : Nat) (coefficients projections table : Array Scalar) (writer : Keccak.Writer) :
    basisAdvanceLift lift count coefficients projections table writer =
      basisAdvance columns count coefficients projections table writer := by
  induction count generalizing coefficients projections table writer with
  | zero => simp only [basisAdvanceLift, basisAdvance, correct]
  | succ count ih =>
    simp only [basisAdvanceLift, basisAdvance]
    exact ih _ _ _ _

/-- Run the six lane rounds with one shared binary tensor at the residual boundary. -/
def factoredLaneRoundsLift {vars : Nat} (basis : OpeningBasis vars) (writer : Keccak.Writer) :
    Array Scalar × Array Scalar × Keccak.Writer :=
  let result := basisAdvanceLift basis.lift 6 basis.coefficients basis.projections basis.table
    (writer.writeAll (round basis.projections basis.coefficients basis.terms))
  (result.1, result.2.1, result.2.2.writeAll (round result.1 result.2.1 1))

/-- Native lane rounds share their binary tensor while preserving the complete reference result. -/
@[csimp] theorem factoredLaneRounds_code : @factoredLaneRounds = @factoredLaneRoundsLift := by
  funext vars basis writer
  simp only [factoredLaneRounds, factoredLaneRoundsLift,
    basisAdvanceLift_eq basis.columns basis.lift basis.lift_eq]

end LeanVmSecurity.Prover.PcsNative
