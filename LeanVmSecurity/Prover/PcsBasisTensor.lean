/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Commit.WordRead
public import LeanVmSecurity.Prover.PcsBasisWordLanes
public import CompStark.Pcs.WindowBitFold
public import CompStark.Pcs.WindowScatter
public import CompStark.Pcs.FusedTensor
public import CompStark.Pcs.TensorRing

/-! Low/high point-pattern sharing for the production projected Basis. -/
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus CompStark.Pcs
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
attribute [local irreducible] WordExt3.toField Word.toField

/-- Retain a successful checked value with its equality certificate. -/
def retainSuccess {ε α : Type} (result : Except ε α) : Except ε {a // result = .ok a} :=
  match result with
  | .error e => .error e
  | .ok a => .ok ⟨a,rfl⟩

/-- Erasing the success certificate preserves every subsequent computation. -/
theorem retainSuccess_bind {ε α β : Type} (result : Except ε α) (k : α → Except ε β) :
    (retainSuccess result).bind (fun checked => k checked.val) = result.bind k := by
  cases result <;> rfl

/-- The compact low window of an aligned physical claim. -/
def lowPattern (vars offset : Nat) (point : Array Scalar) (aligned : 2^point.size ∣ offset) :
    BasisWindow (2^vars) :=
  ⟨offset%2^vars, (equalityTable (point.extract 0 vars)).size,
    (equalityTable (point.extract 0 vars)).toVector, by
      rw [equalityTable_size, Array.size_extract, Nat.sub_zero]
      exact pointLow_fits vars offset point.size aligned⟩

/-- The aligned low pattern is exactly the checked point-window value. -/
theorem lowPattern_checked (vars n offset : Nat) (point : Array Scalar)
    (valid : point.size ≤ n ∧ 2^point.size ∣ offset ∧ offset+2^point.size ≤ 2^n) :
    pointBasisWindow vars n offset point = .ok (lowPattern vars offset point valid.2.1) := by
  have fits : offset%2^vars+(equalityTable (point.extract 0 vars)).size ≤ 2^vars := by
    rw [equalityTable_size, Array.size_extract, Nat.sub_zero]
    exact pointLow_fits vars offset point.size valid.2.1
  simp only [pointBasisWindow, valid, fits, and_self, ite_true, dite_true, pure, Except.pure,
    lowPattern]

/-- Complete equality weights of a claim's high block selector. -/
def highPattern (low high offset : Nat) (point : Array Scalar) : Vector Scalar (2^high) :=
  (equalityTable (liftPoint high (offset/2^low) (point.extract low point.size)).toArray).toVector.cast
    (by rw [equalityTable_size, Vector.size_toArray])

/-- Checked occupied windows agree with the absolute lifted physical selector. -/
theorem pointBasisWindow_actual (vars n offset : Nat) (point : Array Scalar)
    (window : BasisWindow (2^vars)) (success : pointBasisWindow vars n offset point = .ok window) :
    (fun u => window.expand[LeanVmSecurity.Pcs.cubeIndex vars u].toField) =
      Whir.eqWeight (fun i => (liftPoint vars offset point)[i.val].toField) := by
  rw [pointBasisWindow_weight vars n offset point window success]
  congr 1
  funext i
  exact congrArg WordExt3.toField (liftPoint_low vars 0 offset point i).symm

/-- Splitting a physical point selector factors its exact compact column. -/
theorem pointBasisWindow_tensor (low high n offset : Nat) (point : Array Scalar)
    (full : BasisWindow (2^(low+high))) (window : BasisWindow (2^low))
    (fullSuccess : pointBasisWindow (low+high) n offset point = .ok full)
    (lowSuccess : pointBasisWindow low n offset point = .ok window)
    (h : Fin (2^high)) (x : Fin (2^low)) :
    full.expand[(⟨h.val*2^low+x.val, by rw [pow_add]; have := h.isLt; have := x.isLt; nlinarith⟩ : Fin (2^(low+high)))].toField =
      (highPattern low high offset point)[h.val].toField * window.expand[x.val].toField := by
  let a := LeanVmSecurity.Pcs.cubeEquiv low x
  let b := LeanVmSecurity.Pcs.cubeEquiv high h
  have ai : LeanVmSecurity.Pcs.cubeIndex low a = x :=
    (LeanVmSecurity.Pcs.cubeEquiv low).symm_apply_apply x
  have bi : LeanVmSecurity.Pcs.cubeIndex high b = h :=
    (LeanVmSecurity.Pcs.cubeEquiv high).symm_apply_apply h
  have fullEq := congrFun (pointBasisWindow_actual (low+high) n offset point full fullSuccess)
    (Fin.addCases a b)
  have lowEq := congrFun (pointBasisWindow_actual low n offset point window lowSuccess) a
  simp only [cubeIndex_append, ai, bi] at fullEq
  simp only [ai] at lowEq
  have lowCoords : (fun i : Fin low =>
      (liftPoint (low+high) offset point)[(Fin.castAdd high i).val].toField) =
      (fun i => (liftPoint low offset point)[i.val].toField) := by
    funext i
    have value := (liftPoint_low low high offset point i).trans
      (liftPoint_low low 0 offset point i).symm
    convert congrArg WordExt3.toField value using 1
    rfl
  have highCoords : (fun i : Fin high =>
      (liftPoint (low+high) offset point)[(Fin.natAdd low i).val].toField) =
      (fun i => (liftPoint high (offset/2^low) (point.extract low point.size))[i.val].toField) := by
    funext i
    simpa only [Fin.getElem_fin] using congrArg WordExt3.toField (liftPoint_high low high offset point i)
  rw [Whir.eqWeight_add, lowCoords, highCoords, ← lowEq] at fullEq
  have highEq := congrFun (equality_arrayTable high
    (liftPoint high (offset/2^low) (point.extract low point.size)).toArray (Vector.size_toArray _)) b
  simp only [arrayTable, bi] at highEq
  have highValue : (highPattern low high offset point)[h.val].toField =
      Whir.eqWeight (fun i => (liftPoint high (offset/2^low) (point.extract low point.size))[i.val].toField) b := by
    unfold highPattern
    simp only [Vector.getElem_cast, Array.toVector, Vector.getElem_mk]
    rw [← getElem!_pos _ h.val (by rw [equalityTable_size, Vector.size_toArray]; exact h.isLt)]
    rw [highEq]
    congr 1
    funext i
    rw [getElem!_pos _ i.val (by simpa only [Vector.size_toArray, Nat.reducePow] using i.isLt)]
    rfl
  rw [highValue]
  have result := fullEq.trans (mul_comm _ _)
  simpa only [Protocol.Algebra.cubeIndex, Fin.getElem_fin, Nat.add_comm, Nat.mul_comm] using result

/-- A low/high split at any retained coordinate boundary factors the same physical column. -/
theorem pointBasisWindow_tensor_split (vars low high n offset : Nat) (dim : vars = low+high)
    (point : Array Scalar) (full : BasisWindow (2^vars)) (window : BasisWindow (2^low))
    (fullSuccess : pointBasisWindow vars n offset point = .ok full)
    (lowSuccess : pointBasisWindow low n offset point = .ok window)
    (h : Fin (2^high)) (x : Fin (2^low)) :
    full.expand[(⟨h.val*2^low+x.val, by
      have size : 2^vars = 2^low*2^high := by rw [dim, pow_add]
      have := h.isLt; have := x.isLt
      nlinarith⟩ : Fin (2^vars))].toField =
      (highPattern low high offset point)[h.val].toField * window.expand[x.val].toField := by
  subst vars
  exact pointBasisWindow_tensor low high n offset point full window fullSuccess lowSuccess h x

/-- Base witness materialization agrees with the general extension contraction. -/
theorem materializeBaseLanes_eq (vars : Nat) (words : Vector Word (64*2^vars))
    (rs : Vector Scalar 6) :
    materializeWordLanes vars 6 (words.map base) rs =
      materializeLanes vars 6 (words.map base).toArray rs := by
  have rep : (Vector.ofFn fun i : Fin (2^6*2^vars) => (words.map base).toArray[i.val]!) =
      words.map base := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn]
    rw [getElem!_pos _ i (by simpa only [Vector.size_toArray, Nat.reducePow] using hi)]
    rfl
  have same := materializeWordLanes_eq vars 6 (words.map base).toArray rs (by
    intro i
    rw [getElem!_pos _ i.val (by simpa only [Vector.size_toArray, Nat.reducePow] using i.isLt)]
    simp only [Vector.getElem_toArray, Vector.getElem_map]
    rfl)
  rwa [rep] at same

/-- Adjacent messages over complete generated vectors have no padded inputs. -/
theorem round_ofFn (rows : Nat) (f b : Fin (2*rows) → Scalar) :
    round (Vector.ofFn f).toArray (Vector.ofFn b).toArray 1 =
      (roundCoefficients rows 1 ((Vector.ofFn f).cast (by omega))
        ((Vector.ofFn b).cast (by omega))).toArray := by
  unfold round
  have rowsEq : (Vector.ofFn f).toArray.size/(2*1) = rows := by
    rw [Vector.size_toArray]; omega
  rw [rowsEq]
  dsimp only
  apply congrArg Vector.toArray
  congr 1 <;> apply Vector.ext <;> intro i hi <;>
    simp only [Vector.getElem_ofFn, Vector.getElem_cast]
  all_goals
    rw [getElem!_pos _ i (by simpa only [Vector.size_toArray, Nat.mul_one] using hi)]
    simp only [Vector.getElem_toArray, Vector.getElem_ofFn]

/-- Construct both survivor arrays and their residual message during one adjacent-pair visit. -/
def finishOpeningTensor (vars low high count : Nat) (shape : 2^vars = high*low)
    (words : Vector Word (64*2^vars)) (windows : Vector (BasisWindow low) count)
    (gamma : Vector (Vector Scalar high) count) (ring : Vector Scalar (2^vars))
    (a : Vector Scalar (count+192)) (rs : Vector Scalar 6) :
    Array Scalar × Array Scalar × Array Scalar :=
  match vars with
  | 0 => finishBasis 0 (count+192) (words.map base).toArray
      (liftTensorPointBinary _ low high count shape windows gamma ring) a rs
  | vars+1 =>
    let size : 2*2^vars = 2^(vars+1) := by rw [pow_succ]; omega
    let mixed := prepareMixedDot
      ((equalityTable rs.toArray).toVector.cast (by rw [equalityTable_size, Vector.size_toArray]; decide))
    let lifted := prepareTensorLift low high count windows gamma a
    let result := materializeTensorPairs 64 (2^(vars+1)) (2^vars) low high
      shape size words mixed lifted ring
    ((result.table.cast size).toArray, (result.weights.cast size).toArray, result.message.toArray)

/-- Fused final construction preserves every survivor, reconstructed weight and message byte. -/
theorem finishOpeningTensor_eq (vars low high count : Nat) (shape : 2^vars = high*low)
    (words : Vector Word (64*2^vars)) (windows : Vector (BasisWindow low) count)
    (gamma : Vector (Vector Scalar high) count) (ring : Vector Scalar (2^vars))
    (a : Vector Scalar (count+192)) (rs : Vector Scalar 6) :
    finishOpeningTensor vars low high count shape words windows gamma ring a rs =
      finishBasis vars (count+192) (words.map base).toArray
        (liftTensorPointBinary _ low high count shape windows gamma ring) a rs := by
  cases vars with
  | zero => rfl
  | succ vars =>
    let size : 2*2^vars = 2^(vars+1) := by rw [pow_succ]; omega
    let mixed : MixedDotPlan 64 := prepareMixedDot
      ((equalityTable rs.toArray).toVector.cast (by rw [equalityTable_size, Vector.size_toArray]; decide))
    let lifted := prepareTensorLift low high count windows gamma a
    let f := fun i : Fin (2*2^vars) =>
      dotMixedPlan mixed fun lane : Fin 64 => words[basisAddress lane (i.cast size)]
    let b := fun i : Fin (2*2^vars) => lifted.weightAt shape ring (i.cast size)
    change ((materializePairs (2^vars) f b).table.cast size |>.toArray,
      (materializePairs (2^vars) f b).weights.cast size |>.toArray,
      (materializePairs (2^vars) f b).message.toArray) = _
    rw [materializePairs_table, materializePairs_weights, materializePairs_message, ← round_ofFn]
    have fEq : ((Vector.ofFn f).cast size).toArray = materializeLanes (vars+1) 6 (words.map base).toArray rs := by
      rw [← materializeBaseLanes_eq]
      apply Array.ext
      · simp only [Vector.size_toArray, materializeWordLanes]
      · intro i hi hj
        simp only [Vector.getElem_toArray, Vector.getElem_cast, Vector.getElem_ofFn,
          materializeWordLanes, mixed, f]
        congr 1
        funext lane
        simp only [Fin.getElem_fin, Vector.getElem_map]
        rfl
    have bEq : ((Vector.ofFn b).cast size).toArray =
        (liftTensorPointBinary _ low high count shape windows gamma ring a).toArray := by
      apply Array.ext
      · simp only [Vector.size_toArray]
      · intro i hi hj
        let j : Fin (2*2^vars) := ⟨i,by
          have h : i < 2^(vars+1) := by simpa only [Vector.size_toArray] using hi
          omega⟩
        simpa only [Vector.getElem_toArray, Vector.getElem_cast, Vector.getElem_ofFn,
          b, lifted, j, Fin.val_cast]
          using prepareTensorLift_weightAt _ low high count shape windows gamma ring a (j.cast size)
    change (((Vector.ofFn f).cast size).toArray, ((Vector.ofFn b).cast size).toArray,
      round ((Vector.ofFn f).cast size).toArray ((Vector.ofFn b).cast size).toArray 1) = _
    simp only [fEq, bEq, finishBasis]

/-- Assemble point tensors using the same checked windows and retained physical witness. -/
def combineOpeningBasisTensor {count : Nat} (vars n : Nat) (stack : ByteArray)
    (points : Vector PointClaim count) (windows : Vector (BasisWindow (2^vars)) count)
    (correct : ∀ i : Fin count, pointBasisWindow vars n points[i.val].offset points[i.val].point = .ok windows[i.val])
    (ringWindow : BasisWindow (2^vars)) (ringOffset : Nat) (ringPoint : Array Scalar)
    (ringCorrect : pointBasisWindow vars n ringOffset ringPoint = .ok ringWindow)
    (ringHigh : Array Scalar) (prepared : Setup) : OpeningBasis vars :=
  let low := min vars 10
  let high := vars-low
  let shape : 2^vars = 2^high*2^low := by rw [← pow_add]; congr 1; omega
  let pointLanes := points.map fun claim => pointBasisLanes vars claim.offset claim.point
  let ringLow := ringWindow.expand
  let columns := windows.map BasisColumn.point ++
    Vector.ofFn (fun bit : Fin 192 => BasisColumn.binary ringLow bit)
  let lows : Vector (BasisWindow (2^low)) count := Vector.ofFn fun i =>
    lowPattern low points[i.val].offset points[i.val].point
      (pointBasisWindow_valid vars n points[i.val].offset points[i.val].point windows[i.val] (correct i)).2.1
  let gamma := points.map fun claim => highPattern low high claim.offset claim.point
  let words : Vector Word (64*2^vars) := Vector.ofFn fun i =>
    if i.val < stack.size/8 then ⟨Commit.readWord stack (8*i.val)⟩ else ⟨0⟩
  let factor : ∀ (t : Fin count) (h : Fin (2^high)) (x : Fin (2^low)),
      windows[t.val].expand[(basisAddress h x).cast shape.symm].toField =
        gamma[t.val][h.val].toField * lows[t.val].expand[x.val].toField := by
    intro t h x
    simpa only [lows, gamma, high, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map,
      basisAddress, Fin.val_cast] using
      pointBasisWindow_tensor_split vars low high n points[t.val].offset (by dsimp only [high]; omega)
        points[t.val].point windows[t.val]
        (lowPattern low points[t.val].offset points[t.val].point
          (pointBasisWindow_valid vars n points[t.val].offset points[t.val].point windows[t.val] (correct t)).2.1)
        (correct t) (lowPattern_checked low n points[t.val].offset points[t.val].point
          (pointBasisWindow_valid vars n points[t.val].offset points[t.val].point windows[t.val] (correct t))) h x
  let projections := projectTensorFactoredRing 64 (2^vars) (2^low) (2^high) count shape words lows gamma
    (lowPattern low ringOffset ringPoint (pointBasisWindow_valid vars n ringOffset ringPoint ringWindow ringCorrect).2.1)
    (highPattern low high ringOffset ringPoint)
  ⟨count+192, columns, (openingBasisCells pointLanes ringHigh prepared).toArray,
    projections.toArray, (words.map base).toArray,
    by simp only [Vector.size_toArray, pow_add]; rfl,
    liftTensorPointBinary (2^vars) (2^low) (2^high) count shape lows gamma ringLow,
    fun a => (liftTensorPointBinary_eq _ _ _ _ shape lows gamma ringLow windows factor a).trans
      (liftPointBinary_eq _ _ _ _ a),
    finishOpeningTensor vars (2^low) (2^high) count shape words lows gamma ringLow,
    finishOpeningTensor_eq vars (2^low) (2^high) count shape words lows gamma ringLow⟩

/-- Low/high point projections retain the entire checked Basis value. -/
theorem combineOpeningBasisTensor_eq {count : Nat} (vars n : Nat) (stack : ByteArray)
    (points : Vector PointClaim count) (windows : Vector (BasisWindow (2^vars)) count)
    (correct : ∀ i : Fin count, pointBasisWindow vars n points[i.val].offset points[i.val].point = .ok windows[i.val])
    (ringWindow : BasisWindow (2^vars)) (ringOffset : Nat) (ringPoint : Array Scalar)
    (ringCorrect : pointBasisWindow vars n ringOffset ringPoint = .ok ringWindow)
    (ringHigh : Array Scalar) (prepared : Setup) :
    combineOpeningBasisTensor vars n stack points windows correct ringWindow ringOffset ringPoint ringCorrect ringHigh prepared =
      combineOpeningBasisProjected vars stack windows
        (points.map fun claim => pointBasisLanes vars claim.offset claim.point) ringWindow ringHigh prepared := by
  have factor (t : Fin count) (h : Fin (2^(vars-min vars 10))) (x : Fin (2^(min vars 10))) :=
    pointBasisWindow_tensor_split vars (min vars 10) (vars-min vars 10) n points[t.val].offset (by omega)
      points[t.val].point windows[t.val]
      (lowPattern (min vars 10) points[t.val].offset points[t.val].point
        (pointBasisWindow_valid vars n points[t.val].offset points[t.val].point windows[t.val] (correct t)).2.1)
      (correct t) (lowPattern_checked _ _ _ _
        (pointBasisWindow_valid vars n points[t.val].offset points[t.val].point windows[t.val] (correct t))) h x
  have finishEq : @finishOpeningTensor = fun vars low high count shape words windows gamma ring a rs =>
      finishBasis vars (count+192) (words.map base).toArray
        (liftTensorPointBinary _ low high count shape windows gamma ring) a rs := by
    funext vars low high count shape words windows gamma ring a rs
    exact finishOpeningTensor_eq vars low high count shape words windows gamma ring a rs
  have ringFactor := pointBasisWindow_tensor_split vars (min vars 10) (vars-min vars 10) n
    ringOffset (by omega) ringPoint ringWindow
    (lowPattern (min vars 10) ringOffset ringPoint
      (pointBasisWindow_valid vars n ringOffset ringPoint ringWindow ringCorrect).2.1)
    ringCorrect (lowPattern_checked _ _ _ _
      (pointBasisWindow_valid vars n ringOffset ringPoint ringWindow ringCorrect))
  unfold combineOpeningBasisTensor combineOpeningBasisProjected
  dsimp only
  simp only [finishEq]
  rw [projectTensorFactoredRing_eq (ring := ringWindow.expand) (factor := ringFactor)]
  rw [projectPointBinary_eq, projectTensorPointBinary_eq (full := windows)]
  · have lifts : liftTensorPointBinary (2^vars) (2^(min vars 10)) (2^(vars-min vars 10)) count
        (by rw [← pow_add]; congr 1; omega)
        (Vector.ofFn fun i => lowPattern (min vars 10) points[i.val].offset points[i.val].point
          (pointBasisWindow_valid vars n points[i.val].offset points[i.val].point windows[i.val] (correct i)).2.1)
        (points.map fun claim => highPattern (min vars 10) (vars-min vars 10) claim.offset claim.point)
        ringWindow.expand = liftPointBinary (2^vars) count windows ringWindow.expand := by
      funext a
      apply liftTensorPointBinary_eq
      intro t h x
      simpa only [Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, basisAddress, Fin.val_cast]
        using factor t h x
    simp only [lifts]
  all_goals
    intro t h x
    simpa only [Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, basisAddress, Fin.val_cast]
      using factor t h x

/-- Prepare shared low patterns and each point's high block coefficients. -/
def prepareOpeningBasisTensor (logN : Nat) (stack : ByteArray) (points : Array PointClaim)
    (ringPoint : Array Scalar) (offset : Nat) (prepared : Setup) : Except String (OpeningBasis (logN-6)) := do
  let vars := logN-6
  let checked ← retainSuccess (points.toVector.mapM fun claim =>
    pointBasisWindow vars logN claim.offset claim.point)
  let checkedRing ← retainSuccess (pointBasisWindow vars logN offset ringPoint)
  return combineOpeningBasisTensor vars logN stack points.toVector checked.val
    (vector_mapM_get _ _ _ checked.property) checkedRing.val offset ringPoint checkedRing.property
    (pointBasisLanes vars offset ringPoint) prepared

/-- Native Basis setup shares low ten-bit patterns while preserving all complete matrices. -/
@[csimp] theorem prepareOpeningBasis_code : @prepareOpeningBasis = @prepareOpeningBasisTensor := by
  funext logN stack points ringPoint offset prepared
  unfold prepareOpeningBasis prepareOpeningBasisTensor
  simp only [combineOpeningBasisTensor_eq, ← combineOpeningBasis_code]
  cases pointsResult : (points.toVector.mapM fun claim =>
      pointBasisWindow (logN-6) logN claim.offset claim.point) <;>
    cases ringResult : pointBasisWindow (logN-6) logN offset ringPoint <;> rfl

end LeanVmSecurity.Prover.PcsNative
