/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.Packed

/-! The three product trees and their common radix-four GKR descent. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Bus
set_option maxRecDepth 16384

/-- Sum scalar arrays in coefficient order. -/
def sum (values : Array Scalar) : Scalar := values.foldl add zero

/-- The low-first equality table at a fixed point. -/
def equalityTable (point : Array Scalar) : Array Scalar := Id.run do
  let mut table := #[one]
  for r in point do
    table := (table.map fun w => mul w (add one r)) ++ (table.map fun w => mul w r)
  return table

/-- Extend the Boolean equality table with one product per existing entry. -/
def equalityStep (table : Array Scalar) (r : Scalar) : Array Scalar :=
  let high := table.map fun w => mul w r
  (table.zipWith add high) ++ high

/-- Sharing each high endpoint preserves both halves of the Boolean equality table. -/
theorem equalityStep_eq (table : Array Scalar) (r : Scalar) :
    equalityStep table r =
      (table.map fun w => mul w (add one r)) ++ (table.map fun w => mul w r) := by
  unfold equalityStep
  apply congrArg (fun low => low ++ (table.map fun w => mul w r))
  apply Array.ext
  · simp only [Array.size_zipWith, Array.size_map, min_self]
  · intro i hi hj
    simp only [Array.getElem_zipWith, Array.getElem_map]
    apply BF64.WordExt3.toField_injective
    simp only [add, mul, BF64.WordExt3.toField_add, BF64.WordExt3.toField_mul, one_toField]
    ring

/-- Large equality-table halves share the challenge's prepared multiplication maps. -/
def equalityStepPrepared (table : Array Scalar) (r : Scalar) : Array Scalar :=
  let high := if table.size < 4096 then table.map fun w => mul w r
    else table.map (CompStark.Sumcheck.prepare r).mul
  (table.zipWith add high) ++ high

/-- Shared challenge preparation preserves the entire equality-table extension. -/
theorem equalityStepPrepared_eq (table : Array Scalar) (r : Scalar) :
    equalityStepPrepared table r = equalityStep table r := by
  have product : (CompStark.Sumcheck.prepare r).mul = fun w => mul w r := by
    funext w
    apply BF64.WordExt3.toField_injective
    rw [CompStark.Sumcheck.toField_prepared_mul, mul, BF64.WordExt3.toField_mul]
    exact mul_comm _ _
  simp only [equalityStepPrepared, product, ite_self, equalityStep]

/-- Native equality-table extensions prepare maps once for each sufficiently large shared challenge. -/
@[csimp] theorem equalityStep_code : @equalityStep = @equalityStepPrepared := by
  funext table r
  exact (equalityStepPrepared_eq table r).symm

/-- Build the complete equality table while sharing each pair's scalar product. -/
def equalityTableShared (point : Array Scalar) : Array Scalar := point.foldl equalityStep #[one]

/-- Product sharing preserves every equality-table entry in low-variable-first order. -/
theorem equalityTableShared_eq (point : Array Scalar) :
    equalityTableShared point = equalityTable point := by
  have step : equalityStep = fun table r =>
      (table.map fun w => mul w (add one r)) ++ (table.map fun w => mul w r) := by
    funext table r
    exact equalityStep_eq table r
  simp only [equalityTableShared, step, equalityTable,
    Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]

/-- Native equality-table construction shares the product of each Boolean pair. -/
@[csimp] theorem equalityTable_code : @equalityTable = @equalityTableShared := by
  funext point
  exact (equalityTableShared_eq point).symm

/-- Products of consecutive four-tuples with implicit identity padding. -/
def products (values : Array Scalar) : Array Scalar :=
  Array.ofFn fun i : Fin ((values.size + 3) / 4) =>
    let child := fun j => values[4 * i.val + j]?.getD one
    mul (mul (child 0) (child 1)) (mul (child 2) (child 3))

/-- Even product levels and the optional binary root. -/
def productTree (depth : Nat) (leaves : Array Scalar) : Array (Array Scalar) := Id.run do
  let mut levels := Array.replicate (depth + 1) #[]
  levels := levels.set! 0 leaves
  for j in [0:depth / 2] do
    levels := levels.set! (2 * j + 2) (products levels[2 * j]!)
  if depth % 2 == 1 then
    let children := levels[depth - 1]!
    levels := levels.set! depth #[mul (children[0]?.getD one) (children[1]?.getD one)]
  return levels

/-- Coefficients of the product of two affine child lines. -/
@[inline] def quadratic (a da b db : Scalar) : Scalar × Scalar × Scalar :=
  (mul a b, add (mul a db) (mul da b), mul da db)

/-- The four transmitted coefficients of a product of four affine child lines. -/
def quarticTail (a da b db c dc d dd : Scalar) : Vector Scalar 4 :=
  let (l0, l1, l2) := quadratic a da b db
  let (r0, r1, r2) := quadratic c dc d dd
  #v[add (mul l0 r1) (mul l1 r0),
    add (add (mul l0 r2) (mul l1 r1)) (mul l2 r0),
    add (mul l1 r2) (mul l2 r1), mul l2 r2]

/-- Weighted quartic coefficients using endpoint reconstruction and fourteen products. -/
@[inline] def weightedQuarticTail (w a da b db c dc d dd : Scalar) : Vector Scalar 4 :=
  let a := mul w a
  let da := mul w da
  let l0 := mul a b
  let l2 := mul da db
  let lAtOne := mul (add a da) (add b db)
  let l1 := add (add lAtOne l0) l2
  let r0 := mul c d
  let r2 := mul dc dd
  let rAtOne := mul (add c dc) (add d dd)
  let r1 := add (add rAtOne r0) r2
  let c0 := mul l0 r0
  let c4 := mul l2 r2
  let middle := mul l1 r1
  let atOne := mul lAtOne rAtOne
  let c2 := add (add (add (mul (add l0 l2) (add r0 r2)) c0) c4) middle
  let c3 := add (add (mul (add l1 l2) (add r1 r2)) middle) c4
  #v[add (add (add (add atOne c0) c2) c3) c4, c2, c3, c4]

/-- Multiplication by the cubic generator in the quartic interpolation basis. -/
@[inline] def quarticShift (a : Scalar) : Scalar :=
  ⟨a.c2, BF64.Word.add a.c0 a.c2, a.c1⟩

/-- The quartic interpolation shift is the retained cubic generator's field action. -/
theorem quarticShift_toField (a : Scalar) :
    (quarticShift a).toField = BF64.ext3Gen * a.toField := by
  let y : Scalar := ⟨⟨0⟩, ⟨1⟩, ⟨0⟩⟩
  have generator : y.toField = BF64.ext3Gen := by
    apply CompPoly.Extension.Ext.ext
    intro i
    fin_cases i <;> rfl
  have hz : (BF64.Word.mk 0).toField = 0 := rfl
  have ho : (BF64.Word.mk 1).toField = 1 := rfl
  rw [← generator, ← BF64.WordExt3.toField_mul]
  apply CompPoly.Extension.Ext.ext
  intro i
  fin_cases i <;>
    simp only [quarticShift, BF64.WordExt3.toField, BF64.WordExt3.mul, y,
      CompPoly.Extension.Ext.coeff_ofFn, BF64.Word.toField_add, BF64.Word.toField_mulMasked, hz, ho,
      zero_mul, one_mul, add_zero, zero_add] <;>
    ring_nf <;> simp only [CharTwo.ofNat_eq_mod (R := BF64)] <;> norm_num

/-- Weighted quartic coefficients reconstructed at zero, one, infinity and the cubic-generator pair. -/
@[inline] def weightedQuarticTailGeneral (w a da b db c dc d dd : Scalar) : Vector Scalar 4 :=
  let mul := CompStark.Sumcheck.extMulFive
  let a := mul w a
  let da := mul w da
  let l0 := mul a b
  let l2 := mul da db
  let lAtOne := mul (add a da) (add b db)
  let l1 := add (add lAtOne l0) l2
  let r0 := mul c d
  let r2 := mul dc dd
  let rAtOne := mul (add c dc) (add d dd)
  let r1 := add (add rAtOne r0) r2
  let lAtY := add l0 (quarticShift (add l1 (quarticShift l2)))
  let rAtY := add r0 (quarticShift (add r1 (quarticShift r2)))
  let c0 := mul l0 r0
  let c4 := mul l2 r2
  let atOne := mul lAtOne rAtOne
  let atY := mul lAtY rAtY
  let atYOne := mul (add (add lAtY l1) l2) (add (add rAtY r1) r2)
  let shiftOne := fun x => add x (quarticShift x)
  let c3 := shiftOne (add (add atY atYOne) (add atOne c0))
  let total := add (add atOne c0) c4
  let c2 := shiftOne (add (add (add atY c0) c3) (quarticShift (add (shiftOne c4) total)))
  #v[add (add total c2) c3, c2, c3, c4]

/-- Five interpolation values preserve every positive weighted quartic coefficient. -/
theorem weightedQuarticTailGeneral_eq (w a da b db c dc d dd : Scalar) :
    weightedQuarticTailGeneral w a da b db c dc d dd = weightedQuarticTail w a da b db c dc d dd := by
  have y3 := BF64.ext3Gen_pow_three
  have y4 : BF64.ext3Gen ^ 4 = BF64.ext3Gen ^ 2 + BF64.ext3Gen := by
    calc
      BF64.ext3Gen ^ 4 = BF64.ext3Gen ^ 3 * BF64.ext3Gen := by ring
      _ = _ := by rw [y3]; ring
  have y5 : BF64.ext3Gen ^ 5 = BF64.ext3Gen ^ 2 + BF64.ext3Gen + 1 := by
    calc
      BF64.ext3Gen ^ 5 = BF64.ext3Gen ^ 3 * BF64.ext3Gen ^ 2 := by ring
      _ = _ := by rw [y3]; linear_combination y3
  have y6 : BF64.ext3Gen ^ 6 = BF64.ext3Gen ^ 2 + 1 := by
    calc
      BF64.ext3Gen ^ 6 = (BF64.ext3Gen ^ 3) ^ 2 := by ring
      _ = _ := by rw [y3]; ring_nf; simp only [CharTwo.two_eq_zero, mul_zero, add_zero]
  apply Vector.ext
  intro i bound
  have bound : i < 4 := by simpa only [Vector.size] using bound
  apply BF64.WordExt3.toField_injective
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp only [weightedQuarticTailGeneral, weightedQuarticTail, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      quarticShift_toField, add, mul, CompStark.Sumcheck.extMulFive_eq, BF64.WordExt3.toField_mul, BF64.WordExt3.toField_add] <;>
    ring_nf <;> simp only [y3, y4, y5, y6] <;> ring_nf <;>
    simp only [CharTwo.ofNat_eq_mod (R := LeanVmSecurity.Field.E)] <;> norm_num

/-- Native quartic messages use the certified five-point cofactor multiplication. -/
@[csimp] theorem weightedQuarticTail_code : @weightedQuarticTail = @weightedQuarticTailGeneral := by
  funext w a da b db c dc d dd
  exact (weightedQuarticTailGeneral_eq w a da b db c dc d dd).symm

/-- Reconstruct quartic coefficients with explicit coordinate expressions at each shift. -/
@[inline] def weightedQuarticTailUnboxed (w a da b db c dc d dd : Scalar) : Vector Scalar 4 :=
  let mul := CompStark.Sumcheck.extMulFive
  let a := mul w a
  let da := mul w da
  let l0 := mul a b
  let l2 := mul da db
  let lAtOne := mul (add a da) (add b db)
  let l1 := add (add lAtOne l0) l2
  let r0 := mul c d
  let r2 := mul dc dd
  let rAtOne := mul (add c dc) (add d dd)
  let r1 := add (add rAtOne r0) r2
  let lAtY := add l0 (quarticShift (add l1 (quarticShift l2)))
  let rAtY := add r0 (quarticShift (add r1 (quarticShift r2)))
  let c0 := mul l0 r0
  let c4 := mul l2 r2
  let atOne := mul lAtOne rAtOne
  let atY := mul lAtY rAtY
  let atYOne := mul (add (add lAtY l1) l2) (add (add rAtY r1) r2)
  let c3Input := add (add atY atYOne) (add atOne c0)
  let c3 := add c3Input (quarticShift c3Input)
  let total := add (add atOne c0) c4
  let c4Shift := add c4 (quarticShift c4)
  let c2Input := add (add (add atY c0) c3) (quarticShift (add c4Shift total))
  let c2 := add c2Input (quarticShift c2Input)
  #v[add (add total c2) c3, c2, c3, c4]

/-- Explicit shift expressions preserve every interpolation coefficient. -/
@[csimp] theorem weightedQuarticTailGeneral_code :
    @weightedQuarticTailGeneral = @weightedQuarticTailUnboxed := rfl

/-- Endpoint reconstruction preserves every equality-weighted positive coefficient. -/
theorem weightedQuarticTail_eq (w a da b db c dc d dd : Scalar) (i : Fin 4) :
    (weightedQuarticTail w a da b db c dc d dd)[i] =
      mul w (quarticTail a da b db c dc d dd)[i] := by
  apply BF64.WordExt3.toField_injective
  fin_cases i <;>
    simp only [weightedQuarticTail, quarticTail, quadratic, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, Fin.getElem_fin,
      mul, add, BF64.WordExt3.toField_mul, BF64.WordExt3.toField_add] <;>
    ring_nf <;>
    simp only [CharTwo.ofNat_eq_mod (R := LeanVmSecurity.Field.E)] <;> norm_num

/-- Constant child pairs have zero positive-degree coefficients and need no products. -/
@[inline] def pairTail (w a ah b bh c ch d dh : Scalar) : Vector Scalar 4 :=
  if equal a ah && equal b bh && equal c ch && equal d dh then #v[zero, zero, zero, zero]
  else weightedQuarticTail w a (add a ah) b (add b bh) c (add c ch) d (add d dh)

/-- Skipping constant child pairs preserves all four weighted coefficients. -/
theorem pairTail_eq (w a ah b bh c ch d dh : Scalar) (i : Fin 4) :
    (pairTail w a ah b bh c ch d dh)[i] =
      mul w (quarticTail a (add a ah) b (add b bh) c (add c ch) d (add d dh))[i] := by
  unfold pairTail
  split
  · rename_i h
    simp only [Bool.and_eq_true, equal_iff] at h
    apply BF64.WordExt3.toField_injective
    rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
    fin_cases i <;>
      simp only [quarticTail, quadratic, Vector.getElem_mk, List.getElem_toArray,
        List.getElem_cons_zero, List.getElem_cons_succ, Fin.getElem_fin, mul, add,
        BF64.WordExt3.toField_mul, BF64.WordExt3.toField_add, zero_toField,
        ha, hb, hc, hd, CharTwo.add_self_eq_zero, mul_zero, zero_mul]
  · exact weightedQuarticTail_eq ..

/-- Add four transmitted coefficients without allocating an index closure. -/
@[inline] def addTail (a b : Vector Scalar 4) : Vector Scalar 4 :=
  #v[add a[0] b[0], add a[1] b[1], add a[2] b[2], add a[3] b[3]]
/-- Explicit coefficient addition agrees with pointwise vector addition. -/
theorem addTail_eq (a b : Vector Scalar 4) : addTail a b = Vector.ofFn (fun c => add a[c] b[c]) := by
  apply Vector.ext
  intro c hc
  have he : c < 4 := by simpa only [Vector.size] using hc
  interval_cases c <;> rfl

/-- Ordered array accumulation of a row-local quartic coefficient kernel. -/
@[specialize] def roundTailWith (f : Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Vector Scalar 4)
    (values equality : Array Scalar) : Vector Scalar 4 := Id.run do
  let mut coeffs := #v[zero, zero, zero, zero]
  for i in [0:equality.size] do
    let lo := fun child => values[8 * i + child]?.getD one
    let hi := fun child => values[8 * i + 4 + child]?.getD one
    let tail := f equality[i]! (lo 0) (hi 0) (lo 1) (hi 1)
      (lo 2) (hi 2) (lo 3) (hi 3)
    coeffs := addTail coeffs tail
  return coeffs

/-- A side's normalized quartic tail, weighted only on the still-free suffix. -/
def roundTail (values equality : Array Scalar) : Vector Scalar 4 := roundTailWith pairTail values equality

/-- Packed normalized quartic accumulation with a shared equality table. -/
@[specialize] def roundTailPackedWith (f : Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Vector Scalar 4)
    (values equality : ScalarBuffer) : Vector Scalar 4 :=
  CompStark.Sumcheck.indexFold equality.length.toUSize (fun i coeffs =>
    let tail := f (equality.getD i zero)
      (values.getD (8 * i) one) (values.getD (8 * i + 4) one)
      (values.getD (8 * i + 1) one) (values.getD (8 * i + 5) one)
      (values.getD (8 * i + 2) one) (values.getD (8 * i + 6) one)
      (values.getD (8 * i + 3) one) (values.getD (8 * i + 7) one)
    addTail coeffs tail) 0 #v[zero, zero, zero, zero]

/-- The packed quartic accumulator agrees with the complete scalar-array kernel. -/
theorem roundTailPackedWith_eq (f : Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Scalar → Vector Scalar 4)
    (values equality : ScalarBuffer) :
    roundTailPackedWith f values equality = roundTailWith f values.toArray equality.toArray := by
  have hlen : equality.length.toUSize.toNat = equality.length :=
    USize.toNat_ofNat_of_lt' (by have := equality.bounded; omega)
  simp only [roundTailPackedWith, CompStark.Sumcheck.indexFold_zero, hlen,
    roundTailWith, ScalarBuffer.size_toArray, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← List.range_eq_range']
  have step (i : Nat) (hi : i < equality.length) (coeffs : Vector Scalar 4) :
      let u := i.toUSize
      let tail := f (equality.getD u zero)
        (values.getD (8 * u) one) (values.getD (8 * u + 4) one)
        (values.getD (8 * u + 1) one) (values.getD (8 * u + 5) one)
        (values.getD (8 * u + 2) one) (values.getD (8 * u + 6) one)
        (values.getD (8 * u + 3) one) (values.getD (8 * u + 7) one)
      addTail coeffs tail =
      let lo := fun child => values.toArray[8 * i + child]?.getD one
      let high := fun child => values.toArray[8 * i + 4 + child]?.getD one
      let tail := f equality.toArray[i]! (lo 0) (high 0)
        (lo 1) (high 1) (lo 2) (high 2) (lo 3) (high 3)
      addTail coeffs tail := by
    have hu : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by have := equality.bounded; omega)
    have huhi : i.toUSize.toNat < equality.length := by rw [hu]; exact hi
    have hw : equality.getD i.toUSize zero = equality.toArray[i]! := by
      rw [ScalarBuffer.getD_refines, hu,
        Array.getElem?_eq_getElem (by simpa only [ScalarBuffer.size_toArray] using hi)]
      exact (getElem!_pos equality.toArray i (by simpa only [ScalarBuffer.size_toArray] using hi)).symm
    have hv (c : Fin 8) : values.getD (8 * i.toUSize + c.val.toUSize) one =
        (values.toArray[8 * i + c.val]?).getD one := by
      rw [ScalarBuffer.getD_refines, childOffset equality.length equality.bounded i.toUSize huhi c, hu]
    have hz : values.getD (8 * i.toUSize) one = (values.toArray[8 * i]?).getD one := by
      have hz := hv 0
      change values.getD (8 * i.toUSize + 0) one = (values.toArray[8 * i + 0]?).getD one at hz
      simpa only [USize.add_zero, Nat.add_zero] using hz
    have hv1 : values.getD (8 * i.toUSize + 1) one =
        (values.toArray[8 * i + 1]?).getD one := hv 1
    have hv2 : values.getD (8 * i.toUSize + 2) one =
        (values.toArray[8 * i + 2]?).getD one := hv 2
    have hv3 : values.getD (8 * i.toUSize + 3) one =
        (values.toArray[8 * i + 3]?).getD one := hv 3
    have hv4 : values.getD (8 * i.toUSize + 4) one =
        (values.toArray[8 * i + 4]?).getD one := hv 4
    have hv5 : values.getD (8 * i.toUSize + 5) one =
        (values.toArray[8 * i + 5]?).getD one := hv 5
    have hv6 : values.getD (8 * i.toUSize + 6) one =
        (values.toArray[8 * i + 6]?).getD one := hv 6
    have hv7 : values.getD (8 * i.toUSize + 7) one =
        (values.toArray[8 * i + 7]?).getD one := hv 7
    dsimp only
    rw [hw, hz, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  have aux (indices : List Nat) (h : ∀ i ∈ indices, i < equality.length)
      (coeffs : Vector Scalar 4) :
      indices.foldl (fun coeffs i =>
        let tail := f (equality.getD i.toUSize zero)
          (values.getD (8 * i.toUSize) one) (values.getD (8 * i.toUSize + 4) one)
          (values.getD (8 * i.toUSize + 1) one) (values.getD (8 * i.toUSize + 5) one)
          (values.getD (8 * i.toUSize + 2) one) (values.getD (8 * i.toUSize + 6) one)
          (values.getD (8 * i.toUSize + 3) one) (values.getD (8 * i.toUSize + 7) one)
        addTail coeffs tail) coeffs =
      indices.foldl (fun coeffs i =>
        let lo := fun child => values.toArray[8 * i + child]?.getD one
        let high := fun child => values.toArray[8 * i + 4 + child]?.getD one
        let tail := f equality.toArray[i]! (lo 0) (high 0)
          (lo 1) (high 1) (lo 2) (high 2) (lo 3) (high 3)
        addTail coeffs tail) coeffs := by
    induction indices generalizing coeffs with
    | nil => rfl
    | cons i rest ih =>
      rw [List.foldl_cons, List.foldl_cons, step i (h i (List.mem_cons_self ..)) coeffs]
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
  exact aux _ (fun i hi => List.mem_range.mp hi) _

/-- Packed normalized quartic accumulation with a shared equality table. -/
def roundTailPacked (values equality : ScalarBuffer) : Vector Scalar 4 :=
  roundTailPackedWith pairTail values equality

/-- Packed normalized messages equal the scalar-array reference at every input shape. -/
theorem roundTailPacked_eq (values equality : ScalarBuffer) :
    roundTailPacked values equality = roundTail values.toArray equality.toArray :=
  roundTailPackedWith_eq pairTail values equality

/-- Read an explicit child coordinate after checking the complete packed GKR shape once. -/
@[inline] def readPackedChild (values equality : ScalarBuffer) (enough : 8 * equality.length ≤ values.length)
    (i : USize) (hi : i.toNat < equality.length) (c : Fin 8) : Scalar :=
  values.data.read (8 * i + c.val.toUSize) (by
    rw [childOffset equality.length equality.bounded i hi c]
    have := c.isLt
    omega) values.bounded

/-- Shape-certified child reads equal the padded reference at every explicit coordinate. -/
theorem readPackedChild_eq (values equality : ScalarBuffer) (enough : 8 * equality.length ≤ values.length)
    (i : USize) (hi : i.toNat < equality.length) (c : Fin 8) :
    readPackedChild values equality enough i hi c = values.getD (8 * i + c.val.toUSize) one := by
  unfold readPackedChild ScalarBuffer.getD CompStark.Sumcheck.PackedScalars.getD
  rw [dite_eq_left]
  rw [USize.lt_iff_toNat_lt, USize.toNat_ofNat_of_lt' (by have := values.bounded; omega),
    childOffset equality.length equality.bounded i hi c]
  have := c.isLt
  omega

/-- Accumulate a complete GKR row using unchecked packed reads under a shared shape certificate. -/
def roundTailExactLoop (values equality : ScalarBuffer) (enough : 8 * equality.length ≤ values.length)
    (i : USize) (coeffs : Vector Scalar 4) : Vector Scalar 4 :=
  if hi : i < equality.length.toUSize then
    have row : i.toNat < equality.length := by
      rw [USize.lt_iff_toNat_lt, USize.toNat_ofNat_of_lt' (by have := equality.bounded; omega)] at hi
      exact hi
    let tail := pairTail (equality.data.read i row equality.bounded)
      (readPackedChild values equality enough i row 0) (readPackedChild values equality enough i row 4)
      (readPackedChild values equality enough i row 1) (readPackedChild values equality enough i row 5)
      (readPackedChild values equality enough i row 2) (readPackedChild values equality enough i row 6)
      (readPackedChild values equality enough i row 3) (readPackedChild values equality enough i row 7)
    roundTailExactLoop values equality enough (i + 1) (addTail coeffs tail)
  else coeffs
termination_by equality.length.toUSize.toNat - i.toNat
decreasing_by
  rw [CompStark.Sumcheck.index_successor equality.length.toUSize i hi]
  have := USize.lt_iff_toNat_lt.mp hi
  omega

/-- The shape-certified GKR loop has the exact ordered padded-accumulator semantics. -/
theorem roundTailExactLoop_eq (values equality : ScalarBuffer) (enough : 8 * equality.length ≤ values.length)
    (i : USize) (coeffs : Vector Scalar 4) :
    roundTailExactLoop values equality enough i coeffs =
      CompStark.Sumcheck.indexFold equality.length.toUSize (fun i coeffs =>
        addTail coeffs (pairTail (equality.getD i zero)
          (values.getD (8 * i) one) (values.getD (8 * i + 4) one)
          (values.getD (8 * i + 1) one) (values.getD (8 * i + 5) one)
          (values.getD (8 * i + 2) one) (values.getD (8 * i + 6) one)
          (values.getD (8 * i + 3) one) (values.getD (8 * i + 7) one))) i coeffs := by
  fun_induction roundTailExactLoop values equality enough i coeffs with
  | case1 i coeffs hi row tail ih =>
    rw [CompStark.Sumcheck.indexFold, dite_eq_left hi, ih]
    have weight : equality.data.read i row equality.bounded = equality.getD i zero := by
      unfold ScalarBuffer.getD CompStark.Sumcheck.PackedScalars.getD
      rw [dite_eq_left hi]
    simp only [tail, readPackedChild_eq, weight]
    rw [show (0 : Fin 8).val.toUSize = (0 : USize) from rfl, USize.add_zero]
    rfl
  | case2 i coeffs hi => rw [CompStark.Sumcheck.indexFold, dite_eq_right hi]

/-- Carry all twelve quartic coefficient words through the native GKR row loop. -/
def roundTailWordLoop (values equality : ScalarBuffer) (enough : 8 * equality.length ≤ values.length)
    (i : USize) (a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 : UInt64) : Vector Scalar 4 :=
  if hi : i < equality.length.toUSize then
    have row : i.toNat < equality.length := by
      rw [USize.lt_iff_toNat_lt, USize.toNat_ofNat_of_lt' (by have := equality.bounded; omega)] at hi
      exact hi
    let tail := pairTail (equality.data.read i row equality.bounded)
      (readPackedChild values equality enough i row 0) (readPackedChild values equality enough i row 4)
      (readPackedChild values equality enough i row 1) (readPackedChild values equality enough i row 5)
      (readPackedChild values equality enough i row 2) (readPackedChild values equality enough i row 6)
      (readPackedChild values equality enough i row 3) (readPackedChild values equality enough i row 7)
    roundTailWordLoop values equality enough (i + 1)
      (a00 ^^^ tail[0].c0.val) (a01 ^^^ tail[0].c1.val) (a02 ^^^ tail[0].c2.val)
      (a10 ^^^ tail[1].c0.val) (a11 ^^^ tail[1].c1.val) (a12 ^^^ tail[1].c2.val)
      (a20 ^^^ tail[2].c0.val) (a21 ^^^ tail[2].c1.val) (a22 ^^^ tail[2].c2.val)
      (a30 ^^^ tail[3].c0.val) (a31 ^^^ tail[3].c1.val) (a32 ^^^ tail[3].c2.val)
  else #v[⟨⟨a00⟩, ⟨a01⟩, ⟨a02⟩⟩, ⟨⟨a10⟩, ⟨a11⟩, ⟨a12⟩⟩, ⟨⟨a20⟩, ⟨a21⟩, ⟨a22⟩⟩, ⟨⟨a30⟩, ⟨a31⟩, ⟨a32⟩⟩]
termination_by equality.length.toUSize.toNat - i.toNat
decreasing_by
  rw [CompStark.Sumcheck.index_successor equality.length.toUSize i hi]
  have := USize.lt_iff_toNat_lt.mp hi
  omega

/-- Named quartic coefficients projected without a runtime array. -/
structure QuarticFields where
  /-- Linear coefficient. -/
  linear : Scalar
  /-- Quadratic coefficient. -/
  quadratic : Scalar
  /-- Cubic coefficient. -/
  cubic : Scalar
  /-- Quartic coefficient. -/
  quartic : Scalar
/-- Evaluate quartic interpolation with direct coefficient fields. -/
@[inline] def weightedQuarticTailFields (w a da b db c dc d dd : Scalar) : QuarticFields :=
  let mul := CompStark.Sumcheck.extMulFive
  let a := mul w a
  let da := mul w da
  let l0 := mul a b
  let l2 := mul da db
  let lAtOne := mul (add a da) (add b db)
  let l1 := add (add lAtOne l0) l2
  let r0 := mul c d
  let r2 := mul dc dd
  let rAtOne := mul (add c dc) (add d dd)
  let r1 := add (add rAtOne r0) r2
  let lAtY := add l0 (quarticShift (add l1 (quarticShift l2)))
  let rAtY := add r0 (quarticShift (add r1 (quarticShift r2)))
  let c0 := mul l0 r0
  let c4 := mul l2 r2
  let atOne := mul lAtOne rAtOne
  let atY := mul lAtY rAtY
  let atYOne := mul (add (add lAtY l1) l2) (add (add rAtY r1) r2)
  let c3Input := add (add atY atYOne) (add atOne c0)
  let c3 := add c3Input (quarticShift c3Input)
  let total := add (add atOne c0) c4
  let c4Shift := add c4 (quarticShift c4)
  let c2Input := add (add (add atY c0) c3) (quarticShift (add c4Shift total))
  let c2 := add c2Input (quarticShift c2Input)
  ⟨add (add total c2) c3, c2, c3, c4⟩

/-- Direct coefficient fields have exactly the reference ordered vector. -/
theorem weightedQuarticTailFields_eq (w a da b db c dc d dd : Scalar) :
    let f := weightedQuarticTailFields w a da b db c dc d dd
    #v[f.linear, f.quadratic, f.cubic, f.quartic] = weightedQuarticTail w a da b db c dc d dd :=
  weightedQuarticTailGeneral_eq w a da b db c dc d dd

/-- Keep each quartic result inside its branch until native accumulator projection. -/
def roundTailWordLoopDirect (values equality : ScalarBuffer) (enough : 8 * equality.length ≤ values.length)
    (i : USize) (a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 : UInt64) : Vector Scalar 4 :=
  if hi : i < equality.length.toUSize then
    have row : i.toNat < equality.length := by
      rw [USize.lt_iff_toNat_lt, USize.toNat_ofNat_of_lt' (by have := equality.bounded; omega)] at hi
      exact hi
    let w := equality.data.read i row equality.bounded
    let a := readPackedChild values equality enough i row 0
    let ah := readPackedChild values equality enough i row 4
    let b := readPackedChild values equality enough i row 1
    let bh := readPackedChild values equality enough i row 5
    let c := readPackedChild values equality enough i row 2
    let ch := readPackedChild values equality enough i row 6
    let d := readPackedChild values equality enough i row 3
    let dh := readPackedChild values equality enough i row 7
    if equal a ah && equal b bh && equal c ch && equal d dh then
      roundTailWordLoopDirect values equality enough (i+1)
        a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32
    else
      let tail := weightedQuarticTailFields w a (add a ah) b (add b bh) c (add c ch) d (add d dh)
      roundTailWordLoopDirect values equality enough (i + 1)
        (a00 ^^^ tail.linear.c0.val) (a01 ^^^ tail.linear.c1.val) (a02 ^^^ tail.linear.c2.val)
        (a10 ^^^ tail.quadratic.c0.val) (a11 ^^^ tail.quadratic.c1.val) (a12 ^^^ tail.quadratic.c2.val)
        (a20 ^^^ tail.cubic.c0.val) (a21 ^^^ tail.cubic.c1.val) (a22 ^^^ tail.cubic.c2.val)
        (a30 ^^^ tail.quartic.c0.val) (a31 ^^^ tail.quartic.c1.val) (a32 ^^^ tail.quartic.c2.val)
  else #v[⟨⟨a00⟩, ⟨a01⟩, ⟨a02⟩⟩, ⟨⟨a10⟩, ⟨a11⟩, ⟨a12⟩⟩, ⟨⟨a20⟩, ⟨a21⟩, ⟨a22⟩⟩, ⟨⟨a30⟩, ⟨a31⟩, ⟨a32⟩⟩]
termination_by equality.length.toUSize.toNat - i.toNat
decreasing_by
  all_goals
    rw [CompStark.Sumcheck.index_successor equality.length.toUSize i hi]
    have := USize.lt_iff_toNat_lt.mp hi
    omega

/-- Branch-local coefficient projection eliminates temporary result constructors. -/
theorem roundTailWordLoopDirect_eq (values equality : ScalarBuffer)
    (enough : 8 * equality.length ≤ values.length) (i : USize)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 : UInt64) :
    roundTailWordLoopDirect values equality enough i a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 =
      roundTailWordLoop values equality enough i a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 := by
  rw [roundTailWordLoopDirect, roundTailWordLoop]
  split
  · rename_i hi
    dsimp only
    split
    · rename_i same
      simp only [pairTail, same, ite_true, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
        zero,
        UInt64.xor_zero]
      exact roundTailWordLoopDirect_eq ..
    · rename_i different
      simp only [pairTail, different, Bool.false_eq_true, ite_false]
      simp only [← weightedQuarticTailFields_eq, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      exact roundTailWordLoopDirect_eq ..
  · rfl
termination_by equality.length.toUSize.toNat - i.toNat
decreasing_by
  all_goals
    rw [CompStark.Sumcheck.index_successor equality.length.toUSize i (by assumption)]
    have hn : i < equality.length.toUSize := by assumption
    have := USize.lt_iff_toNat_lt.mp hn
    omega

/-- Accumulate every branch directly into native quartic coefficient words. -/
@[csimp] theorem roundTailWordLoop_code : @roundTailWordLoop = @roundTailWordLoopDirect := by
  funext values equality enough i a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32
  exact (roundTailWordLoopDirect_eq ..).symm

/-- Unboxed accumulation preserves the complete ordered GKR coefficient vector. -/
theorem roundTailWordLoop_eq (values equality : ScalarBuffer) (enough : 8 * equality.length ≤ values.length)
    (i : USize) (a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 : UInt64) :
    roundTailWordLoop values equality enough i a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 =
      roundTailExactLoop values equality enough i #v[⟨⟨a00⟩, ⟨a01⟩, ⟨a02⟩⟩, ⟨⟨a10⟩, ⟨a11⟩, ⟨a12⟩⟩, ⟨⟨a20⟩, ⟨a21⟩, ⟨a22⟩⟩, ⟨⟨a30⟩, ⟨a31⟩, ⟨a32⟩⟩] := by
  fun_induction roundTailWordLoop values equality enough i a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 with
  | case1 i a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 hi row tail ih =>
    rw [roundTailExactLoop, dite_eq_left hi, ih]
    rfl
  | case2 i a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32 hi => rw [roundTailExactLoop, dite_eq_right hi]

/-- Enter the native GKR row loop with unboxed coefficient accumulators. -/
def roundTailWords (values equality : ScalarBuffer) (enough : 8 * equality.length ≤ values.length)
    (i : USize) (coeffs : Vector Scalar 4) : Vector Scalar 4 :=
  roundTailWordLoop values equality enough i
    coeffs[0].c0.val coeffs[0].c1.val coeffs[0].c2.val
    coeffs[1].c0.val coeffs[1].c1.val coeffs[1].c2.val
    coeffs[2].c0.val coeffs[2].c1.val coeffs[2].c2.val
    coeffs[3].c0.val coeffs[3].c1.val coeffs[3].c2.val

/-- Every shape-certified GKR call preserves its exact initial and final coefficients. -/
theorem roundTailWords_eq (values equality : ScalarBuffer) (enough : 8 * equality.length ≤ values.length)
    (i : USize) (coeffs : Vector Scalar 4) :
    roundTailWords values equality enough i coeffs = roundTailExactLoop values equality enough i coeffs := by
  unfold roundTailWords
  rw [roundTailWordLoop_eq]
  congr 1
  apply Vector.ext
  intro c hc
  have bound : c < 4 := by simpa only [Vector.size] using hc
  interval_cases c <;> rfl

/-- Native GKR row accumulation stores its coefficient vector once on loop exit. -/
@[csimp] theorem roundTailExactLoop_code : @roundTailExactLoop = @roundTailWords := by
  funext values equality enough i coeffs
  exact (roundTailWords_eq values equality enough i coeffs).symm

/-- Use the complete row-shape certificate once outside the native GKR message loop. -/
def roundTailPackedExact (values equality : ScalarBuffer) : Vector Scalar 4 :=
  if enough : 8 * equality.length ≤ values.length then
    roundTailExactLoop values equality enough 0 #v[zero, zero, zero, zero]
  else roundTailPackedWith pairTail values equality

/-- Eliminating per-child padding checks preserves the complete quartic message on every input shape. -/
theorem roundTailPackedExact_eq (values equality : ScalarBuffer) :
    roundTailPackedExact values equality = roundTailPacked values equality := by
  unfold roundTailPackedExact
  split
  · rw [roundTailExactLoop_eq]
    rfl
  · rfl

/-- Native GKR rows use their shared shape certificate for all nine packed scalar reads. -/
@[csimp] theorem roundTailPacked_code : @roundTailPacked = @roundTailPackedExact := by
  funext values equality
  exact (roundTailPackedExact_eq values equality).symm

/-- Fold the parent coordinate of four interleaved child tables. -/
def foldChildren (values : Array Scalar) (r : CompStark.Sumcheck.Prepared) : Array Scalar :=
  (CompStark.Sumcheck.fold r (values.size / 8) 4
    (Vector.ofFn fun i => values[i.val]!)).toArray

/-- The common terminal point and three claims, with the announced roots. -/
structure GkrResult where
  /-- Push, pull and count roots. -/
  roots : Vector Scalar 3
  /-- Low-variable-first recycled point. -/
  point : Array Scalar
  /-- Three leaf MLE claims. -/
  values : Vector Scalar 3

/-- Private children, sampled parent coordinates and writer at a radix-four GKR round boundary. -/
structure GkrRoundState where
  /-- Three packed four-child tables. -/
  children : Vector ScalarBuffer 3
  /-- Parent coordinates in sampling order. -/
  point : Array Scalar
  /-- Transcript after the sampled prefix. -/
  writer : Writer

/-- Send one normalized quartic block and restrict all three child tables at its sampled challenge. -/
def gkrRound (recycled : Array Scalar) (lambda : Scalar) (state : GkrRoundState) (round : Nat) :
    Except String GkrRoundState := do
  let equality ← ScalarBuffer.ofArray (equalityTable (recycled.extract (round + 1) recycled.size))
  let messages := state.children.map fun tree => roundTailPacked tree equality
  let coeffs := Array.ofFn fun c : Fin 4 =>
    add (messages[0])[c] (mul lambda (add (messages[1])[c] (mul lambda (messages[2])[c])))
  let (r, sampled) := (state.writer.writeAll coeffs).sample
  let shared := CompStark.Sumcheck.prepare r
  return ⟨state.children.map (fun tree => tree.foldChildren shared), state.point.push r, sampled⟩

/-- Complete the ordered parent-coordinate sumcheck of a radix-four GKR layer. -/
def gkrRounds (recycled : Array Scalar) (lambda : Scalar) (count : Nat) (state : GkrRoundState) :
    Except String GkrRoundState :=
  (List.range count).foldlM (gkrRound recycled lambda) state

/-- The shared claim and writer at a product-tree layer boundary. -/
structure GkrLayerState where
  /-- Remaining binary product levels above the leaves. -/
  layer : Nat
  /-- Recycled low-variable-first evaluation point. -/
  point : Array Scalar
  /-- Three claims at the recycled point. -/
  values : Vector Scalar 3
  /-- Transcript after the completed layers. -/
  writer : Writer

/-- Descend one odd binary or even radix-four product layer. -/
def gkrLayer (depth : Nat) (levels : Vector (Array (Array Scalar)) 3) (state : GkrLayerState) :
    Except String GkrLayerState := do
  let (lambda, sampled) := state.writer.sample
  let roundCount := depth - state.layer
  if state.layer % 2 == 1 then
    let tails : Vector (Vector Scalar 2) 3 := Vector.ofFn fun s =>
      let below := (levels[s])[state.layer - 1]!
      #v[below[0]?.getD one, below[1]?.getD one]
    let writer := tails.toArray.foldl (fun w tail => w.writeAll tail.toArray) sampled
    let (r, writer) := writer.sample
    return ⟨state.layer - 1, #[r], Vector.ofFn (fun s => interpolate (tails[s])[0] (tails[s])[1] r), writer⟩
  else
    let children ← (Vector.ofFn fun s : Fin 3 =>
      let explicit := (levels[s])[state.layer - 2]!
      explicit ++ Array.replicate (4 * 2 ^ roundCount - explicit.size) one).mapM ScalarBuffer.ofArray
    let rounds ← gkrRounds state.point lambda roundCount ⟨children, #[], sampled⟩
    let writer := rounds.children.toArray.foldl (fun w tail => w.writeAll tail.toArray) rounds.writer
    let (low, writer) := writer.sample
    let (high, writer) := writer.sample
    let values := Vector.ofFn fun s =>
      let tail := rounds.children[s].toArray
      interpolate (interpolate tail[0]! tail[1]! low) (interpolate tail[2]! tail[3]! low) high
    return ⟨state.layer - 2, #[low, high] ++ rounds.point, values, writer⟩

/-- Execute the complete ordered sequence of product-tree layer descents. -/
def gkrLayers (depth : Nat) (levels : Vector (Array (Array Scalar)) 3) :
    Nat → GkrLayerState → Except String GkrLayerState
  | 0, state => .ok state
  | count + 1, state => do
    let next ← gkrLayer depth levels state
    gkrLayers depth levels count next

/-- Descend the three product trees, sending only one push/pull root. -/
def proveGkr (depth : Nat) (leaves : Vector (Array Scalar) 3) (writer : Writer) :
    Except String (GkrResult × Writer) := do
  if leaves.toArray.any (fun values => 2 ^ depth < values.size) then
    throw "leaf prefix exceeds the announced tree depth"
  let levels : Vector (Array (Array Scalar)) 3 := leaves.map (productTree depth)
  let roots : Vector Scalar 3 := Vector.ofFn fun s => (((levels[s])[depth]!)[0]?).getD one
  unless equal roots[0] roots[1] do throw "unbalanced push/pull product"
  let state ← gkrLayers depth levels ((depth + 1) / 2)
    ⟨depth, #[], roots, writer.writeAll #[roots[0], roots[2]]⟩
  return (⟨roots, state.point, state.values⟩, state.writer)

end LeanVmSecurity.Prover.Bus
