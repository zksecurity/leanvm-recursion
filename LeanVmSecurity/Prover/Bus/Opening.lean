/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Gkr
public import LeanVmSecurity.Prover.Bus.PreparedForm

/-! Packed terminal column evaluation using the shared sumcheck challenge maps. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open CompStark.Sumcheck
set_option backward.isDefEq.respectTransparency false

/-- Restrict a low-first dense scalar table completely. -/
def mle (values : Array Scalar) (point : Array Scalar) : Scalar := Id.run do
  let mut values := values
  for r in point do
    values := Array.ofFn fun i : Fin (values.size / 2) => interpolate values[2 * i.val]! values[2 * i.val + 1]! r
  return values[0]!

/-- Base-field columns evaluate through the same low-variable restriction. -/
def mleBase (values : Array BF64.Word) (point : Array Scalar) : Scalar := mle (values.map base) point

/-- Restrict a dense scalar table using challenges prepared once for all columns. -/
def mlePrepared (values : Array Scalar) (point : Array CompStark.Sumcheck.Prepared) : Scalar := Id.run do
  let mut values := values
  for r in point do
    values := Array.ofFn fun i : Fin (values.size / 2) => r.interpolate values[2 * i.val]! values[2 * i.val + 1]!
  return values[0]!

/-- Shared preparation preserves the complete multilinear evaluation, at every input shape. -/
theorem mlePrepared_eq (values : Array Scalar) (point : Array Scalar) :
    mlePrepared values (point.map CompStark.Sumcheck.prepare) = mle values point := by
  have hi (r a b : Scalar) : (CompStark.Sumcheck.prepare r).interpolate a b = interpolate a b r := by
    simp only [CompStark.Sumcheck.Prepared.interpolate, CompStark.Sumcheck.prepared_mul_eq]
    rfl
  simp only [mlePrepared, mle, Array.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, Array.foldl_map, hi]

/-- Base-field terminal columns share the same prepared challenge maps. -/
def mleBasePrepared (values : Array BF64.Word) (point : Array CompStark.Sumcheck.Prepared) : Scalar :=
  mlePrepared (values.map base) point

/-- The prepared mixed path equals the reference base-column opening. -/
theorem mleBasePrepared_eq (values : Array BF64.Word) (point : Array Scalar) :
    mleBasePrepared values (point.map CompStark.Sumcheck.prepare) = mleBase values point :=
  mlePrepared_eq (values.map base) point

/-- Retain the packed column while binding its next low variable. -/
def foldOpening (buffer : ScalarBuffer) (r : Prepared) : ScalarBuffer :=
  ⟨buffer.length / 2 * 1,
    foldPacked r (buffer.length / 2) 1 buffer.length buffer.data buffer.bounded (by omega),
    by have := buffer.bounded; omega⟩

/-- The packed opening restriction preserves the entire scalar-array restriction. -/
theorem foldOpening_refines (buffer : ScalarBuffer) (r : Prepared) :
    (foldOpening buffer r).toArray =
      Array.ofFn (fun i : Fin (buffer.toArray.size / 2) =>
        r.interpolate buffer.toArray[2 * i.val]! buffer.toArray[2 * i.val + 1]!) := by
  have h := foldPacked_toArray r (buffer.length / 2) 1 buffer.length buffer.data buffer.bounded (by omega)
  change (foldOpening buffer r).toArray = _ at h
  rw [h]
  simp only [fold, Vector.toArray_ofFn, Vector.getElem_ofFn,
    Nat.mul_one, Nat.div_one, Nat.mod_one, Nat.add_zero]
  apply Array.ext
  · simp only [Array.size_ofFn, ScalarBuffer.size_toArray, Nat.mul_one]
  · intro i hi hj
    simp only [Array.getElem_ofFn]
    rfl

/-- Bind all prepared coordinates without unpacking intermediate columns. -/
def packedOpening (buffer : ScalarBuffer) (point : Array Prepared) : Scalar :=
  (point.foldl foldOpening buffer).getD 0 zero

/-- Complete packed terminal evaluation equals the reference column evaluator. -/
theorem packedOpening_refines (buffer : ScalarBuffer) (point : Array Prepared) :
    packedOpening buffer point = mlePrepared buffer.toArray point := by
  have h := Array.foldl_hom ScalarBuffer.toArray (xs := point) (init := buffer)
    (g₁ := foldOpening) (g₂ := fun values r => Array.ofFn fun i : Fin (values.size / 2) =>
      r.interpolate values[2 * i.val]! values[2 * i.val + 1]!)
    (fun b r => (foldOpening_refines b r).symm)
  simp only [packedOpening, ScalarBuffer.getD_refines, mlePrepared,
    Array.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [← h]
  simp only [show (0 : USize).toNat = 0 from rfl, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?]
  rfl

/-- Materialize a base column directly in packed storage and evaluate it. -/
def columnOpening (rows : Array (Array BF64.Word)) (column : Nat) (point : Array Prepared) :
    Except String Scalar :=
  if hn : 8 * rows.size < USize.size then
    .ok (packedOpening ⟨rows.size, fillScalars rows.size hn (fun i hi => base ((rows.uget i hi)[column]?.getD ⟨0⟩)), hn⟩ point)
  else .error "terminal column exceeds the native address space"

/-- Every successful packed terminal opening equals the mixed scalar reference. -/
theorem columnOpening_refines (rows : Array (Array BF64.Word)) (column : Nat)
    (point : Array Prepared) (value : Scalar) (h : columnOpening rows column point = .ok value) :
    value = mleBasePrepared (rows.map fun row => row[column]!) point := by
  unfold columnOpening at h
  split at h
  · cases h
    rw [packedOpening_refines]
    unfold mleBasePrepared
    congr 1
    apply Array.ext
    · simp only [ScalarBuffer.size_toArray, Array.size_map]
    · intro i hi hj
      have hn := ‹8 * rows.size < USize.size›
      have hirow : i < rows.size := by simpa only [Array.size_map] using hj
      have hu : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by omega)
      simp only [ScalarBuffer.toArray, PackedScalars.toArray, Array.getElem_ofFn]
      rw [fillScalars_read]
      simp only [Array.uget, hu, Array.getElem_map, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
      rfl
  · cases h

/-- Boundary base columns use the same packed evaluator and shared challenge maps. -/
def baseOpening (values : Array BF64.Word) (point : Array Prepared) : Except String Scalar :=
  if hn : 8 * values.size < USize.size then
    .ok (packedOpening ⟨values.size, fillScalars values.size hn (fun i hi => base (values.uget i hi)), hn⟩ point)
  else .error "boundary column exceeds the native address space"

/-- Every successful packed boundary opening equals the complete mixed reference evaluator. -/
theorem baseOpening_refines (values : Array BF64.Word) (point : Array Prepared)
    (value : Scalar) (h : baseOpening values point = .ok value) :
    value = mleBasePrepared values point := by
  unfold baseOpening at h
  split at h
  · cases h
    rw [packedOpening_refines]
    unfold mleBasePrepared
    congr 1
    apply Array.ext
    · simp only [ScalarBuffer.size_toArray, Array.size_map]
    · intro i hi hj
      have hn := ‹8 * values.size < USize.size›
      have hirow : i < values.size := by simpa only [Array.size_map] using hj
      have hu : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by omega)
      simp only [ScalarBuffer.toArray, PackedScalars.toArray, Array.getElem_ofFn]
      rw [fillScalars_read]
      simp only [Array.uget, hu, Array.getElem_map]
  · cases h

end LeanVmSecurity.Prover.Bus
