/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsBasisDeferred
public import CompStark.Pcs.MixedDot

/-! Shared packed mixed contraction of the initial base-field witness lanes. -/
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus CompStark.Pcs
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
attribute [local irreducible] WordExt3.toField Word.toField

/-- Contract base-field lane rows with a single retained packed-weight plan. -/
def materializeWordLanes (vars count : Nat) (table : Vector Scalar (2^count*2^vars))
    (rs : Vector Scalar count) : Array Scalar :=
  let weights : Vector Scalar (2^count) :=
    (equalityTable rs.toArray).toVector.cast (by rw [equalityTable_size, Vector.size_toArray])
  let plan := prepareMixedDot weights
  (Vector.ofFn fun x : Fin (2^vars) => dotMixedPlan plan
    (fun lane => table[basisAddress lane x].c0)).toArray

/-- Base-field contraction retains the reference mixed sum at every coordinate. -/
theorem materializeWordLanes_eq (vars count : Nat) (table : Array Scalar)
    (rs : Vector Scalar count)
    (binary : ∀ i : Fin (2^count*2^vars), table[i.val]! = base (table[i.val]!).c0) :
    materializeWordLanes vars count (Vector.ofFn fun i => table[i.val]!) rs =
      materializeLanes vars count table rs := by
  apply Array.ext
  · simp only [materializeWordLanes, materializeLanes, Vector.size_toArray]
  · intro x hx hy
    apply WordExt3.toField_injective
    simp only [materializeWordLanes, materializeLanes, Vector.getElem_toArray, Vector.getElem_ofFn]
    rw [dotMixedPlan_refines, sumExt_toField]
    apply Finset.sum_congr rfl
    intro lane _
    simp only [Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn,
      CompStark.Sumcheck.prepared_mul_eq, WordExt3.toField_mul]
    apply congrArg (HMul.hMul _)
    simpa only [base_toField, basisAddress, CompPoly.Extension.Ext.algebraMap_eq_ofBase, ofK] using
      (congrArg WordExt3.toField (binary
        (basisAddress lane ⟨x, by simpa only [materializeWordLanes, Vector.size_toArray] using hx⟩))).symm

/-- Select the exact base-field contraction when every retained input has zero extension limbs. -/
def materializeLanesShared (vars count : Nat) (table : Array Scalar) (rs : Vector Scalar count) : Array Scalar :=
  let inputs : Vector Scalar (2^count*2^vars) := Vector.ofFn fun i => table[i.val]!
  if inputs.all (fun a => a.c1.val == 0 && a.c2.val == 0) then
    materializeWordLanes vars count inputs rs
  else
    let weights : Vector Scalar (2^count) :=
      (equalityTable rs.toArray).toVector.cast (by rw [equalityTable_size, Vector.size_toArray])
    let maps := weights.map CompStark.Sumcheck.prepare
    (Vector.ofFn fun x : Fin (2^vars) => sumExt (2^count) fun lane =>
      maps[lane].mul table[lane.val*2^vars+x.val]!).toArray

/-- Shared packed mixed materialization agrees with contraction on arbitrary extension tables. -/
@[csimp] theorem materializeLanes_code : @materializeLanes = @materializeLanesShared := by
  funext vars count table rs
  unfold materializeLanesShared
  dsimp only
  split
  · rename_i h
    symm
    apply materializeWordLanes_eq
    intro i
    have hi := Vector.all_eq_true.mp h i.val i.isLt
    simp only [Vector.getElem_ofFn, Bool.and_eq_true, beq_iff_eq] at hi
    rcases ht : table[i.val]! with ⟨a, ⟨b⟩, ⟨c⟩⟩
    simp only [ht] at hi
    rcases hi with ⟨rfl,rfl⟩
    rfl
  · rfl

/-- Materialize the retained base witness through the shared packed mixed lane contraction. -/
def factoredLaneRoundsShared {vars : Nat} (basis : OpeningBasis vars) (writer : Keccak.Writer) :
    Array Scalar × Array Scalar × Keccak.Writer :=
  let small := basisLaneChallenges basis.terms 6 basis.coefficients basis.projections
    (writer.writeAll (round basis.projections basis.coefficients basis.terms))
  let table := materializeLanesShared vars 6 basis.table small.2.2
  let weight := (basis.lift (Vector.ofFn fun i => small.1[i.val]!)).toArray
  (table, weight, small.2.1.writeAll (round table weight 1))

/-- Shared base-witness contraction preserves every deferred lane result and transcript byte. -/
@[csimp] theorem factoredLaneRoundsDeferred_code :
    @factoredLaneRoundsDeferred = @factoredLaneRoundsShared := by
  funext vars basis writer
  simp only [factoredLaneRoundsDeferred, factoredLaneRoundsShared, ← materializeLanes_code]

end LeanVmSecurity.Prover.PcsNative
