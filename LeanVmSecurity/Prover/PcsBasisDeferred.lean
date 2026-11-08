/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsBasisReady

/-! Projected lane challenges with one materialization of the retained witness. -/
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus CompStark.Pcs
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
attribute [local irreducible] WordExt3.toField Word.toField

/-- Run the small matrices and retain their challenges without visiting the full witness. -/
def basisLaneChallenges (terms count : Nat) (a p : Array Scalar) (writer : Keccak.Writer) :
    Array Scalar × Keccak.Writer × Vector Scalar count :=
  match count with
  | 0 => (a, writer, #v[])
  | count+1 =>
    let (r, next) := writer.sample
    let a := foldMatrix terms a r
    let p := foldMatrix terms p r
    let next := if count = 0 then next else next.writeAll (round p a terms)
    let (a, writer, rs) := basisLaneChallenges terms count a p next
    (a, writer, Vector.ofFn (Fin.cons r (fun i => rs[i])))
termination_by structural count

/-- Contract original lane rows once using shared prepared equality weights. -/
def materializeLanes (vars count : Nat) (table : Array Scalar) (rs : Vector Scalar count) : Array Scalar :=
  let weights : Vector Scalar (2^count) :=
    (equalityTable rs.toArray).toVector.cast (by rw [equalityTable_size, Vector.size_toArray])
  let maps := weights.map CompStark.Sumcheck.prepare
  (Vector.ofFn fun x : Fin (2^vars) => sumExt (2^count) fun lane =>
    maps[lane].mul table[lane.val*2^vars+x.val]!).toArray

/-- One-pass contraction has exactly one complete residual lane. -/
theorem materializeLanes_size (vars count : Nat) (table : Array Scalar) (rs : Vector Scalar count) :
    (materializeLanes vars count table rs).size = 2^vars := by
  simp only [materializeLanes, Vector.size_toArray]

/-- Equality weights contract the original table at the full retained lane challenge. -/
theorem materializeLanes_refines (vars count : Nat) (table : Array Scalar) (rs : Vector Scalar count) :
    arrayTable vars (materializeLanes vars count table rs) =
      Whir.restrict (blockedTable count vars table) (fun i => rs[i].toField) := by
  funext u
  unfold arrayTable materializeLanes
  rw [getElem!_pos _ _ (by simpa only [Vector.size_toArray] using
    (LeanVmSecurity.Pcs.cubeIndex vars u).isLt)]
  simp only [Vector.getElem_toArray, Vector.getElem_ofFn, sumExt_toField]
  unfold Whir.restrict
  rw [← (LeanVmSecurity.Pcs.cubeEquiv count).sum_comp]
  apply Finset.sum_congr rfl
  intro lane _
  have valid : lane.val < (equalityTable rs.toArray).size := by
    rw [equalityTable_size, Vector.size_toArray]
    exact lane.isLt
  simp only [Fin.getElem_fin, Vector.getElem_map, Vector.getElem_cast]
  rw [CompStark.Sumcheck.prepared_mul_eq, WordExt3.toField_mul]
  have weights := congrFun (equality_arrayTable count rs.toArray (Vector.size_toArray rs))
    (LeanVmSecurity.Pcs.cubeEquiv count lane)
  have index : LeanVmSecurity.Pcs.cubeIndex count (LeanVmSecurity.Pcs.cubeEquiv count lane) = lane :=
    (LeanVmSecurity.Pcs.cubeEquiv count).symm_apply_apply lane
  simp only [arrayTable, index] at weights
  change (equalityTable rs.toArray)[lane.val].toField * _ = _
  rw [← getElem!_pos _ lane.val valid, weights]
  simp only [blockedTable_append, index]
  congr 2
  funext i
  rw [getElem!_pos _ i.val (by simpa only [Vector.size_toArray] using i.isLt)]
  rfl

/-- The small driver retains the reference final weight, writer and restricted witness. -/
theorem basisLaneChallenges_refines {vars terms : Nat}
    (lift : Vector Scalar terms → Vector Scalar (2^vars)) (count : Nat)
    (a p table : Array Scalar) (writer : Keccak.Writer)
    (size : table.size = 2^(count+vars)) :
    let small := basisLaneChallenges terms count a p writer
    let full := basisAdvanceLift lift count a p table writer
    full.2.1 = (lift (Vector.ofFn fun i => small.1[i.val]!)).toArray ∧
    full.2.2 = small.2.1 ∧ full.1.size = 2^vars ∧
    arrayTable vars full.1 = Whir.restrict (blockedTable count vars table)
      (fun i => small.2.2[i].toField) := by
  induction count generalizing a p table writer with
  | zero =>
    simp only [basisLaneChallenges.eq_1, basisAdvanceLift.eq_1, Nat.zero_add] at size ⊢
    refine ⟨trivial, trivial, size, ?_⟩
    have empty : (fun i : Fin 0 => (#v[] : Vector Scalar 0)[i].toField) = Fin.elim0 := by
      funext i; exact i.elim0
    rw [empty, Whir.restrict_zero, blockedTable_zero]
  | succ count ih =>
    have nextSize : (foldMatrix (2^vars) table writer.sample.1).size = 2^(count+vars) := by
      rw [pow_add] at size ⊢
      exact foldMatrix_size count (2^vars) table _ (Nat.two_pow_pos vars) size
    have h := ih (foldMatrix terms a writer.sample.1) (foldMatrix terms p writer.sample.1)
      (foldMatrix (2^vars) table writer.sample.1)
      (if count = 0 then writer.sample.2 else writer.sample.2.writeAll
        (round (foldMatrix terms p writer.sample.1) (foldMatrix terms a writer.sample.1) terms)) nextSize
    simp only [basisLaneChallenges.eq_2, basisAdvanceLift.eq_2]
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    rw [h.2.2.2]
    rw [foldMatrix_eq, blocked_fold_table count vars table #[] size,
      Whir.restrict_foldMessageOne]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [Fin.getElem_fin, Vector.getElem_ofFn] <;> rfl

/-- Materialize the witness after all six projected lane challenges. -/
def factoredLaneRoundsDeferred {vars : Nat} (basis : OpeningBasis vars) (writer : Keccak.Writer) :
    Array Scalar × Array Scalar × Keccak.Writer :=
  let small := basisLaneChallenges basis.terms 6 basis.coefficients basis.projections
    (writer.writeAll (round basis.projections basis.coefficients basis.terms))
  let table := materializeLanes vars 6 basis.table small.2.2
  let weight := (basis.lift (Vector.ofFn fun i => small.1[i.val]!)).toArray
  (table, weight, small.2.1.writeAll (round table weight 1))

/-- Deferred lane materialization preserves both tables and every transcript byte. -/
@[csimp] theorem factoredLaneRoundsLift_code :
    @factoredLaneRoundsLift = @factoredLaneRoundsDeferred := by
  funext vars basis writer
  have h := basisLaneChallenges_refines basis.lift 6 basis.coefficients basis.projections
    basis.table (writer.writeAll (round basis.projections basis.coefficients basis.terms)) basis.table_size
  dsimp only at h
  have tableEq := blockedTable_injective 0 vars
    (basisAdvanceLift basis.lift 6 basis.coefficients basis.projections basis.table
      (writer.writeAll (round basis.projections basis.coefficients basis.terms))).1
    (materializeLanes vars 6 basis.table (basisLaneChallenges basis.terms 6 basis.coefficients
      basis.projections (writer.writeAll (round basis.projections basis.coefficients basis.terms))).2.2)
    (by simpa only [Nat.zero_add] using h.2.2.1)
    (by simp only [materializeLanes_size, Nat.zero_add])
  have same := h.2.2.2.trans (materializeLanes_refines vars 6 basis.table _).symm
  have tables := tableEq (by
    have casted := congrArg (Whir.castTable (Nat.zero_add vars).symm) same
    rw [← blockedTable_zero, ← blockedTable_zero, Whir.castTable_inverse,
      Whir.castTable_inverse] at casted
    exact casted)
  simp only [factoredLaneRoundsLift, factoredLaneRoundsDeferred, tables, h.1, h.2.1]

end LeanVmSecurity.Prover.PcsNative
