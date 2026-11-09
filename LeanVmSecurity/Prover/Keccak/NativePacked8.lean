/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.NativeKernel
public import LeanVmSecurity.Prover.Keccak.Fold8

/-! Transposed factor scratch for eight consecutive Keccak bit positions. -/
set_option maxRecDepth 32768
@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open LeanVmSecurity.Keccak BF64
open LeanVmSecurity.Prover.Bus (Scalar8)

/-- Machine-indexed endpoint rows preserve the scalar specification at every starting position. -/
theorem packRowEndpointsNative_scalar_eq (table : PackedE) (weights constants : Array W) (row : Nat)
    (bound : 3200*row+3200 ≤ table.size) (j : USize)
    (z0 z1 z2 i0 i1 i2 : UInt64) :
    packRowEndpointsNative table weights constants row bound j z0 z1 z2 i0 i1 i2 =
      packRowEndpoints table weights constants row j.toNat z0 z1 z2 i0 i1 i2 := by
  rw [packRowEndpointsNative,packRowEndpoints]
  have hn : (1600 : USize).toNat = 1600 :=
    USize.toNat_ofNat_of_lt (lt_of_lt_of_le (by decide) USize.le_size)
  by_cases hj : j.toNat < 1600
  · have hj' : j < 1600 := by simpa only [USize.lt_iff_toNat_lt,hn] using hj
    rw [dite_eq_left hj',dite_eq_left hj]
    simp only [packShifts,Array.uget,Array.getElem_ofFn]
    have hs (k : Nat) : shift j.toNat k < 1600 := (Gkr.along ⟨j.toNat,hj⟩ k).isLt
    have h0 : 3200*row+shift j.toNat 1 < table.size := by have := hs 1; omega
    have h1 : 3200*row+1600+shift j.toNat 1 < table.size := by have := hs 1; omega
    have h2 : 3200*row+shift j.toNat 2 < table.size := by have := hs 2; omega
    have h3 : 3200*row+1600+shift j.toNat 2 < table.size := by have := hs 2; omega
    simp only [PackedE.get,h0,h1,h2,h3,dite_eq_left]
    rw [packRowEndpointsNative_scalar_eq]
    have next : (j+1).toNat = j.toNat+1 := by
      rw [USize.toNat_add,USize.toNat_one]
      change (j.toNat+1)%USize.size = j.toNat+1
      rw [Nat.mod_eq_of_lt (by have := USize.le_size; omega)]
    rw [next]
  · have hj' : ¬j < 1600 := by simpa only [USize.lt_iff_toNat_lt,hn] using hj
    rw [dite_eq_right hj',dite_eq_right hj]
termination_by 1600-j.toNat
decreasing_by
  rw [USize.toNat_add,USize.toNat_one]
  change 1600-((j.toNat+1)%USize.size) < 1600-j.toNat
  rw [Nat.mod_eq_of_lt (by have := USize.le_size; omega)]
  omega

/-- Four transposed nonlinear factors and the claim's two position vectors. -/
structure PackFactors8 where
  /-- Low first factor. -/
  b : Scalar8
  /-- First factor's slope. -/
  db : Scalar8
  /-- Low second factor. -/
  c : Scalar8
  /-- Second factor's slope. -/
  dc : Scalar8
  /-- Position weights. -/
  weights : Scalar8
  /-- Affine constants. -/
  constants : Scalar8

/-- Load the four nonlinear factor vectors of eight adjacent bit positions. -/
def loadPackFactors8 (table : PackedE) (weights constants : Array W) (row first block : Nat) : PackFactors8 :=
  let positions := Vector.ofFn fun lane : Fin 8 =>
    if first+block*8+lane.val < 1600 then first+block*8+lane.val else 0
  let shifts1 := Vector.ofFn fun lane : Fin 8 => shift positions[lane] 1
  let shifts2 := Vector.ofFn fun lane : Fin 8 => shift positions[lane] 2
  let b := Scalar8.ofFn fun lane => table.get (3200*row+shifts1[lane])
  let c := Scalar8.ofFn fun lane => table.get (3200*row+shifts2[lane])
  ⟨b,Scalar8.ofFn (fun lane => WordExt3.add (b.get lane) (table.get (3200*row+1600+shifts1[lane]))),
    c,Scalar8.ofFn (fun lane => WordExt3.add (c.get lane) (table.get (3200*row+1600+shifts2[lane]))),
    Scalar8.ofFn (fun lane => weights[positions[lane]]!),Scalar8.ofFn (fun lane => constants[positions[lane]]!)⟩

/-- Accumulate the constant and leading coefficients from one transposed scratch lane. -/
@[inline] def packEndpointLane8 (packed : PackFactors8) (lane : Fin 8) (state : W × W) : W × W :=
  let q0 := WordExt3.add (WordExt3.mul (packed.weights.get lane) (packed.b.get lane)) (packed.constants.get lane)
  let q1 := WordExt3.mul (packed.weights.get lane) (packed.db.get lane)
  (WordExt3.add state.1 (WordExt3.mul q0 (packed.c.get lane)),
    WordExt3.add state.2 (WordExt3.mul q1 (packed.dc.get lane)))

/-- One scalar specification update for a pack endpoint row. -/
@[inline] def packEndpointStep (table : PackedE) (weights constants : Array W) (row : Nat)
    (state : W × W) (j : Nat) : W × W :=
  let b := table.get (3200*row+shift j 1)
  let db := WordExt3.add b (table.get (3200*row+1600+shift j 1))
  let c := table.get (3200*row+shift j 2)
  let dc := WordExt3.add c (table.get (3200*row+1600+shift j 2))
  let q0 := WordExt3.add (WordExt3.mul weights[j]! b) constants[j]!
  let q1 := WordExt3.mul weights[j]! db
  (WordExt3.add state.1 (WordExt3.mul q0 c),WordExt3.add state.2 (WordExt3.mul q1 dc))

/-- The scalar endpoint specification is the complete ordered suffix of position updates. -/
theorem packRowEndpoints_as_fold (table : PackedE) (weights constants : Array W) (row j : Nat)
    (z0 z1 z2 i0 i1 i2 : UInt64) :
    packRowEndpoints table weights constants row j z0 z1 z2 i0 i1 i2 =
      (List.range' j (1600-j)).foldl (packEndpointStep table weights constants row)
        (⟨⟨z0⟩,⟨z1⟩,⟨z2⟩⟩,⟨⟨i0⟩,⟨i1⟩,⟨i2⟩⟩) := by
  rw [packRowEndpoints]
  split
  · rename_i bound
    have remaining : 1600-j = (1600-(j+1))+1 := by omega
    rw [remaining,List.range'_succ,List.foldl_cons]
    exact packRowEndpoints_as_fold table weights constants row (j+1) _ _ _ _ _ _
  · rename_i bound
    simp only [Nat.sub_eq_zero_of_le (by omega : 1600 ≤ j),List.range'_zero,List.foldl_nil]
termination_by 1600-j

/-- Pack endpoints from one transposed factor-scratch load per eight positions. -/
def packRowEndpointsEight (table : PackedE) (weights constants : Array W) (row : Nat)
    (_bound : 3200*row+3200 ≤ table.size) (j : USize)
    (z0 z1 z2 i0 i1 i2 : UInt64) : W × W :=
  foldEightLoaded (1600-j.toNat) (loadPackFactors8 table weights constants row j.toNat)
    packEndpointLane8 (⟨⟨z0⟩,⟨z1⟩,⟨z2⟩⟩,⟨⟨i0⟩,⟨i1⟩,⟨i2⟩⟩)

/-- Transposed factor scratch preserves the entire endpoint pair from every starting position. -/
theorem packRowEndpointsEight_eq (table : PackedE) (weights constants : Array W) (row : Nat)
    (bound : 3200*row+3200 ≤ table.size) (j : USize)
    (z0 z1 z2 i0 i1 i2 : UInt64) :
    packRowEndpointsEight table weights constants row bound j z0 z1 z2 i0 i1 i2 =
      packRowEndpointsNative table weights constants row bound j z0 z1 z2 i0 i1 i2 := by
  rw [packRowEndpointsNative_scalar_eq,packRowEndpoints_as_fold]
  unfold packRowEndpointsEight
  have lanes : ∀ block lane (bound : block*8+lane.val < 1600-j.toNat) state,
      packEndpointLane8 (loadPackFactors8 table weights constants row j.toNat block) lane state =
        packEndpointStep table weights constants row state (j.toNat+(block*8+lane.val)) := by
    intro block lane bound state
    have position : j.toNat+(block*8+lane.val) < 1600 := by omega
    simp only [packEndpointLane8,loadPackFactors8,Scalar8.get_ofFn,Fin.getElem_fin,Vector.getElem_ofFn,
      packEndpointStep,ite_eq_left position,Nat.add_assoc]
  rw [foldEightLoaded_eq _ _ _ (fun state i => packEndpointStep table weights constants row state (j.toNat+i.val)) lanes]
  rw [foldFinRange (1600-j.toNat) (fun state i => packEndpointStep table weights constants row state (j.toNat+i))]
  rw [← List.foldl_map]
  congr 1
  exact List.range'_eq_map_range.symm

/-- Native pack rows consume transposed eight-position factor closures. -/
@[csimp] theorem packRowEndpointsNative_code : @packRowEndpointsNative = @packRowEndpointsEight := by
  funext table weights constants row bound j z0 z1 z2 i0 i1 i2
  exact (packRowEndpointsEight_eq table weights constants row bound j z0 z1 z2 i0 i1 i2).symm

end LeanVmSecurity.Prover.Keccak
