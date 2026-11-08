/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.GkrKernel

/-! Certified contiguous identity runs and their restriction to adjacent row pairs. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus

/-- A half-open row interval whose predicate holds at every retained row. -/
structure IdentityRun (identity : Nat → Prop) where
  /-- First row of the interval. -/
  first : Nat
  /-- Exclusive upper row bound. -/
  stop : Nat
  /-- Every row in the interval has the tracked property. -/
  valid : ∀ row, first ≤ row → row < stop → identity row

/-- Extend the latest contiguous run or start a singleton run at the current row. -/
def IdentityRun.insert {identity : Nat → Prop} (row : Nat) (h : identity row) :
    List (IdentityRun identity) → List (IdentityRun identity)
  | [] => [⟨row,row+1,fun i low high => by
      have same : i = row := by omega
      simpa only [same] using h⟩]
  | run::rest =>
    if adjacent : run.stop = row then
      ⟨run.first,row+1,fun i low high => by
        by_cases earlier : i < row
        · exact run.valid i low (by omega)
        · have same : i = row := by omega
          simpa only [same] using h⟩::rest
    else ⟨row,row+1,fun i low high => by
      have same : i = row := by omega
      simpa only [same] using h⟩::run::rest

/-- Discover maximal identity runs once while scanning the original row table. -/
def identityRuns (identity : Nat → Prop) [DecidablePred identity] (rows : Nat) : List (IdentityRun identity) :=
  (Fin.foldl rows (fun runs i => if h : identity i.val then IdentityRun.insert i.val h runs else runs) []).reverse

/-- Pair indices whose two adjacent rows lie inside one certified run. -/
def IdentityRun.coarsen {identity : Nat → Prop} (run : IdentityRun identity) :
    IdentityRun (fun row => identity (2*row) ∧ identity (2*row+1)) :=
  ⟨(run.first+1)/2,run.stop/2,fun row low high =>
    ⟨run.valid (2*row) (by omega) (by omega),run.valid (2*row+1) (by omega) (by omega)⟩⟩

/-- A tracked run may be transported through an exact row restriction theorem. -/
def IdentityRun.map {identity next : Nat → Prop} (run : IdentityRun identity)
    (preserves : ∀ row, identity row → next row) : IdentityRun next :=
  ⟨run.first,run.stop,fun row low high => preserves row (run.valid row low high)⟩

/-- Search retained intervals by their row bounds without traversing unrelated runs. -/
def searchIdentityRuns {identity : Nat → Prop} (runs : Array (IdentityRun identity))
    (row first stop : Nat) : Bool :=
  if range : first < stop then
    let middle := (first+stop)/2
    if bound : middle < runs.size then
      let run := runs[middle]
      if row < run.first then searchIdentityRuns runs row first middle
      else if row < run.stop then true
      else searchIdentityRuns runs row (middle+1) stop
    else false
  else false
termination_by stop-first

/-- Every successful interval search supplies the certified row predicate. -/
theorem searchIdentityRuns_valid {identity : Nat → Prop} (runs : Array (IdentityRun identity))
    (row first stop : Nat) (member : searchIdentityRuns runs row first stop = true) : identity row := by
  fun_induction searchIdentityRuns runs row first stop with
  | case1 first stop range middle bound run left ih => exact ih member
  | case2 first stop range middle bound run left inside => exact run.valid row (by omega) inside
  | case3 first stop range middle bound run left outside ih => exact ih member
  | case4 first stop range middle bound => simp only [Bool.false_eq_true] at member
  | case5 first stop range => simp only [Bool.false_eq_true] at member

/-- Whether the row belongs to a retained interval in the ordered run array. -/
def inIdentityRuns {identity : Nat → Prop} (runs : Array (IdentityRun identity)) (row : Nat) : Bool :=
  searchIdentityRuns runs row 0 runs.size

/-- Run membership supplies the tracked row property without re-reading the row. -/
theorem inIdentityRuns_valid {identity : Nat → Prop} (runs : Array (IdentityRun identity)) (row : Nat)
    (member : inIdentityRuns runs row = true) : identity row :=
  searchIdentityRuns_valid runs row 0 runs.size member

/-- All four child columns of an identity row in the packed product-tree state. -/
def identityRow (values : ScalarBuffer) (row : Nat) : Prop :=
  ∀ child : Fin 4, values.getD (4*row+child.val).toUSize one = one

/-- Identity-row detection compares four complete extension values. -/
instance (values : ScalarBuffer) : DecidablePred (identityRow values) := fun row =>
  inferInstanceAs (Decidable (∀ child : Fin 4, values.getD (4*row+child.val).toUSize one = one))

/-- Detect a layer's contiguous identity rows before its first message. -/
def layerIdentityRuns (values : ScalarBuffer) : List (IdentityRun (identityRow values)) :=
  identityRuns (identityRow values) (values.length/4)

/-- Two identity child rows form one identity eight-coordinate input pair. -/
theorem identityRow_pair (values : ScalarBuffer) (row : Nat)
    (lo : identityRow values (2*row)) (hi : identityRow values (2*row+1)) (c : Fin 8) :
    values.getD (8*row+c.val).toUSize one = one := by
  by_cases low : c.val < 4
  · have h := lo ⟨c.val,low⟩
    have same : 4*(2*row)+c.val = 8*row+c.val := by omega
    simpa only [identityRow,same] using h
  · have h := hi ⟨c.val-4,by have := c.isLt; omega⟩
    have same : 4*(2*row+1)+(c.val-4) = 8*row+c.val := by omega
    simpa only [identityRow,same] using h

/-- A machine-indexed child read at an identity pair requires no packed memory access. -/
theorem identityRow_pair_machine (values : ScalarBuffer) (row : USize)
    (lo : identityRow values (2*row.toNat)) (hi : identityRow values (2*row.toNat+1)) (c : Fin 8) :
    values.getD (8*row+c.val.toUSize) one = one := by
  have h := identityRow_pair values row.toNat lo hi c
  simpa only [Nat.toUSize,USize.ofNat_add,USize.ofNat_mul,USize.ofNat_toNat,show USize.ofNat 8 = (8 : USize) from rfl] using h

/-- Identity endpoints remain the identity under every prepared affine restriction. -/
theorem interpolate_one (r : CompStark.Sumcheck.Prepared) : r.interpolate one one = one := by
  apply BF64.WordExt3.toField_injective
  simp only [CompStark.Sumcheck.Prepared.interpolate,BF64.WordExt3.toField_add,
    r.mul_correct,BF64.WordExt3.toField_mul,one_toField,CharTwo.add_self_eq_zero,mul_zero,add_zero]

/-- A bounded logical packed read agrees with the corresponding optional array coordinate. -/
theorem getD_nat (values : ScalarBuffer) (index : Nat) (bound : index < USize.size) :
    values.getD index.toUSize one = (values.toArray[index]?).getD one := by
  rw [ScalarBuffer.getD_refines,USize.toNat_ofNat_of_lt' bound]

/-- Restricting two tracked identity rows preserves all four output children. -/
theorem identityRow_fold (values : ScalarBuffer) (r : CompStark.Sumcheck.Prepared) (row : Nat)
    (bound : row < values.length/8) (lo : identityRow values (2*row))
    (hi : identityRow values (2*row+1)) : identityRow (values.foldChildren r) row := by
  intro c
  have cb := c.isLt
  have indexBound : 4*row+c.val < (values.foldChildren r).length := by
    change 4*row+c.val < values.length/8*4
    omega
  have address : 4*row+c.val < USize.size := by
    have := (values.foldChildren r).bounded
    omega
  rw [getD_nat _ _ address,ScalarBuffer.foldChildren_refines]
  rw [Array.getElem?_eq_getElem (by simp only [Vector.size_toArray]; omega)]
  simp only [Option.getD_some,Vector.getElem_toArray,CompStark.Sumcheck.fold,Vector.getElem_ofFn]
  have quotient : (4*row+c.val)/4 = row := by omega
  have remainder : (4*row+c.val)%4 = c.val := by omega
  simp only [quotient,remainder]
  have l := lo c
  have h := hi c
  have lb : 4*(2*row)+c.val < values.length := by omega
  have hb : 4*(2*row+1)+c.val < values.length := by omega
  rw [getD_nat _ _ (by have := values.bounded; omega),
    Array.getElem?_eq_getElem (by simpa only [ScalarBuffer.size_toArray] using lb)] at l
  rw [getD_nat _ _ (by have := values.bounded; omega),
    Array.getElem?_eq_getElem (by simpa only [ScalarBuffer.size_toArray] using hb)] at h
  have l' : values.toArray[2*row*4+c.val]! = one := by
    rw [getElem!_pos values.toArray (2*row*4+c.val) (by simp only [ScalarBuffer.size_toArray]; omega)]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Option.getD_some] using l
  have h' : values.toArray[(2*row+1)*4+c.val]! = one := by
    rw [getElem!_pos values.toArray ((2*row+1)*4+c.val) (by simp only [ScalarBuffer.size_toArray]; omega)]
    simpa only [Nat.mul_comm,Option.getD_some] using h
  rw [l',h',interpolate_one]

end LeanVmSecurity.Prover.Bus
