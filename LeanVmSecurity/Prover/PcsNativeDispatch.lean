/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsNativeInduceSpec
public import CompStark.Pcs.PackedInductionDot
public import CompStark.Pcs.SparseStrip

/-! Shape-directed production query induction with complete native refinement. -/
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus

/-- Induce query weights through the occupied transpose frontier. -/
def induceSparse (vars rate : Nat) (positions : Array Nat) (lambda : Scalar) : Except String (Array Scalar) := do
  if hd : vars+rate < 64 then
    let scales := powers lambda positions.size
    let positions := Vector.ofFn (fun i : Fin positions.size =>
      (⟨positions[i.val]! % 2^(vars+rate), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^(vars+rate))))
    let weight := CompStark.Pcs.induceSparseStripRows hd 3 positions
      (fun i c => CompStark.Pcs.mapLimb scales[i.val]! c)
    return Array.ofFn fun i : Fin (2^vars) =>
      (⟨BF64.Packed.read weight ⟨i.val*3, by have := i.isLt; omega⟩,
        BF64.Packed.read weight ⟨i.val*3+1, by have := i.isLt; omega⟩,
        BF64.Packed.read weight ⟨i.val*3+2, by have := i.isLt; omega⟩⟩ : Scalar)
  else throw "induction exceeds the field dimension"

/-- Induce nonterminal query weights with transposed eight-query tensors and paired weights. -/
def induceDensePacked (lo hi rate : Nat) (positions : Array Nat) (lambda : Scalar) : Except String (Array Scalar) := do
  if hd : (lo+hi)+rate < 64 then
    let scales := powers lambda positions.size
    let positions := Vector.ofFn (fun i : Fin positions.size =>
      (⟨positions[i.val]! % 2^((lo+hi)+rate), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^((lo+hi)+rate))))
    let weight := CompStark.Pcs.induceSplitRowsPacked lo hi rate hd 3 positions
      (fun i c => CompStark.Pcs.mapLimb scales[i.val]! c)
    return Array.ofFn fun i : Fin (2^(lo+hi)) =>
      (⟨BF64.Packed.read weight ⟨i.val*3, by have := i.isLt; omega⟩,
        BF64.Packed.read weight ⟨i.val*3+1, by have := i.isLt; omega⟩,
        BF64.Packed.read weight ⟨i.val*3+2, by have := i.isLt; omega⟩⟩ : Scalar)
  else throw "induction exceeds the field dimension"

/-- Induce query weights with two cached novel-basis tensors and mixed base products. -/
def induceDense (lo hi rate : Nat) (positions : Array Nat) (lambda : Scalar) : Except String (Array Scalar) := do
  if hd : (lo+hi)+rate < 64 then
    let domain := 2 ^ ((lo+hi)+rate)
    let scales := powers lambda positions.size
    let positions := Vector.ofFn (fun i : Fin positions.size =>
      (⟨positions[i.val]! % domain, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^((lo+hi)+rate))))
    let weight := CompStark.Pcs.induceSplitRows lo hi rate hd 3 positions
      (fun i c => CompStark.Pcs.mapLimb scales[i.val]! c)
    return Array.ofFn fun i : Fin (2^(lo+hi)) =>
      (⟨BF64.Packed.read weight ⟨i.val*3, by have := i.isLt; omega⟩,
        BF64.Packed.read weight ⟨i.val*3+1, by have := i.isLt; omega⟩,
        BF64.Packed.read weight ⟨i.val*3+2, by have := i.isLt; omega⟩⟩ : Scalar)
  else throw "induction exceeds the field dimension"

/-- Occupied induction preserves the complete production query-weight array. -/
theorem induceSparse_eq (vars rate : Nat) (positions : Array Nat) (lambda : Scalar) :
    induceSparse vars rate positions lambda = induce vars rate positions lambda := by
  unfold induceSparse induce
  split
  · rename_i hd
    simp only [CompStark.Pcs.induceSparseStripRows_refines hd
      ((AdditiveNTT.Bitsliced.Plan.create AdditiveNTT.Packed.flatBasis (vars+rate) hd).toPacked)]
  · rfl

/-- Packed split induction preserves the complete production query-weight array. -/
theorem induceDensePacked_eq (lo hi rate : Nat) (positions : Array Nat) (lambda : Scalar) :
    induceDensePacked lo hi rate positions lambda = induce (lo+hi) rate positions lambda := by
  unfold induceDensePacked induce
  dsimp only
  split
  · rename_i hd
    simp only [CompStark.Pcs.induceSplitRowsPacked_refines lo hi rate hd
      ((AdditiveNTT.Bitsliced.Plan.create AdditiveNTT.Packed.flatBasis (lo+hi+rate) hd).toPacked)]
  · rfl

/-- Split induction preserves the complete production query-weight array. -/
theorem induceDense_eq (lo hi rate : Nat) (positions : Array Nat) (lambda : Scalar) :
    induceDense lo hi rate positions lambda = induce (lo+hi) rate positions lambda := by
  unfold induceDense induce
  dsimp only
  split
  · rename_i hd
    simp only [CompStark.Pcs.induceSplitRows_refines lo hi rate hd
      ((AdditiveNTT.Bitsliced.Plan.create AdditiveNTT.Packed.flatBasis (lo+hi+rate) hd).toPacked)]
  · rfl

/-- Terminal dimensions use scalar dense induction; larger domains use packed or occupied induction. -/
def induceNative (vars rate : Nat) (positions : Array Nat) (lambda : Scalar) : Except String (Array Scalar) :=
  if vars ≤ 5 then induceDense (vars/2) (vars-vars/2) rate positions lambda
  else if 12 ≤ vars ∧ 8*2^rate < positions.size then induceSparse vars rate positions lambda
  else induceDensePacked (vars/2) (vars-vars/2) rate positions lambda

/-- Shape-directed production induction retains the exact native specification. -/
@[csimp] theorem induce_code : @induce = @induceNative := by
  funext vars rate positions lambda
  unfold induceNative
  split
  · rw [induceDense_eq]
    congr 1
    have bound : vars/2 ≤ vars := Nat.div_le_self vars 2
    omega
  · split
    · exact (induceSparse_eq ..).symm
    · rw [induceDensePacked_eq]
      congr 1
      have bound : vars/2 ≤ vars := Nat.div_le_self vars 2
      omega

end LeanVmSecurity.Prover.PcsNative
