/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsBasis
public import CompStark.Pcs.Induction

/-! Exact native query induction and its shared geometric batching order. -/
@[expose] public section
namespace LeanVmSecurity.Prover.PcsNative
open LeanVmSecurity.Field BF64 Bus

/-- Consecutive powers beginning at the multiplicative identity. -/
def powers (r : Scalar) (count : Nat) : Array Scalar :=
  (CompStark.Pcs.powersFrom r count one).toArray

/-- Adjoint encoding of the ordered geometric query weights, in extension limb order. -/
def induce (vars rate : Nat) (positions : Array Nat) (lambda : Scalar) : Except String (Array Scalar) := do
  if hd : vars+rate < 64 then
    let plan := (AdditiveNTT.Bitsliced.Plan.create AdditiveNTT.Packed.flatBasis (vars+rate) hd).toPacked
    let scales := powers lambda positions.size
    let positions := Vector.ofFn (fun i : Fin positions.size =>
      (⟨positions[i.val]! % 2^(vars+rate), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^(vars+rate))))
    let weight := CompStark.Pcs.induceRows hd plan 3 positions
      (fun i c => CompStark.Pcs.mapLimb scales[i.val]! c)
    return Array.ofFn fun i : Fin (2^vars) =>
      (⟨BF64.Packed.read weight ⟨i.val*3, by have := i.isLt; omega⟩,
        BF64.Packed.read weight ⟨i.val*3+1, by have := i.isLt; omega⟩,
        BF64.Packed.read weight ⟨i.val*3+2, by have := i.isLt; omega⟩⟩ : Scalar)
  else throw "induction exceeds the field dimension"

end LeanVmSecurity.Prover.PcsNative
