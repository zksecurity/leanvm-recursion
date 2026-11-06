/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.RowDecode

/-! Exact field-coordinate identities for honest lookup payloads. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Multiplication's scalar lookup coordinates are exactly the product's three limbs. -/
theorem limbs_mul (a b : E) :
    limbs (a * b) =
      #v[a.limb 0 * b.limb 0 + a.limb 1 * b.limb 2 + a.limb 2 * b.limb 1,
         a.limb 0 * b.limb 1 + a.limb 1 * b.limb 0 + a.limb 1 * b.limb 2 +
           a.limb 2 * b.limb 1 + a.limb 2 * b.limb 2,
         a.limb 0 * b.limb 2 + a.limb 1 * b.limb 1 + a.limb 2 * b.limb 0 +
           a.limb 2 * b.limb 2] := by
  have product := mul_limbs (a.limb 0) (a.limb 1) (a.limb 2)
    (b.limb 0) (b.limb 1) (b.limb 2)
  rw [ofLimbs_limb, ofLimbs_limb] at product
  rw [product]
  simp only [limbs, limb_ofLimbs, circuit_norm]
  rfl

/-- DEREF's flag-selected scalar coordinates are the exact stored extension word. -/
theorem limbs_derefSource (mode : DerefMode) (r : Regs K) (value : E) :
    limbs (derefSource mode r value) =
      #v[((1 + (derefFlags mode).1) + (derefFlags mode).2) * value.limb 0 +
           (derefFlags mode).1 * (g ^ 2 * r.pc) + (derefFlags mode).2 * r.fp,
         ((1 + (derefFlags mode).1) + (derefFlags mode).2) * value.limb 1,
         ((1 + (derefFlags mode).1) + (derefFlags mode).2) * value.limb 2] := by
  have stored := storeCoords_eval mode r.pc r.fp (value.limb 0) (value.limb 1) (value.limb 2)
  rw [ofLimbs_limb] at stored
  rw [← stored]
  simp only [limbs, limb_ofLimbs, circuit_norm]
  rfl

set_option maxRecDepth 4096 in
/-- Packing unpacked canonical input lanes and the retained free half-cell recovers every input cell. -/
theorem keccakCell_unpack (cells : Fin 13 → E) (odd : Bool)
    (canonical : ∀ c, IsCanonical128 (cells c)) (c : Fin 13) :
    keccakCell (Vector.ofFn (fun i => wordLane (cellsToState odd cells i)))
      (if odd then 1 else 0) (if odd then (cells 0).limb 0 else (cells 8).limb 1) c =
      limbs (cells c) := by
  have top : ∀ c, (cells c).limb 2 = 0 := canonical
  cases odd <;> fin_cases c <;>
    simp [keccakCell, cellsToState, limbs, wordLane_laneWord, top, CharTwo.add_self_eq_zero, ← add_assoc]

/-- Three-coordinate range maps have their canonical literal vector form. -/
theorem mapRange_three (f : Nat → K) : Vector.mapRange 3 f = #v[f 0, f 1, f 2] := by
  ext i hi
  interval_cases i <;> rfl

/-- Each allocated three-limb coordinate reads its exact extension coefficient. -/
theorem limbs_get (value : E) (i : Nat) (inside : i < 3) :
    (limbs value).toArray[i]?.getD 0 = value.limb ⟨i, inside⟩ := by
  interval_cases i <;> rfl

/-- The output lane packing gives exactly the canonical ISA output word's limbs. -/
theorem keccakCell_pack (state : KeccakState) (odd : Bool) (c : Fin 13) :
    keccakCell (Vector.ofFn (fun i => wordLane (state i))) (if odd then 1 else 0) 0 c =
      limbs (stateToCells odd state c) := by
  have packed := keccakCell_output (Vector.ofFn (fun i => wordLane (state i))) odd c
  rw [keccakLaneState_ofFn] at packed
  rw [← packed]
  apply Vector.ext
  intro i hi
  interval_cases i <;> simp [limbs]

end LeanVmSecurity.Prover
