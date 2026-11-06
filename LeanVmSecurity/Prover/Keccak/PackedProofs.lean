/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Keccak.Packed
import all CompPoly.Fields.Binary.BF64.WordExt3Dot

/-! Exact coordinate semantics of the native extension buffers. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Prover.Keccak
open BF64

/-- Raw zero allocation agrees with the specification's boxed zero array. -/
theorem zeroBytes_data (n : Nat) : (zeroBytes n).data = Array.replicate n 0 := by
  rw [zeroBytes]
  split
  · rename_i h
    subst n
    rfl
  · have ih := zeroBytes_data (n/2)
    split
    · simp only [ByteArray.data_append, ih, Array.replicate_append_replicate]
      congr 1
      omega
    · change ((zeroBytes (n/2) ++ zeroBytes (n/2)).data).push 0 = _
      rw [ByteArray.data_append, ih, Array.replicate_append_replicate, ← Array.replicate_succ]
      congr 1
      omega
termination_by n

/-- Updating an extension buffer changes exactly its selected element. -/
theorem PackedE.get_set (a : PackedE) (i j : Nat) (hi : i < a.size) (hj : j < a.size) (v : WordExt3) :
    (a.set i v).get j = if i = j then v else a.get j := by
  have he (u v : Nat) (hu : u < 3) (hv : v < 3) :
      3*i+u = 3*j+v ↔ i=j ∧ u=v := by omega
  simp only [PackedE.set, hi, ↓reduceDIte]
  simp only [PackedE.get, hj, ↓reduceDIte, WordExt3.read, Packed.read_write, Fin.ext_iff]
  have h00 := he 0 0 (by omega) (by omega)
  have h01 := he 0 1 (by omega) (by omega)
  have h02 := he 0 2 (by omega) (by omega)
  have h10 := he 1 0 (by omega) (by omega)
  have h11 := he 1 1 (by omega) (by omega)
  have h12 := he 1 2 (by omega) (by omega)
  have h20 := he 2 0 (by omega) (by omega)
  have h21 := he 2 1 (by omega) (by omega)
  have h22 := he 2 2 (by omega) (by omega)
  simp only [Nat.add_zero] at h00 h01 h02 h10 h20
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  by_cases h : i=j
  · subst j
    simp only [and_self, and_false, Nat.reduceEqDiff, ite_true, ite_false]
  · simp only [h, false_and, ite_false]

/-- Materializing an array preserves every in-bounds extension element. -/
theorem PackedE.get_ofArray (a : Array WordExt3) (i : Nat) (hi : i < a.size) :
    (PackedE.ofArray a).get i = a[i] := by
  simp only [PackedE.ofArray, PackedE.get, hi, ↓reduceDIte, WordExt3.read_ofFn]

end LeanVmSecurity.Prover.Keccak
