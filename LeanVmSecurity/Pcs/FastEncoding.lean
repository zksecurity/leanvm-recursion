/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Pcs.Encoding
public import CompPoly.Fields.Binary.AdditiveNTT.Correctness
@[expose] public section
namespace LeanVmSecurity.Pcs
open LeanVmSecurity.Field Polynomial
variable {S : Type} [Field S]

/-- Encode a complete scalar row with cached additive-NTT butterflies. -/
def encodeArray (phi : K →+* S) (vars rate : ℕ) (h : vars + rate < 64)
    (f : Whir.Table S vars) : Array S :=
  AdditiveNTT.computableAdditiveNTTFast (β := fun j => phi (basis j))
    (ℓ := vars) (R_rate := rate) (h_ℓ_add_R_rate := h) (fun i => f (mask vars i))

/-- The butterfly array has exactly the scalar encoder's value in every column. -/
theorem encodeArray_correct [Fintype S] [DecidableEq S] [Algebra (ZMod 2) S]
    (phi : K →+* S) (vars rate : ℕ) (h : vars + rate < 64) (f : Whir.Table S vars)
    (x : Fin (2 ^ (vars + rate))) :
    (encodeArray phi vars rate h f).getD x.val 0 =
      (encoding vars rate (Nat.le_of_lt h)).encode phi f x := by
  exact congrFun ((AdditiveNTT.computableAdditiveNTTFast_eq_computableAdditiveNTT
    (𝔽q := ZMod 2) (β := fun j => phi (basis j)) (ℓ := vars) (R_rate := rate)
    (h_ℓ_add_R_rate := h) (fun i => f (mask vars i))).trans
      (computableAdditiveNTT_eq_encode phi vars rate h f)) x

/-- Materialize every encoded scalar row once and share it across column comparisons. -/
@[macro_inline] def interleaveFast (phi : K →+* S) (vars rate lanes : ℕ) (h : vars + rate < 64)
    (f : Whir.Table S (lanes + vars)) : Whir.Word S lanes (2 ^ (vars + rate)) :=
  let rows := Vector.ofFn fun i : Fin (2 ^ lanes) =>
    encodeArray phi vars rate h (fun v => f (Fin.addCases (mask lanes i) v))
  fun x row => (rows[((cubeEquiv lanes).symm row).val]).getD x.val 0

/-- Shared butterfly rows are exactly the mathematical interleaved encoding. -/
theorem interleaveFast_correct [Fintype S] [DecidableEq S] [Algebra (ZMod 2) S]
    (phi : K →+* S) (vars rate lanes : ℕ) (h : vars + rate < 64)
    (f : Whir.Table S (lanes + vars)) :
    interleaveFast phi vars rate lanes h f = (encoding vars rate (Nat.le_of_lt h)).interleave phi f := by
  funext x row
  simp only [interleaveFast, Vector.getElem_ofFn, encodeArray_correct,
    ← cubeEquiv_apply, Fin.eta, Equiv.apply_symm_apply, Whir.Encoding.interleave]

end LeanVmSecurity.Pcs
