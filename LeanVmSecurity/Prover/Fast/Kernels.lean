/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Execute
public import CompPoly.Fields.Binary.BF64.WordField
public import CompStark.Keccak.Refines

/-! Word arithmetic and scalar Keccak kernels with exact specification equations. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Base-field multiplication through the masked machine-word kernel. -/
@[inline] def mulK (a b : K) : K :=
  (BF64.Word.mulMasked (.ofField a) (.ofField b)).toField

/-- The word product is the specification base-field product. -/
@[simp] theorem mulK_eq (a b : K) : mulK a b = a * b := by
  simp only [mulK, BF64.Word.toField_mulMasked, BF64.Word.toField_ofField]

/-- Advance one exponent address with the scalar shift-and-reduce kernel. -/
@[inline] def nextPower (a : K) : K :=
  BF64.Word.toField ⟨BF64.Word.xtime (BF64.Word.ofField a).val⟩

/-- Scalar address advancement is multiplication by the fixed generator. -/
@[simp] theorem nextPower_eq (a : K) : nextPower a = g * a := by
  rw [nextPower, BF64.Word.toField_xtime]
  rfl

/-- Binary powers with all intermediate values held as machine words. -/
def powK (a : K) (n : Nat) : K :=
  (BF64.wordPow (BF64.Word.ofField 1) BF64.Word.mulMasked (.ofField a) n).toField

/-- Binary word exponentiation agrees for every exponent, including zero. -/
@[simp] theorem powK_eq (a : K) (n : Nat) : powK a n = a ^ n := by
  exact (BF64.map_wordPow BF64.Word.toField BF64.Word.toField_injective
    (BF64.Word.ofField 1) BF64.Word.mulMasked (BF64.Word.toField_ofField 1)
    BF64.Word.toField_mulMasked (.ofField a) n)

/-- The base-field inverse uses the word Itoh–Tsujii chain. -/
def invK (a : K) : K := (BF64.Word.invMasked (.ofField a)).toField

/-- Word inversion agrees on zero as well as nonzero inputs. -/
@[simp] theorem invK_eq (a : K) : invK a = a⁻¹ := by
  simp only [invK, BF64.Word.toField_invMasked, BF64.Word.toField_ofField]

/-- Coefficientwise extension addition using three word XORs. -/
@[inline] def addE (a b : E) : E :=
  (BF64.WordExt3.add (.ofField a) (.ofField b)).toField

/-- The three-word XOR agrees with extension addition. -/
@[simp] theorem addE_eq (a b : E) : addE a b = a + b := by
  simp only [addE, BF64.WordExt3.toField_add, BF64.WordExt3.toField_ofField]

/-- Extension multiplication using the six-product word kernel. -/
@[inline] def mulE (a b : E) : E :=
  (BF64.WordExt3.mul (.ofField a) (.ofField b)).toField

/-- The six-product kernel agrees with specification extension multiplication. -/
@[simp] theorem mulE_eq (a b : E) : mulE a b = a * b := by
  simp only [mulE, BF64.WordExt3.toField_mul, BF64.WordExt3.toField_ofField]

/-- Extension inversion with word intermediates. -/
def invE (a : E) : E := (BF64.WordExt3.invWord (.ofField a)).toField

/-- The word extension inverse agrees on the entire field. -/
@[simp] theorem invE_eq (a : E) : invE a = a⁻¹ := by
  simp only [invE, BF64.WordExt3.toField_invWord, BF64.WordExt3.toField_ofField]

/-- The VM permutation through CompStark's scalar kernel. -/
def keccak (state : KeccakState) : KeccakState :=
  let output := CompStark.Keccak.f1600 (Array.ofFn state)
  fun i => output[i.val]!

/-- The scalar permutation preserves the exact 25 output lanes. -/
@[simp] theorem keccak_eq (state : KeccakState) : keccak state = keccakState state := by
  unfold keccak Semantics.keccakState
  dsimp only
  rw [CompStark.Keccak.f1600_eq]

/-- The twelve-round intermediate state through the scalar kernel. -/
def middle (state : KeccakState) : KeccakState :=
  let s := Array.ofFn state
  let output := CompStark.Keccak.permute 12 0
    s[0]! s[1]! s[2]! s[3]! s[4]! s[5]! s[6]! s[7]! s[8]! s[9]! s[10]!
    s[11]! s[12]! s[13]! s[14]! s[15]! s[16]! s[17]! s[18]! s[19]!
    s[20]! s[21]! s[22]! s[23]! s[24]!
  fun i => output[i.val]!

/-- The scalar intermediate state is exactly round twelve of the reference. -/
@[simp] theorem middle_eq (state : KeccakState) : middle state = keccakMiddle state := by
  unfold middle Arithmetization.keccakMiddle
  dsimp only
  rw [CompStark.Keccak.permute_eq _ _ _ Array.size_ofFn, ← List.range_eq_range']

end LeanVmSecurity.Prover.Fast
