/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.Form
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open BF64
/-- Fixed extension coefficients use three base-word byte maps across every row. -/
structure BaseMultiplier where
  /-- Constant-coordinate map. -/
  c0 : Word.ByteMap
  /-- Linear-coordinate map. -/
  c1 : Word.ByteMap
  /-- Quadratic-coordinate map. -/
  c2 : Word.ByteMap
/-- Prepare the three independent coordinates of a mixed product. -/
def BaseMultiplier.prepare (a : Scalar) : BaseMultiplier :=
  ⟨CompStark.Sumcheck.byteMap a.c0, CompStark.Sumcheck.byteMap a.c1,
    CompStark.Sumcheck.byteMap a.c2⟩
/-- A fixed extension coefficient times a base monomial. -/
@[inline] def BaseMultiplier.mul (a : BaseMultiplier) (b : Word) : Scalar :=
  ⟨CompStark.Sumcheck.mapMul a.c0 b, CompStark.Sumcheck.mapMul a.c1 b,
    CompStark.Sumcheck.mapMul a.c2 b⟩
/-- Prepared mixed multiplication equals the certified word product. -/
theorem BaseMultiplier.mul_prepare (a : Scalar) (b : Word) :
    (BaseMultiplier.prepare a).mul b = WordExt3.mulScalar a b := by
  have h (x : Word) : CompStark.Sumcheck.mapMul (CompStark.Sumcheck.byteMap x) b =
      Word.mulMasked x b := by
    apply Word.toField_injective
    rw [CompStark.Sumcheck.mapMul_eq, CompStark.Sumcheck.byteMap_eq,
      Word.ByteMap.toField_mul, Word.toField_mulMasked]
  simp only [BaseMultiplier.prepare, BaseMultiplier.mul, WordExt3.mulScalar, h]
/-- Constants and unit coefficients avoid unnecessary multiplication maps. -/
inductive BaseTerm where
  /-- A constant summand. -/
  | constant (value : Scalar)
  /-- A monomial with coefficient one. -/
  | unit (columns : List Nat)
  /-- A scalar coefficient for short row blocks. -/
  | direct (weight : Scalar) (columns : List Nat)
  /-- A monomial with a prepared extension coefficient. -/
  | scaled (coefficient : Scalar) (weight : BaseMultiplier) (columns : List Nat)
/-- Prepare each coefficient once before visiting any base row. -/
def prepareBaseTerm (count : Nat) (term : Term) : BaseTerm :=
  if term.2.isEmpty then .constant term.1
  else if equal term.1 one then .unit term.2
  else if count < 4096 then .direct term.1 term.2
  else .scaled term.1 (BaseMultiplier.prepare term.1) term.2
/-- Evaluate one prepared term on a logical base row. -/
@[inline] def BaseTerm.eval (term : BaseTerm) (v : Nat → Word) : Scalar :=
  match term with
  | .constant value => value
  | .unit columns => base (baseMonomial v columns)
  | .direct weight columns => mulBaseWord (baseMonomial v columns) weight
  | .scaled coefficient weight columns =>
    let b := baseMonomial v columns
    if b.val = 0 then zero else if b.val = 1 then coefficient else weight.mul b
/-- Every prepared term agrees with direct mixed evaluation. -/
theorem prepareBaseTerm_eval (count : Nat) (term : Term) (v : Nat → Word) :
    (prepareBaseTerm count term).eval v =
      if term.2.isEmpty then term.1 else WordExt3.mulScalar term.1 (baseMonomial v term.2) := by
  unfold prepareBaseTerm
  split
  · rfl
  · split
    · rename_i h
      have he : term.1 = one := WordExt3.toField_injective ((equal_iff _ _).mp h)
      simp only [BaseTerm.eval, he]
      apply WordExt3.toField_injective
      rw [mixed_toField, one_toField, one_mul]
    · split
      · exact mulBaseWord_eq ..
      · simp only [BaseTerm.eval, BaseMultiplier.mul_prepare]
        exact mulBaseWord_eq ..
/-- A prepared sparse form retains its summand order. -/
@[specialize] def evalPreparedBase (terms : List BaseTerm) (v : Nat → Word) : Scalar :=
  match terms with
  | [] => zero
  | term :: rest => add (term.eval v) (evalPreparedBase rest v)
/-- Shared fixed-coefficient maps preserve the entire base-row polynomial. -/
theorem evalPreparedBase_eq (count : Nat) (form : Form) (v : Nat → Word) :
    evalPreparedBase (form.map (prepareBaseTerm count)) v = evalBase form v := by
  induction form with
  | nil => rfl
  | cons term rest ih =>
    simp only [List.map_cons, evalPreparedBase, prepareBaseTerm_eval, ih, evalBase]
end LeanVmSecurity.Prover.Bus
