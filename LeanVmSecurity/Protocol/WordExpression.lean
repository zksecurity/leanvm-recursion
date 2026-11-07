/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.Model
public import LeanVmSecurity.Field.WordProduct

/-! AIR expression evaluation retaining the word carrier through every arithmetic node. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false

@[expose] public section
namespace LeanVmSecurity.Protocol
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization BF64

/-- Evaluate an AIR expression entirely in the word carrier. -/
def rowExpressionWord (values : Nat → WordExt3) : Expression K → WordExt3
  | .var x => values x.index
  | .const c => ⟨Word.ofField c, 0, 0⟩
  | .add a b => rowExpressionWord values a + rowExpressionWord values b
  | .mul a b => rowExpressionWord values a * rowExpressionWord values b
/-- Word expression evaluation commutes with the exact field embedding. -/
theorem rowExpressionWord_eq (values : Nat → WordExt3) (t : Fin 6) (e : Expression K) :
    (rowExpressionWord values e).toField = rowEval t (fun i => (values i).toField) e := by
  induction e with
  | var x => rfl
  | const c =>
    change E.ofLimbs (Word.ofField c).toField (Word.toField 0) (Word.toField 0) = ofK c
    rw [Word.toField_ofField, ofK_eq_ofLimbs]
    rfl
  | add a b ha hb =>
    change WordExt3.ringEquiv (_+_) = _
    rw [map_add]
    exact congrArg₂ (·+·) ha hb
  | mul a b ha hb =>
    change WordExt3.ringEquiv (_*_) = _
    rw [map_mul]
    exact congrArg₂ (·*·) ha hb
/-- Row evaluation converts only its input columns and final scalar result. -/
def rowEvalNative (_t : Fin 6) (values : Nat → E) (e : Expression K) : E :=
  (rowExpressionWord (fun i => WordExt3.ofField (values i)) e).toField
/-- Native expression evaluation preserves the exact AIR value. -/
theorem rowEvalNative_eq (t : Fin 6) (values : Nat → E) (e : Expression K) :
    rowEvalNative t values e = rowEval t values e := by
  simpa only [rowEvalNative, WordExt3.toField_ofField] using
    rowExpressionWord_eq (fun i => WordExt3.ofField (values i)) t e

/-- Compiled AIR expressions preserve the exact scalar interface. -/
@[csimp] theorem rowEval_word : rowEval = rowEvalNative := by
  funext t values e
  exact (rowEvalNative_eq t values e).symm

/-- Each flush coordinate evaluates its complete expression before constructing a field value. -/
def flushTupleWord (t : Fin 6) (f : AbstractInteraction K) (values : Nat → E) : Fin 16 → E :=
  fun i => if i.val = 0 then ofK (channelSep f.channel)
    else rowEvalNative t values (f.msg.toList.getD (i.val-1) (.const 0))

/-- Word expression evaluation retains every transmitted flush coordinate. -/
@[csimp] theorem flushTuple_word : flushTupleExec = flushTupleWord := by
  funext t f values i
  simp only [flushTupleExec, flushTupleWord, rowEvalNative_eq]

end LeanVmSecurity.Protocol
