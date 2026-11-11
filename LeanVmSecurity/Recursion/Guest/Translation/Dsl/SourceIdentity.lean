/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SyntaxEquality

/-! Concrete source consequences apply only after checking the complete original AST identity. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceIdentity

/-- A structural element comparison gives exact equality of ordered lists. -/
private theorem list_iff {α : Type} (compare : α → α → Bool)
    (exact : ∀ a b, compare a b = true ↔ a = b) (as bs : List α) :
    as.isEqv bs compare = true ↔ as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp only [List.isEqv, Bool.false_eq_true, reduceCtorEq]
  | cons a as ih =>
    cases bs with
    | nil => simp only [List.isEqv, Bool.false_eq_true, List.cons_ne_nil]
    | cons b bs => simp only [List.isEqv, Bool.and_eq_true, exact, ih, List.cons.injEq]

/-- Scalar and buffer shapes compare their exact widths. -/
def shape : Shape → Shape → Bool
  | .scalar, .scalar => true
  | .stackBuf n, .stackBuf m => n == m
  | _, _ => false

/-- Successful shape comparison identifies the complete ABI shape. -/
private theorem shape_iff (a b : Shape) : shape a b = true ↔ a = b := by
  cases a <;> cases b <;> simp only [shape, beq_iff_eq, Shape.stackBuf.injEq, Bool.false_eq_true,
    reduceCtorEq]

/-- A parameter kind retains Const classification and every runtime shape. -/
def kind : ParamKind → ParamKind → Bool
  | .const, .const => true
  | .runtime a, .runtime b => shape a b
  | _, _ => false

/-- Successful kind comparison identifies the exact specialization rule. -/
private theorem kind_iff (a b : ParamKind) : kind a b = true ↔ a = b := by
  cases a <;> cases b <;> simp only [kind, shape_iff, ParamKind.runtime.injEq, Bool.false_eq_true, reduceCtorEq]

/-- A parameter compares its original name and kind. -/
def parameter (a b : Param) : Bool := a.name == b.name && kind a.kind b.kind

/-- Successful parameter comparison identifies the exact named formal. -/
private theorem parameter_iff (a b : Param) : parameter a b = true ↔ a = b := by
  cases a
  cases b
  simp only [parameter, Bool.and_eq_true, beq_iff_eq, kind_iff, Param.mk.injEq]

/-- Every source function field, including all nested statements, participates in identity checking. -/
def function (a b : Func) : Bool :=
  a.name == b.name && a.params.isEqv b.params parameter && a.returns.isEqv b.returns shape &&
    SyntaxEquality.statements a.body b.body && a.inline == b.inline

/-- Successful function comparison identifies its whole source definition. -/
private theorem function_iff (a b : Func) : function a b = true ↔ a = b := by
  cases a
  cases b
  simp only [function, Bool.and_eq_true, beq_iff_eq, list_iff parameter parameter_iff,
    list_iff shape shape_iff, SyntaxEquality.statements_iff, Func.mk.injEq, and_assoc]

/-- Constant arrays compare every original named literal in order. -/
def array (a b : ConstantArray) : Bool := a.name == b.name && a.values == b.values

/-- Successful array comparison identifies every literal and its array name. -/
private theorem array_iff (a b : ConstantArray) : array a b = true ↔ a = b := by
  cases a
  cases b
  simp only [array, Bool.and_eq_true, beq_iff_eq, ConstantArray.mk.injEq]

/-- Check complete source identity before using any theorem about the pinned source. -/
def check (a b : Ast) : Bool := a.funcs.isEqv b.funcs function && a.arrays.isEqv b.arrays array

/-- Accepted AST identity compares the whole function and constant-array definitions. -/
theorem check_iff (a b : Ast) : check a b = true ↔ a = b := by
  cases a
  cases b
  simp only [check, Bool.and_eq_true, list_iff function function_iff, list_iff array array_iff, Ast.mk.injEq]

end LeanVmSecurity.Recursion.Translation.Dsl.SourceIdentity
