/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Ast

/-! Kernel-checked structural equality binds reusable contracts to exact specialized source syntax. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SyntaxEquality

mutual
  /-- Compare the complete Expr syntax structurally, including nested lists. -/
  def expression : Expr → Expr → Bool
    | .lit a0, .lit b0 => (a0 == b0)
    | .gen , .gen  => true
    | .gpow a0, .gpow b0 => (a0 == b0)
    | .genPow a0, .genPow b0 => expression a0 b0
    | .pow a0 a1, .pow b0 b1 => expression a0 b0 && expression a1 b1
    | .var a0, .var b0 => (a0 == b0)
    | .add a0 a1, .add b0 b1 => expression a0 b0 && expression a1 b1
    | .mul a0 a1, .mul b0 b1 => expression a0 b0 && expression a1 b1
    | .sub a0 a1, .sub b0 b1 => expression a0 b0 && expression a1 b1
    | .div a0 a1, .div b0 b1 => expression a0 b0 && expression a1 b1
    | .mod a0 a1, .mod b0 b1 => expression a0 b0 && expression a1 b1
    | .fieldDiv a0 a1, .fieldDiv b0 b1 => expression a0 b0 && expression a1 b1
    | .call a0 a1, .call b0 b1 => (a0 == b0) && expressions a1 b1
    | .heapBuf a0, .heapBuf b0 => (a0 == b0)
    | .heapBufDyn a0, .heapBufDyn b0 => expression a0 b0
    | .stackBuf a0, .stackBuf b0 => (a0 == b0)
    | .index a0 a1, .index b0 b1 => expression a0 b0 && expression a1 b1
    | .slice a0 a1 a2, .slice b0 b1 b2 => expression a0 b0 && expression a1 b1 && expression a2 b2
    | .listLit a0, .listLit b0 => expressions a0 b0
    | .listComp a0 a1 a2 a3, .listComp b0 b1 b2 b3 => expression a0 b0 && (a1 == b1) && expression a2 b2 && expression a3 b3
    | _, _ => false
  /-- Compare every nested Expr list element in its original order. -/
  def expressions : List Expr → List Expr → Bool
    | [], [] => true
    | a :: xs, b :: ys => expression a b && expressions xs ys
    | _, _ => false
end

/-- Successful structural comparison is exact Expr equality. -/
theorem expression_iff (a : Expr) : ∀ b, expression a b = true ↔ a = b := by
  apply Expr.rec (motive_1 := fun a => ∀ b, expression a b = true ↔ a = b)
    (motive_2 := fun xs => ∀ ys, expressions xs ys = true ↔ xs = ys)
  all_goals intros; rename_i b; cases b <;> simp_all [expression, expressions, and_assoc]

/-- Successful structural list comparison is exact ordered-list equality. -/
theorem expressions_iff (xs : List Expr) : ∀ ys, expressions xs ys = true ↔ xs = ys := by
  induction xs with
  | nil => intro ys; cases ys <;> simp [expressions]
  | cons x xs ih => intro ys; cases ys <;> simp only [expressions, Bool.false_eq_true, List.cons_ne_nil, Bool.and_eq_true, expression_iff, ih, List.cons.injEq]

/-- Compare a static or runtime bound with its exact source expression. -/
def bound : Bound → Bound → Bool
  | .const a, .const b => a == b
  | .runtime a, .runtime b => expression a b
  | _, _ => false

/-- A successful bound comparison preserves both classification and complete syntax. -/
theorem bound_iff (a b : Bound) : bound a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [bound, expression_iff]

mutual
  /-- Compare the complete Stmt syntax structurally, including nested lists. -/
  def statement : Stmt → Stmt → Bool
    | .let_ a0 a1 a2, .let_ b0 b1 b2 => (a0 == b0) && (a1 == b1) && expression a2 b2
    | .letTuple a0 a1 a2 a3, .letTuple b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && expressions a3 b3
    | .assertEq a0 a1 a2, .assertEq b0 b1 b2 => (a0 == b0) && expression a1 b1 && expression a2 b2
    | .assertNe a0 a1 a2, .assertNe b0 b1 b2 => (a0 == b0) && expression a1 b1 && expression a2 b2
    | .assertLt a0 a1 a2, .assertLt b0 b1 b2 => (a0 == b0) && expression a1 b1 && bound a2 b2
    | .call a0 a1 a2, .call b0 b1 b2 => (a0 == b0) && (a1 == b1) && expressions a2 b2
    | .hintWitness a0 a1 a2, .hintWitness b0 b1 b2 => (a0 == b0) && expression a1 b1 && (a2 == b2)
    | .letHintWitness a0 a1 a2, .letHintWitness b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
    | .print a0 a1 a2, .print b0 b1 b2 => (a0 == b0) && (a1 == b1) && expression a2 b2
    | .if_ a0 a1 a2 a3 a4 a5 a6, .if_ b0 b1 b2 b3 b4 b5 b6 => (a0 == b0) && (a1 == b1) && expression a2 b2 && expression a3 b3 && statements a4 b4 && statements a5 b5 && (a6 == b6)
    | .match_ a0 a1 a2 a3, .match_ b0 b1 b2 b3 => (a0 == b0) && expressions a1 b1 && expression a2 b2 && expressions a3 b3
    | .store a0 a1 a2 a3, .store b0 b1 b2 b3 => (a0 == b0) && expression a1 b1 && expression a2 b2 && expression a3 b3
    | .for_ a0 a1 a2 a3 a4, .for_ b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && bound a3 b3 && statements a4 b4
    | .unroll a0 a1 a2 a3 a4, .unroll b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && expression a2 b2 && expression a3 b3 && statements a4 b4
    | .return_ a0 a1, .return_ b0 b1 => (a0 == b0) && expressions a1 b1
    | .callIfNe a0 a1 a2 a3 a4, .callIfNe b0 b1 b2 b3 b4 => (a0 == b0) && expression a1 b1 && expression a2 b2 && (a3 == b3) && expressions a4 b4
    | _, _ => false
  /-- Compare every nested Stmt list element in its original order. -/
  def statements : List Stmt → List Stmt → Bool
    | [], [] => true
    | a :: xs, b :: ys => statement a b && statements xs ys
    | _, _ => false
end

/-- Successful structural comparison is exact Stmt equality. -/
theorem statement_iff (a : Stmt) : ∀ b, statement a b = true ↔ a = b := by
  apply Stmt.rec (motive_1 := fun a => ∀ b, statement a b = true ↔ a = b)
    (motive_2 := fun xs => ∀ ys, statements xs ys = true ↔ xs = ys)
  all_goals intros; rename_i b; cases b <;> simp_all [statement, statements, bound_iff, expression_iff, expressions_iff, and_assoc]

/-- Successful structural list comparison is exact ordered-list equality. -/
theorem statements_iff (xs : List Stmt) : ∀ ys, statements xs ys = true ↔ xs = ys := by
  induction xs with
  | nil => intro ys; cases ys <;> simp [statements]
  | cons x xs ih => intro ys; cases ys <;> simp only [statements, Bool.false_eq_true, List.cons_ne_nil, Bool.and_eq_true, statement_iff, ih, List.cons.injEq]

end LeanVmSecurity.Recursion.Translation.Dsl.SyntaxEquality
