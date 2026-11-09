/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Ast

/-! Capture-aware source substitution for Const specialization, static unrolls and comprehensions. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl

/-- Substitute expression uses, preserving comprehension binders and substituting their outer bounds. -/
def Expr.substitute (e : Expr) (name : String) (replacement : Expr) : Expr :=
  match e with
  | .var v => if v == name then replacement else .var v
  | .add a b => .add (a.substitute name replacement) (b.substitute name replacement)
  | .mul a b => .mul (a.substitute name replacement) (b.substitute name replacement)
  | .sub a b => .sub (a.substitute name replacement) (b.substitute name replacement)
  | .div a b => .div (a.substitute name replacement) (b.substitute name replacement)
  | .mod a b => .mod (a.substitute name replacement) (b.substitute name replacement)
  | .fieldDiv a b => .fieldDiv (a.substitute name replacement) (b.substitute name replacement)
  | .pow a b => .pow (a.substitute name replacement) (b.substitute name replacement)
  | .index a b => .index (a.substitute name replacement) (b.substitute name replacement)
  | .slice a lo hi => .slice (a.substitute name replacement)
      (lo.substitute name replacement) (hi.substitute name replacement)
  | .genPow e => .genPow (e.substitute name replacement)
  | .heapBufDyn e => .heapBufDyn (e.substitute name replacement)
  | .call f args => .call f (args.map (·.substitute name replacement))
  | .listLit es => .listLit (es.map (·.substitute name replacement))
  | .listComp e v lo hi => .listComp (if v == name then e else e.substitute name replacement)
      v (lo.substitute name replacement) (hi.substitute name replacement)
  | .lit n => .lit n
  | .gen => .gen
  | .gpow n => .gpow n
  | .heapBuf n => .heapBuf n
  | .stackBuf n => .stackBuf n
termination_by e

/-- Substitute the expression of a dynamic bound while preserving static exponents. -/
def Bound.substitute (bound : Bound) (name : String) (replacement : Expr) : Bound :=
  match bound with
  | .const n => .const n
  | .runtime e => .runtime (e.substitute name replacement)

/-- A direct statement binder stops substitution into the following statements. -/
def Stmt.binds (name : String) : Stmt → Bool
  | .let_ _ v _ | .letHintWitness _ v _ => v == name
  | .letTuple _ vs _ _ => vs.contains name
  | .match_ _ targets _ _ => targets.any fun t => match t with
      | .var v => v == name
      | _ => false
  | _ => false

mutual
  /-- Substitute all uses in a statement, preserving match targets and shadowing loop counters. -/
  def Stmt.substitute (stmt : Stmt) (name : String) (replacement : Expr) : Stmt :=
    match stmt with
    | .let_ l v e => .let_ l v (e.substitute name replacement)
    | .letTuple l vs f es => .letTuple l vs f (es.map (·.substitute name replacement))
    | .assertEq l a b => .assertEq l (a.substitute name replacement) (b.substitute name replacement)
    | .assertNe l a b => .assertNe l (a.substitute name replacement) (b.substitute name replacement)
    | .assertLt l e b => .assertLt l (e.substitute name replacement) (b.substitute name replacement)
    | .call l f es => .call l f (es.map (·.substitute name replacement))
    | .hintWitness l e stream => .hintWitness l (e.substitute name replacement) stream
    | .letHintWitness l v stream => .letHintWitness l v stream
    | .print l label e => .print l label (e.substitute name replacement)
    | .if_ l eq a b yes no force => .if_ l eq (a.substitute name replacement)
        (b.substitute name replacement) (substituteBlock name replacement yes)
        (substituteBlock name replacement no) force
    | .match_ l targets e arms => .match_ l (targets.map fun t => match t with
        | .var v => .var v
        | other => other.substitute name replacement)
        (e.substitute name replacement) (arms.map (·.substitute name replacement))
    | .store l a i e => .store l (a.substitute name replacement)
        (i.substitute name replacement) (e.substitute name replacement)
    | .for_ l v lo hi body => .for_ l v lo (hi.substitute name replacement)
        (if v == name then body else substituteBlock name replacement body)
    | .unroll l v lo hi body => .unroll l v (lo.substitute name replacement)
        (hi.substitute name replacement) (if v == name then body else substituteBlock name replacement body)
    | .return_ l es => .return_ l (es.map (·.substitute name replacement))
    | .callIfNe l a b f es => .callIfNe l (a.substitute name replacement)
        (b.substitute name replacement) f (es.map (·.substitute name replacement))

  /-- Substitute a block through its first direct rebinding, including that binding's initializer. -/
  def substituteBlock (name : String) (replacement : Expr) : List Stmt → List Stmt
    | [] => []
    | stmt :: rest => stmt.substitute name replacement ::
        (if stmt.binds name then rest else substituteBlock name replacement rest)
end

end LeanVmSecurity.Recursion.Translation.Dsl
