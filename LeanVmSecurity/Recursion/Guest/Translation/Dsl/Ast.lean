/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Semantics.Step

/-! Source syntax for the pinned zkDSL parser, before specialization and lowering. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl

/-- A source expression retains separate integer and field arithmetic readings. -/
inductive Expr where
  /-- A polynomial-basis literal with at most 128 significant bits. -/
  | lit (value : Nat)
  /-- The base-field multiplicative generator. -/
  | gen
  /-- A literal generator exponent. -/
  | gpow (exponent : Nat)
  /-- A generator exponent evaluated as a compile-time integer. -/
  | genPow (exponent : Expr)
  /-- Exponentiation by a compile-time integer. -/
  | pow (base exponent : Expr)
  /-- A lexically scoped variable. -/
  | var (name : String)
  /-- Integer addition in index positions and field addition in value positions. -/
  | add (left right : Expr)
  /-- Integer multiplication in index positions and field multiplication in value positions. -/
  | mul (left right : Expr)
  /-- Checked compile-time integer subtraction. -/
  | sub (left right : Expr)
  /-- Compile-time integer floor division. -/
  | div (left right : Expr)
  /-- Compile-time integer remainder. -/
  | mod (left right : Expr)
  /-- Field division with a nonzero denominator. -/
  | fieldDiv (left right : Expr)
  /-- A function or intrinsic call, including parser-encoded keyword arguments. -/
  | call (name : String) (args : List Expr)
  /-- An advised heap allocation with a static cell count. -/
  | heapBuf (size : Nat)
  /-- An advised heap allocation with an exponent-encoded cell count. -/
  | heapBufDyn (size : Expr)
  /-- A consecutive run of frame cells. -/
  | stackBuf (size : Nat)
  /-- A static stack index or exponent-encoded heap index. -/
  | index (base index : Expr)
  /-- A slice with static integer endpoints. -/
  | slice (base lo hi : Expr)
  /-- An initialized stack buffer. -/
  | listLit (values : List Expr)
  /-- A compile-time comprehension used as a Keccak operand. -/
  | listComp (body : Expr) (name : String) (lo hi : Expr)
  deriving Repr, BEq

/-- A loop or exponent-range-check bound is static or exponent encoded. -/
inductive Bound where
  /-- A literal exponent. -/
  | const (exponent : Nat)
  /-- An expression whose field value carries the bound in its exponent. -/
  | runtime (value : Expr)
  deriving Repr, BEq

/-- A source statement keeps its compiler source line independently of its syntax. -/
inductive Stmt where
  /-- Bind an immutable value, shadowing an earlier binding of the same name. -/
  | let_ (line : Nat) (name : String) (value : Expr)
  /-- Bind the multiple results of a call. -/
  | letTuple (line : Nat) (names : List String) (callee : String) (args : List Expr)
  /-- Assert equality of field values. -/
  | assertEq (line : Nat) (left right : Expr)
  /-- Assert inequality of field values. -/
  | assertNe (line : Nat) (left right : Expr)
  /-- Assert a strict bound on a generator exponent. -/
  | assertLt (line : Nat) (value : Expr) (bound : Bound)
  /-- Call a function or statement intrinsic. -/
  | call (line : Nat) (name : String) (args : List Expr)
  /-- Advise a named buffer without asserting anything about its contents. -/
  | hintWitness (line : Nat) (destination : Expr) (stream : String)
  /-- Bind an arbitrary advised scalar. -/
  | letHintWitness (line : Nat) (name stream : String)
  /-- Evaluate a prover-side debug expression. -/
  | print (line : Nat) (label : String) (value : Expr)
  /-- A conditional distinguishes static folding from scoped runtime branching. -/
  | if_ (line : Nat) (eq : Bool) (left right : Expr) (yes no : List Stmt) (forceConst : Bool)
  /-- Dispatch on a generator exponent into parser-expanded arms. -/
  | match_ (line : Nat) (targets : List Expr) (value : Expr) (arms : List Expr)
  /-- Assert a write to a fixed stack or heap cell. -/
  | store (line : Nat) (base index value : Expr)
  /-- A runtime multiplicative loop has iteration-local bindings. -/
  | for_ (line : Nat) (name : String) (lo : Nat) (hi : Bound) (body : List Stmt)
  /-- A static unroll substitutes an integer and preserves bindings between iterations. -/
  | unroll (line : Nat) (name : String) (lo hi : Expr) (body : List Stmt)
  /-- Return a tuple of source values. -/
  | return_ (line : Nat) (values : List Expr)
  /-- An internal conditional tail call used by loop desugaring. -/
  | callIfNe (line : Nat) (left right : Expr) (callee : String) (args : List Expr)
  deriving Repr, BEq

/-- The calling convention distinguishes a scalar from a by-value stack run. -/
inductive Shape where
  /-- One extension-field word. -/
  | scalar
  /-- A statically sized consecutive stack run. -/
  | stackBuf (size : Nat)
  deriving Repr, BEq

/-- A parameter is substituted as a constant or passed through the runtime ABI. -/
inductive ParamKind where
  /-- A compile-time integer parameter. -/
  | const
  /-- A runtime parameter with an explicit shape. -/
  | runtime (shape : Shape)
  deriving Repr, BEq

/-- A named source parameter carries its specialization or runtime shape. -/
structure Param where
  /-- The lexically bound parameter name. -/
  name : String
  /-- The parameter's specialization or runtime classification. -/
  kind : ParamKind
  deriving Repr, BEq

/-- A source function retains its template parameters and inline annotation. -/
structure Func where
  /-- The source function name. -/
  name : String
  /-- Parameters in source order. -/
  params : List Param
  /-- Shapes of returned source values. -/
  returns : List Shape
  /-- The source body before unrolling and specialization. -/
  body : List Stmt
  /-- Whether the compiler expands this function at each call site. -/
  inline : Bool
  deriving Repr, BEq

/-- A constant array stores raw polynomial-basis field limbs. -/
structure ConstantArray where
  /-- The top-level array name. -/
  name : String
  /-- Its elements in declaration order. -/
  values : List (Nat × Nat × Nat)
  deriving Repr, BEq

/-- The complete source program includes templates and top-level constant arrays. -/
structure Ast where
  /-- All source functions, including unused and inline definitions. -/
  funcs : List Func
  /-- All top-level arrays after placeholder substitution. -/
  arrays : List ConstantArray
  deriving Repr, BEq

end LeanVmSecurity.Recursion.Translation.Dsl
