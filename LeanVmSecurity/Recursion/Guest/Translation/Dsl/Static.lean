/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Environment

/-! Static integer readings and specialization are independent of runtime scalar advice. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Two environments agree on the integer and shape readings used by compilation. -/
def StaticAgreement (left right : Env) : Prop :=
  (∀ name, (lookup left name).bind Binding.integer = (lookup right name).bind Binding.integer) ∧
  ∀ name, (lookup left name).bind (fun b => b.value.staticLength) =
    (lookup right name).bind (fun b => b.value.staticLength)

/-- Static length resolution depends only on integer-free shape metadata. -/
theorem StaticAgreement.length {left right : Env} (same : StaticAgreement left right)
    (ast : Ast) (name : String) : staticLength ast left name = staticLength ast right name := by
  simp only [staticLength, same.2 name]

/-- Integer interpretation depends only on static environment metadata, never scalar advice. -/
theorem integer_congr (ast : Ast) (left right : Env) (same : StaticAgreement left right)
    (e : Expr) : integer ast left e = integer ast right e := by
  cases e with
  | lit | gen | gpow | genPow | fieldDiv | heapBuf | heapBufDyn | stackBuf | slice |
    listLit | listComp => rfl
  | var name => exact same.1 name
  | add a b | mul a b | sub a b | div a b | mod a b | pow a b =>
    simp only [integer, integer_congr ast left right same a, integer_congr ast left right same b]
  | index a i =>
    cases a <;> try rfl
    simp only [integer, integer_congr ast left right same i]
  | call name args =>
    cases args with
    | nil => simp only [integer]
    | cons a rest =>
      cases rest with
      | cons => simp only [integer]
      | nil =>
        by_cases hc : name = "const"
        · subst name
          exact integer_congr ast left right same a
        · by_cases hl : name = "len"
          · subst name
            cases a <;> try rfl
            exact same.length ast _
          · simp [integer, hc, hl]
termination_by e

/-- Static specialization arguments are invariant under changes to runtime advice. -/
theorem constArgument_congr (ast : Ast) (left right : Env) (same : StaticAgreement left right)
    (e : Expr) : constArgument ast left e = constArgument ast right e := by
  cases e <;> simp only [constArgument, integer_congr ast left right same]

/-- Totalizing optional scalar advice cannot change its non-buffer static shape. -/
theorem scalarAdvice_shape (advice : Option E) (value : E → E) :
    ((advice.map fun x => Value.scalar (value x)).getD (.scalar 0)).staticLength = none := by
  cases advice <;> rfl

/-- An anchored buffer's static width is independent of whether its pointer is available. -/
theorem bufferAdvice_shape (advice : Option K) (offset : K) (size : Nat) :
    ((advice.map fun parent => Value.buffer (parent * offset) size).getD (.buffer 0 size)).staticLength = some size := by
  cases advice <;> rfl

/-- Compiler location totalization preserves the same static shape in every image and frame. -/
theorem Compiler.FrameBinding.total_shape (binding : Compiler.FrameBinding)
    (left right : K → Option E) (fp gp : K) :
    (binding.total left fp).value.staticLength = (binding.total right gp).value.staticLength := by
  rcases binding with ⟨int, location⟩
  cases location with
  | scalar offset =>
    cases hl : left (fp * gpow offset) <;> cases hr : right (gp * gpow offset) <;>
      simp only [FrameBinding.total, Location.eval, Location.defaultValue, hl, hr, Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, Value.staticLength]
  | stack | constant => rfl
  | address base exponent run =>
    cases base with
    | none => rfl
    | some offset =>
      cases hl : left (fp * gpow offset) <;> cases hr : right (gp * gpow offset) <;>
      simp only [FrameBinding.total, Location.eval, Location.defaultValue, hl, hr, Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, Value.staticLength]

  | computed term =>
    exact (scalarAdvice_shape _ id).trans (scalarAdvice_shape _ id).symm
  | anchoredScalar path offset =>
    exact (scalarAdvice_shape _ id).trans (scalarAdvice_shape _ id).symm
  | anchoredStack path offset size =>
    exact (bufferAdvice_shape _ _ _).trans (bufferAdvice_shape _ _ _).symm
  | anchoredAddress path offset exponent run =>
    exact (scalarAdvice_shape _ (· * ofK (gpow exponent))).trans
      (scalarAdvice_shape _ (· * ofK (gpow exponent))).symm

/-- Exact frame-map interpretations agree statically even when runtime cells are unreadable. -/
theorem FrameMap.staticAgreement (map : FrameMap) (left right : K → Option E) (fp gp : K) :
    StaticAgreement (map.environment left fp) (map.environment right gp) := by
  constructor
  · intro name
    rw [map.lookup_environment, map.lookup_environment]
    cases map.lookup name <;> rfl
  · intro name
    rw [map.lookup_environment, map.lookup_environment]
    cases map.lookup name with
    | none => rfl
    | some binding => exact binding.total_shape left right fp gp

/-- Compute integer expressions from the compiler descriptors without consulting memory. -/
def FrameMap.integer (map : FrameMap) (ast : Ast) (e : Expr) : Option Nat :=
  Dsl.integer ast (map.environment (fun _ => none) 1) e

/-- The computable static evaluator agrees with the exact runtime source environment. -/
theorem FrameMap.integer_sound (map : FrameMap) (ast : Ast) (e : Expr) (env : Env)
    (read : K → Option E) (fp : K) (represents : map.Represents env read fp) :
    map.integer ast e = Dsl.integer ast env e := by
  apply integer_congr
  have same := map.staticAgreement (fun _ => none) read 1 fp
  constructor
  · intro name
    rw [represents name, ← map.lookup_environment]
    exact same.1 name
  · intro name
    rw [represents name, ← map.lookup_environment]
    exact same.2 name

end LeanVmSecurity.Recursion.Translation.Dsl
