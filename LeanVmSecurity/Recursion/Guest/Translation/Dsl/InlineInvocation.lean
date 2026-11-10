/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Control

/-! Checked inline invocations compose with finite loop bodies and source-control continuations. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Check the actual inline template, exact argument aliases, specialization, complete body and return arity. -/
def checkInlineInvocation (ast : Ast) (premises : List Equation) (map : FrameMap) (name : String)
    (args : List Expr) (parameters : List InlineParameterEvidence) (callee : StaticCertificate) : Option (List ValueTerm) := do
  let f ← ast.function name
  guard f.inline
  let formal ← checkInlineParameters ast map premises f.params args parameters
  let specialized ← map.specialize ast f.params args f.body
  let actual ← checkStaticBody ast premises formal specialized callee
  guard (actual.length = f.returns.length)
  pure actual

/-- Accepted inline invocation reconstructs the complete source call at the caller's exact frame and memory image. -/
theorem checkInlineInvocation_sound (ast : Ast) (premises : List Equation) (map : FrameMap) (name : String)
    (args : List Expr) (parameters : List InlineParameterEvidence) (callee : StaticCertificate) (terms : List ValueTerm)
    (checked : checkInlineInvocation ast premises map name args parameters callee = some terms)
    (read : K → Option E) (fp : K) (env : Env) (represents : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    ∃ values, Invoke ast read env name args values ∧ valueTuple read fp terms = some values := by
  obtain ⟨f, found, tail⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨inline, tail⟩ := guard_some tail
  obtain ⟨formal, parametersChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨specialized, specializedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨actual, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨width, same⟩ := guard_some tail
  cases same
  obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
    read fp env represents valid f.params args parameters formal parametersChecked
  obtain ⟨values, calleeSource, tuple⟩ := checkStaticBody_sound ast premises read fp valid callee
    formal specialized formalEnv formalRepresented terms bodyChecked
  have widthValues : values.length = f.returns.length := (valueTuple_length read fp terms values tuple).trans width
  exact ⟨values, .body found (inline ▸ parametersSource)
    ((map.specialize_sound ast f.params args f.body env read fp represents) ▸ specializedChecked)
    calleeSource (by simp only [inline, ↓reduceIte]) widthValues widthValues, tuple⟩

end LeanVmSecurity.Recursion.Translation.Dsl
