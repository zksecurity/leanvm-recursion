/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Argument
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentRange

/-! Exact exponent assertions compose checked source arguments, including strict field quotients. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.RangeArgument
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Each source exponent assertion retains its original argument evaluation and both demanded range reads. -/
structure Evidence where
  /-- The original source expression is reconstructed at its exact symbolic value. -/
  argument : ArgumentEvidence
  /-- Both demanded addresses and the exact complement product are independently checked. -/
  range : ExponentRange.Evidence

/-- Check a complete static or runtime exponent assertion without changing its source expression. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation)
    (statement : Stmt) (evidence : Evidence) : Bool :=
  match statement with
  | .assertLt _ expression bound => match evidence.argument.check ast map premises expression with
    | some (.scalar value) => match bound with
      | .const n => n < 2 ^ 64 - 1 && ExponentRange.check premises value (.constant (ofK (gpow n))) evidence.range
      | .runtime expression => match map.encode ast expression with
        | some (.scalar upper) => ExponentRange.check premises value upper evidence.range
        | _ => false
    | _ => false
  | _ => false

/-- A checked literal range retains its exact root equation for subsequent source statements. -/
def facts (ast : Ast) (map : FrameMap) (premises : List Equation)
    (statement : Stmt) (evidence : Evidence) : List Equation :=
  match statement with
  | .assertLt _ expression (.const upper) =>
    match evidence.argument.check ast map premises expression with
    | some (.scalar value) => premises ++ [⟨FiniteRoots.term value 0 upper, .constant 0⟩]
    | _ => premises
  | _ => premises

/-- Retaining an established literal range adds only its proved finite root equation on the same image. -/
theorem facts_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (statement : Stmt) (evidence : Evidence) (accepted : check ast map premises statement evidence = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) :
    ∀ eq ∈ facts ast map premises statement evidence, eq.Holds image.read fp := by
  cases statement <;> try exact valid
  rename_i line expression bound
  cases bound with
  | runtime expression => exact valid
  | const upper =>
    cases encoded : evidence.argument.check ast map premises expression with
    | none => simpa only [facts, encoded] using valid
    | some term =>
      cases term <;> try simpa only [facts, encoded] using valid
      rename_i value
      simp only [check, encoded, Bool.and_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨k, n, evaluated, boundRead, less, belowOrder⟩ :=
        ExponentRange.check_sound premises value _ evidence.range accepted.2 image memoryBound fp valid
      have same : upper = n := gpow_injOn accepted.1 belowOrder (ofK_injective (Option.some.inj boundRead))
      intro eq member
      simp only [facts, encoded, List.mem_append, List.mem_singleton] at member
      rcases member with old | rfl
      · exact valid eq old
      · refine ⟨0, ?_, rfl⟩
        have zero := FiniteRoots.zero (ofK (gpow k)) 0 upper k (by omega) (by omega) rfl
        simpa only [zero] using FiniteRoots.eval value image.read fp _ evaluated 0 upper

/-- Checked argument and range evidence proves the original strict source exponent assertion. -/
theorem check_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (statement : Stmt) (evidence : Evidence) (accepted : check ast map premises statement evidence = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp) (valid : ∀ eq ∈ premises, eq.Holds image.read fp) :
    Statement ast image.read env statement (.next env) := by
  cases statement <;> try cases accepted
  rename_i line expression bound
  cases encoded : evidence.argument.check ast map premises expression with
  | none => simp only [check, encoded] at accepted; contradiction
  | some term =>
    cases term <;> try (simp only [check, encoded] at accepted; contradiction)
    rename_i value
    cases bound with
    | const upper =>
      simp only [check, encoded, Bool.and_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨k, n, evaluated, boundRead, less, belowOrder⟩ :=
        ExponentRange.check_sound premises value _ evidence.range accepted.2 image memoryBound fp valid
      have same : upper = n := gpow_injOn accepted.1 belowOrder (ofK_injective (Option.some.inj boundRead))
      exact .assertLt (evidence.argument.check_sound ast map premises expression _ encoded
        image.read fp env represented valid _ (congrArg (Option.map Value.scalar) evaluated)) (same ▸ less)
    | runtime expressionUpper =>
      cases encodedUpper : map.encode ast expressionUpper with
      | none => simp only [check, encoded, encodedUpper] at accepted; contradiction
      | some term =>
        cases term <;> try (simp only [check, encoded, encodedUpper] at accepted; contradiction)
        rename_i upper
        simp only [check, encoded, encodedUpper] at accepted
        obtain ⟨k, n, evaluated, boundRead, less, belowOrder⟩ :=
          ExponentRange.check_sound premises value upper evidence.range accepted image memoryBound fp valid
        exact .assertLtRuntime
          (evidence.argument.check_sound ast map premises expression _ encoded
            image.read fp env represented valid _ (congrArg (Option.map Value.scalar) evaluated))
          (map.encode_sound ast env image.read fp represented expressionUpper _ _ encodedUpper
            (congrArg (Option.map Value.scalar) boundRead)) less belowOrder

end LeanVmSecurity.Recursion.Translation.Dsl.RangeArgument
