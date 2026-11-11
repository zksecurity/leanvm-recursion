/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expressions

/-! Pure pointer scaling retains exact advised locations without demanding unused allocation cells. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Scalar locations use zero only when their exact original symbolic operand is undefined. -/
theorem Compiler.FrameBinding.total_scalar_eval (binding : Compiler.FrameBinding) (term : Term)
    (encoded : binding.location.term = .scalar term) (read : K → Option E) (fp : K) :
    (binding.total read fp).value = .scalar ((term.eval read fp).getD 0) := by
  have fallback : binding.location.defaultValue = .scalar 0 := by
    rcases binding with ⟨int, location⟩
    cases location <;> try rfl
    all_goals simp only [Compiler.Location.term] at encoded
    all_goals cases encoded
  have actual : binding.location.eval read fp = (term.eval read fp).map Value.scalar := by
    rw [← Compiler.Location.term_sound, encoded]
    rfl
  cases evaluated : term.eval read fp <;>
    simp only [Compiler.FrameBinding.total, actual, evaluated, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some, fallback]

/-- A lexical scaling certificate retains the exact compiler destination and literal factor. -/
def checkLexicalScale (ast : Ast) (map : FrameMap) (stmt : Stmt)
    (destination : Compiler.FrameBinding) : Option FrameMap := do
  let .let_ _ name (.mul (.var source) factor) := stmt | none
  let binding ← map.lookup source
  let .scalar base := binding.location.term | none
  let .scalar (.constant scale) ← map.encode ast factor | none
  guard (destination.integer = map.integer ast (.mul (.var source) factor))
  guard (destination.location.term = .scalar (.mul base (.constant scale)))
  pure ((name, destination) :: map)

/-- Scaling a lexical pointer preserves the source value even if its allocation is never accessed. -/
theorem checkLexicalScale_sound (ast : Ast) (map : FrameMap) (stmt : Stmt)
    (destination : Compiler.FrameBinding) (next : FrameMap)
    (checked : checkLexicalScale ast map stmt destination = some next)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp) :
    ∃ final, Statement ast read env stmt (.next final) ∧ next.Represents final read fp := by
  cases stmt <;> try cases checked
  rename_i line name expression
  cases expression <;> try cases checked
  rename_i left factor
  cases left <;> try cases checked
  rename_i source
  obtain ⟨binding, found, tail⟩ := Option.bind_eq_some_iff.mp checked
  cases encoded : binding.location.term <;> simp only [encoded] at tail <;> try cases tail
  rename_i base
  obtain ⟨value, factorEncoded, tail⟩ := Option.bind_eq_some_iff.mp tail
  cases value <;> try cases tail
  rename_i term
  cases term <;> try cases tail
  rename_i scale
  obtain ⟨integerSame, tail⟩ := guard_some tail
  obtain ⟨target, same⟩ := guard_some tail
  cases same
  let x := (base.eval read fp).getD 0
  have sourceValue := binding.total_scalar_eval base encoded read fp
  have located := represented source
  rw [found] at located
  have sourceEval : Eval ast read env (.var source) (.scalar x) := by
    rw [← sourceValue]
    exact .var located
  have factorEval := map.encode_sound ast env read fp represented factor (.scalar (.constant scale))
    (.scalar scale) factorEncoded rfl
  have destinationValue : (destination.total read fp).value = .scalar (x * scale) := by
    rw [destination.total_scalar_eval _ target read fp]
    congr 1
    change ((base.eval read fp >>= fun y => some (y * scale)).getD 0) = _
    cases accessed : base.eval read fp with
    | none =>
      simp only [x, accessed, Option.getD_none]
      change 0 = 0 * scale
      exact (zero_mul scale).symm
    | some value =>
      simp only [x, accessed, Option.getD_some]
      rfl
  refine ⟨bind env name (.scalar (x * scale)) destination.integer, ?_, represented.bind name destination _ destinationValue⟩
  have integer := integerSame.trans (map.integer_sound ast (.mul (.var source) factor) env read fp represented)
  rw [integer]
  exact .let_ (by intro es impossible; cases impossible) (.mul sourceEval factorEval)

end LeanVmSecurity.Recursion.Translation.Dsl
