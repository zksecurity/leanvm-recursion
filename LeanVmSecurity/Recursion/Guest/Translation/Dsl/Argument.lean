/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameCheck

/-! Source argument certificates retain the original expression and justify strict field division from executed constraints. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An argument either has a direct symbolic encoding or a checked quotient with an actually nonzero denominator. -/
inductive ArgumentEvidence where
  /-- The existing exact scalar or buffer encoding preserves the original source expression. -/
  | encoded
  /-- A quotient is bound to its actual instruction term with independent nonzero evidence. -/
  | division (quotient : Term) (multiplication : EqualityProof) (nonzero : NonzeroProof)

/-- Decode the exact symbolic value consumed by a source argument without accepting zero-over-zero advice. -/
def ArgumentEvidence.check (ast : Ast) (map : FrameMap) (premises : List Equation)
    (expression : Expr) : ArgumentEvidence → Option ValueTerm
  | .encoded => map.encode ast expression
  | .division quotient multiplication nonzero => do
    let .fieldDiv a b := expression | none
    let .scalar numerator ← map.encode ast a | none
    let .scalar denominator ← map.encode ast b | none
    guard (Division.checkTerms premises numerator denominator quotient multiplication nonzero)
    pure (.scalar quotient)

/-- Accepted argument encoding reconstructs the original source evaluation at its exact value. -/
theorem ArgumentEvidence.check_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (expression : Expr) (evidence : ArgumentEvidence) (term : ValueTerm)
    (checked : evidence.check ast map premises expression = some term)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (value : Value)
    (evaluated : term.eval read fp = some value) : Eval ast read env expression value := by
  cases evidence with
  | encoded => exact map.encode_sound ast env read fp represented expression term value checked evaluated
  | division quotient multiplication nonzero =>
    cases expression <;> try cases checked
    rename_i a b
    obtain ⟨left, ha, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases left <;> try cases tail
    rename_i numerator
    obtain ⟨right, hb, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases right <;> try cases tail
    rename_i denominator
    obtain ⟨divisionChecked, same⟩ := guard_some tail
    cases same
    obtain ⟨x, y, hx, hy, nonzeroValue, hq⟩ := Division.checkTerms_sound premises numerator denominator quotient
      multiplication nonzero read fp valid divisionChecked
    have valueEq := (congrArg (Option.map Value.scalar) hq).symm.trans evaluated
    cases valueEq
    exact .fieldDiv
      (map.encode_sound ast env read fp represented a _ _ ha (congrArg (Option.map Value.scalar) hx))
      (map.encode_sound ast env read fp represented b _ _ hb (congrArg (Option.map Value.scalar) hy)) nonzeroValue

end LeanVmSecurity.Recursion.Translation.Dsl
