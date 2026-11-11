/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Abi

/-! Scalar argument bodies retain their original source steps and static branch decisions. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.PureBody
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A scalar argument checks its exact return, ordinary source steps and selected static arms. -/
inductive Certificate where
  /-- The original scalar return requires definedness at its encoded operand. -/
  | returned (proof : EqualityProof)
  /-- Every preceding source step has its ordinary independently checked frame clause. -/
  | step (clause : FrameClause) (rest : Certificate)
  /-- A source branch requires both actual compile-time operands. -/
  | branch (rest : Certificate)

/-- Check a complete scalar body without assuming any source expression evaluator. -/
def check (ast : Ast) (premises : List Equation) (map : FrameMap) (body : List Stmt) : Certificate → Option Term
  | .returned proof => do
    let .return_ _ [expression] :: _ := body | none
    let .scalar term ← map.encode ast expression | none
    guard (checkTermEq premises term term proof)
    pure term
  | .step clause rest => do
    let stmt :: tail := body | none
    let next ← checkFrameStep ast map premises stmt clause
    check ast premises next tail rest
  | .branch rest => do
    let .if_ _ eq left right yes no _ :: tail := body | none
    let a ← map.integer ast left
    let b ← map.integer ast right
    check ast premises map ((if (a == b) == eq then yes else no) ++ tail) rest

/-- Accepted scalar argument bodies execute the unchanged source on the identical memory image. -/
theorem sound (ast : Ast) (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ equation ∈ premises, equation.Holds read fp) (certificate : Certificate)
    (map : FrameMap) (body : List Stmt) (env : Env) (represented : map.Represents env read fp)
    (term : Term) (checked : check ast premises map body certificate = some term) :
    ∃ value, Block ast read env body (.returned [.scalar value]) ∧ term.eval read fp = some value := by
  induction certificate generalizing map body env term with
  | returned proof =>
    cases body with
    | nil => cases checked
    | cons stmt tail =>
      cases stmt <;> try cases checked
      rename_i line expressions
      cases expressions with
      | nil => cases checked
      | cons expression rest =>
        cases rest <;> try cases checked
        obtain ⟨value, encoded, tail⟩ := Option.bind_eq_some_iff.mp checked
        cases value <;> try cases tail
        rename_i actual
        obtain ⟨accepted, same⟩ := guard_some tail
        cases same
        obtain ⟨value, accessed, _⟩ := checkTermEq_sound premises term term proof read fp valid accepted
        refine ⟨value, .returned (.return_ (.cons ?_ .nil)), accessed⟩
        exact map.encode_sound ast env read fp represented expression (.scalar term) (.scalar value) encoded
          (congrArg (Option.map Value.scalar) accessed)
  | step clause rest ih =>
    cases body with
    | nil => cases checked
    | cons stmt tail =>
      obtain ⟨next, accepted, checked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨middle, source, matched⟩ := checkFrameStep_sound ast map premises read fp env represented valid stmt clause next accepted
      obtain ⟨value, sourceTail, accessed⟩ := ih next tail middle matched term checked
      exact ⟨value, .next source sourceTail, accessed⟩
  | branch rest ih =>
    cases body with
    | nil => cases checked
    | cons stmt tail =>
      cases stmt <;> try cases checked
      rename_i line eq left right yes no force
      obtain ⟨a, leftChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨b, rightChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
      have leftValue := (map.integer_sound ast left env read fp represented) ▸ leftChecked
      have rightValue := (map.integer_sound ast right env read fp represented) ▸ rightChecked
      obtain ⟨value, source, accessed⟩ := ih map _ env represented term checked
      refine ⟨value, ?_, accessed⟩
      rcases Block.append_cases _ tail (.returned [.scalar value]) source with ⟨middle, arm, continuation⟩ | ⟨out, same, arm⟩
      · exact .next (.ifConst leftValue rightValue arm) continuation
      · cases same
        exact .returned (.ifConst leftValue rightValue arm)

end LeanVmSecurity.Recursion.Translation.Dsl.PureBody
