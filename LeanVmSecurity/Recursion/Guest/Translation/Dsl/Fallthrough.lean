/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineContexts

/-! Finite fallthrough derivations preserve source lexical environments through static branches and unrolls. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Fallthrough
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A finite iteration-body derivation checks every selected operation and every static expansion. -/
inductive Certificate where
  /-- Falling off a body preserves the complete current environment. -/
  | done
  /-- Check one exact scalar or buffer operation. -/
  | step (clause : FrameClause) (rest : Certificate)
  /-- Select the arm determined by checked integer metadata. -/
  | branch (rest : Certificate)
  /-- Expand every statically bounded iteration by counter substitution. -/
  | unroll (rest : Certificate)
  /-- Execute a complete inline statement call without altering the caller scope. -/
  | inlineCall (parameters : List InlineParameterEvidence) (callee : StaticCertificate) (rest : Certificate)
  /-- Bind every result of a complete inline call to its exact caller-frame alias. -/
  | inlineBind (parameters : List InlineParameterEvidence) (callee : StaticCertificate)
      (targets : List Compiler.FrameBinding) (proofs : List ValueEvidence) (rest : Certificate)

  /-- Evaluate a checked inline call inside the original scalar expression before binding its result. -/
  | inlineContext (context : ScalarContext) (parameters : List InlineParameterEvidence)
      (callee : StaticCertificate) (target : Compiler.FrameBinding) (proof : ValueEvidence) (rest : Certificate)

/-- Check a complete fallthrough body against established instruction facts. -/
def check (ast : Ast) (premises : List Equation) (map : FrameMap) (body : List Stmt) :
    Certificate → Option FrameMap
  | .done => if body.isEmpty then some map else none
  | .step clause certificate => match body with
    | stmt :: rest => do
      let next ← checkFrameStep ast map premises stmt clause
      check ast premises next rest certificate
    | _ => none
  | .branch certificate => match body with
    | .if_ _ eq a b yes no _ :: rest => do
      let x ← map.integer ast a
      let y ← map.integer ast b
      check ast premises map ((if (x == y) == eq then yes else no) ++ rest) certificate
    | _ => none
  | .unroll certificate => match body with
    | .unroll _ name lo hi inner :: rest => do
      let l ← map.integer ast lo
      let h ← map.integer ast hi
      guard (l ≤ h)
      check ast premises map (unrollBody name inner l (h - l) ++ rest) certificate
    | _ => none

  | .inlineCall parameters callee certificate => do
    let .call _ name args :: rest := body | none
    let _ ← checkInlineInvocation ast premises map name args parameters callee
    check ast premises map rest certificate
  | .inlineBind parameters callee targets proofs certificate => do
    let stmt :: rest := body | none
    let (name, args, names) ← inlineBinding stmt
    guard (map.integer ast (.call name args) = none)
    let terms ← checkInlineInvocation ast premises map name args parameters callee
    let next ← checkInlineResults premises map names terms targets proofs
    check ast premises next rest certificate

  | .inlineContext context parameters callee target proof certificate => do
    let stmt :: rest := body | none
    let next ← checkContextInline ast premises map context parameters callee target proof stmt
    check ast premises next rest certificate

/-- Fallthrough on an appended block factors into both complete blocks without an early return. -/
theorem append {ast : Ast} {read : K → Option E} {env final : Env} (first rest : List Stmt)
    (execution : Block ast read env (first ++ rest) (.next final)) :
    ∃ middle, Block ast read env first (.next middle) ∧ Block ast read middle rest (.next final) := by
  rcases Block.append_cases first rest (.next final) execution with parts | ⟨values, same, _⟩
  · exact parts
  · cases same

/-- Accepted fallthrough checking reconstructs all source operations and their exact final bindings. -/
theorem check_sound (ast : Ast) (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (certificate : Certificate)
    (map result : FrameMap) (body : List Stmt) (env : Env)
    (represented : map.Represents env read fp)
    (checked : check ast premises map body certificate = some result) :
    ∃ final, Block ast read env body (.next final) ∧ result.Represents final read fp := by
  induction certificate generalizing map body env with
  | done =>
    cases body with
    | nil => cases checked; exact ⟨env, .nil, represented⟩
    | cons => cases checked
  | step clause certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨next, stepChecked, tailChecked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨middle, sourceStep, middleMap⟩ := checkFrameStep_sound ast map premises read fp env represented valid
        stmt clause next stepChecked
      obtain ⟨final, sourceTail, finalMap⟩ := ih next rest middle middleMap tailChecked
      exact ⟨final, .next sourceStep sourceTail, finalMap⟩
  | branch certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line eq a b yes no force
      obtain ⟨x, left, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨y, right, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨final, selected, finalMap⟩ := ih map _ env represented tail
      obtain ⟨middle, arm, continuation⟩ := append _ rest selected
      exact ⟨final, .next (.ifConst ((map.integer_sound ast a env read fp represented) ▸ left)
        ((map.integer_sound ast b env read fp represented) ▸ right) arm) continuation, finalMap⟩
  | unroll certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name lo hi inner
      obtain ⟨l, left, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨h, right, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨order, tail⟩ := guard_some tail
      obtain ⟨final, selected, finalMap⟩ := ih map _ env represented tail
      obtain ⟨middle, expanded, continuation⟩ := append _ rest selected
      have source := unrollBody_sound ast read name inner l (h - l) env (.next middle) expanded
      rw [Nat.add_sub_of_le order] at source
      exact ⟨final, .next (.unroll ((map.integer_sound ast lo env read fp represented) ▸ left)
        ((map.integer_sound ast hi env read fp represented) ▸ right) order source) continuation, finalMap⟩
  | inlineCall parameters callee certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name args
      obtain ⟨terms, invocationChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨values, invocation, _⟩ := checkInlineInvocation_sound ast premises map name args parameters callee terms
        invocationChecked read fp env represented valid
      obtain ⟨final, source, finalMap⟩ := ih map rest env represented tail
      exact ⟨final, .next (.call invocation) source, finalMap⟩
  | inlineBind parameters callee targets proofs certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨decoded, decodedProof, tail⟩ := Option.bind_eq_some_iff.mp checked
      rcases decoded with ⟨name, args, names⟩
      obtain ⟨noInteger, tail⟩ := guard_some tail
      obtain ⟨terms, invocationChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨next, resultsChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨values, invocation, tuple⟩ := checkInlineInvocation_sound ast premises map name args parameters callee terms
        invocationChecked read fp env represented valid
      obtain ⟨width, middle, bindings, middleMap⟩ := checkInlineResults_sound ast premises read fp valid names terms
        targets proofs map next env represented values tuple resultsChecked
      have sourceStep := inlineBinding_sound ast read env middle stmt name args names values decodedProof invocation
        ((map.integer_sound ast (.call name args) env read fp represented).symm.trans noInteger) width bindings
      obtain ⟨final, source, finalMap⟩ := ih next rest middle middleMap tail
      exact ⟨final, .next sourceStep source, finalMap⟩

  | inlineContext context parameters callee target proof certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨next, contextChecked, tailChecked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨middle, sourceStep, middleMap⟩ := checkContextInline_sound ast premises map context parameters callee
        target proof stmt next contextChecked read fp env represented valid
      obtain ⟨final, sourceTail, finalMap⟩ := ih next rest middle middleMap tailChecked
      exact ⟨final, .next sourceStep sourceTail, finalMap⟩

end LeanVmSecurity.Recursion.Translation.Dsl.Fallthrough
