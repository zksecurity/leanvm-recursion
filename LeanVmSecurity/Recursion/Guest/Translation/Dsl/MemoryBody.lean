/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Control
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentRange

/-! Memory-bounded source certificates compose exponent assertions with exact frame and inline rules. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A finite source-control derivation selects only statically justified expansions. -/
inductive MemoryCertificate where
  /-- Evaluate the complete explicit return tuple. -/
  | returned (evidence : List ValueEvidence)
  /-- Check an exponent assertion through both demanded addresses under the verifier memory bound. -/
  | exponentRange (evidence : ExponentRange.Evidence) (rest : MemoryCertificate)
  /-- Check one ordinary source step and its exact frame-map successor. -/
  | step (clause : FrameClause) (rest : MemoryCertificate)
  /-- Fold an integer comparison using the represented compile-time environment. -/
  | branch (rest : MemoryCertificate)
  /-- Expand a complete static unroll after checking both bounds. -/
  | unroll (rest : MemoryCertificate)
  /-- Execute an exact inline source call in its fresh parameter scope before restoring the caller. -/
  | inlineCall (parameters : List InlineParameterEvidence) (callee rest : MemoryCertificate)
  /-- Bind every scalar or tuple result of an exact inline invocation before checking its caller continuation. -/
  | inlineBind (parameters : List InlineParameterEvidence) (callee : MemoryCertificate)
      (targets : List Compiler.FrameBinding) (proofs : List ValueEvidence) (rest : MemoryCertificate)

/-- Check static control flow and every reachable source assertion until the first return. -/
def checkMemoryBody (ast : Ast) (premises : List Equation) (map : FrameMap) (body : List Stmt) :
    MemoryCertificate → Option (List ValueTerm)
  | .exponentRange evidence certificate => do
    let stmt :: rest := body | none
    guard (ExponentRange.checkStatement ast map premises stmt evidence)
    checkMemoryBody ast premises map rest certificate
  | .returned evidence => match body with
    | .return_ _ es :: _ => checkArguments ast map premises es evidence
    | _ => none
  | .step clause certificate => do
    match body with
    | stmt :: rest =>
      let next ← checkFrameStep ast map premises stmt clause
      checkMemoryBody ast premises next rest certificate
    | _ => none
  | .branch certificate => do
    match body with
    | .if_ _ eq a b yes no _ :: rest =>
      let x ← map.integer ast a
      let y ← map.integer ast b
      checkMemoryBody ast premises map ((if (x == y) == eq then yes else no) ++ rest) certificate
    | _ => none
  | .unroll certificate => do
    match body with
    | .unroll _ name lo hi inner :: rest =>
      let l ← map.integer ast lo
      let h ← map.integer ast hi
      guard (l ≤ h)
      checkMemoryBody ast premises map (unrollBody name inner l (h - l) ++ rest) certificate
    | _ => none

  | .inlineCall parameters callee certificate => do
    let .call _ name args :: rest := body | none
    let f ← ast.function name
    guard f.inline
    let formal ← checkInlineParameters ast map premises f.params args parameters
    let specialized ← map.specialize ast f.params args f.body
    let actual ← checkMemoryBody ast premises formal specialized callee
    guard (actual.length = f.returns.length)
    checkMemoryBody ast premises map rest certificate

  | .inlineBind parameters callee targets proofs certificate => do
    let stmt :: rest := body | none
    let (name, args, names) ← inlineBinding stmt
    guard (map.integer ast (.call name args) = none)
    let f ← ast.function name
    guard f.inline
    let formal ← checkInlineParameters ast map premises f.params args parameters
    let specialized ← map.specialize ast f.params args f.body
    let actual ← checkMemoryBody ast premises formal specialized callee
    guard (actual.length = f.returns.length)
    let next ← checkInlineResults premises map names actual targets proofs
    checkMemoryBody ast premises next rest certificate

/-- Accepted static-control checking executes the original source body with exact tuple values. -/
theorem checkMemoryBody_sound (ast : Ast) (premises : List Equation)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (certificate : MemoryCertificate) (map : FrameMap) (body : List Stmt) (env : Env)
    (represents : map.Represents env image.read fp) (terms : List ValueTerm)
    (checked : checkMemoryBody ast premises map body certificate = some terms) :
    ∃ values, Block ast image.read env body (.returned values) ∧ valueTuple image.read fp terms = some values := by
  induction certificate generalizing map body env terms with
  | exponentRange evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨assertion, tail⟩ := guard_some checked
      obtain ⟨values, source, tuple⟩ := ih map rest env represents terms tail
      exact ⟨values, .next (ExponentRange.checkStatement_sound ast map premises stmt evidence assertion
        image memoryBound fp env represents valid) source, tuple⟩
  | returned evidence =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line es
      obtain ⟨values, args, tuple⟩ := checkArguments_sound ast map premises image.read fp env represents valid es evidence terms checked
      exact ⟨values, .returned (.return_ args), tuple⟩
  | step clause certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨next, hs, ht⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨middle, sourceStep, represented⟩ := checkFrameStep_sound ast map premises image.read fp env represents valid stmt clause next hs
      obtain ⟨values, tail, tuple⟩ := ih next rest middle represented terms ht
      exact ⟨values, .next sourceStep tail, tuple⟩
  | branch certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line eq a b yes no force
      obtain ⟨x, hx, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨y, hy, tail⟩ := Option.bind_eq_some_iff.mp tail
      have left := (map.integer_sound ast a env image.read fp represents) ▸ hx
      have right := (map.integer_sound ast b env image.read fp represents) ▸ hy
      obtain ⟨values, selected, tuple⟩ := ih map _ env represents terms tail
      refine ⟨values, ?_, tuple⟩
      rcases Block.append_cases _ rest (.returned values) selected with ⟨middle, arm, continuation⟩ | ⟨out, same, arm⟩
      · exact .next (.ifConst left right arm) continuation
      · cases same
        exact .returned (.ifConst left right arm)
  | unroll certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name lo hi inner
      obtain ⟨l, hl, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨h, hh, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨order, tail⟩ := guard_some tail
      have low := (map.integer_sound ast lo env image.read fp represents) ▸ hl
      have high := (map.integer_sound ast hi env image.read fp represents) ▸ hh
      obtain ⟨values, expanded, tuple⟩ := ih map _ env represents terms tail
      have width : l + (h - l) = h := Nat.add_sub_of_le order
      refine ⟨values, ?_, tuple⟩
      rcases Block.append_cases _ rest (.returned values) expanded with ⟨middle, iterations, continuation⟩ | ⟨out, same, iterations⟩
      · have loop := unrollBody_sound ast image.read name inner l (h - l) env (.next middle) iterations
        rw [width] at loop
        exact .next (.unroll low high order loop) continuation
      · cases same
        have loop := unrollBody_sound ast image.read name inner l (h - l) env (.returned values) iterations
        rw [width] at loop
        exact .returned (.unroll low high order loop)
  | inlineCall parameters callee certificate ihCallee ihRest =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name args
      obtain ⟨f, found, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨inline, tail⟩ := guard_some tail
      obtain ⟨formal, parametersChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨specialized, specializedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨actual, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨width, tailChecked⟩ := guard_some tail
      obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
        image.read fp env represents valid f.params args parameters formal parametersChecked
      obtain ⟨values, calleeSource, calleeTuple⟩ := ihCallee formal specialized formalEnv formalRepresented actual bodyChecked
      have widthValues : values.length = f.returns.length :=
        (valueTuple_length image.read fp actual values calleeTuple).trans width
      have invocation : Invoke ast image.read env name args values := .body found (inline ▸ parametersSource)
        ((map.specialize_sound ast f.params args f.body env image.read fp represents) ▸ specializedChecked)
        calleeSource (by simp only [inline, ↓reduceIte]) widthValues widthValues
      obtain ⟨output, callerSource, tuple⟩ := ihRest map rest env represents terms tailChecked
      exact ⟨output, .next (.call invocation) callerSource, tuple⟩
  | inlineBind parameters callee targets proofs certificate ihCallee ihRest =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨decoded, foundBinding, tail⟩ := Option.bind_eq_some_iff.mp checked
      rcases decoded with ⟨name, args, names⟩
      obtain ⟨noInteger, tail⟩ := guard_some tail
      obtain ⟨f, found, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨inline, tail⟩ := guard_some tail
      obtain ⟨formal, parametersChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨specialized, specializedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨actual, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨width, tail⟩ := guard_some tail
      obtain ⟨next, resultsChecked, tailChecked⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
        image.read fp env represents valid f.params args parameters formal parametersChecked
      obtain ⟨values, calleeSource, calleeTuple⟩ := ihCallee formal specialized formalEnv formalRepresented actual bodyChecked
      have widthValues : values.length = f.returns.length :=
        (valueTuple_length image.read fp actual values calleeTuple).trans width
      have invocation : Invoke ast image.read env name args values := .body found (inline ▸ parametersSource)
        ((map.specialize_sound ast f.params args f.body env image.read fp represents) ▸ specializedChecked)
        calleeSource (by simp only [inline, ↓reduceIte]) widthValues widthValues
      obtain ⟨count, middle, bindings, represented⟩ := checkInlineResults_sound ast premises image.read fp valid names actual
        targets proofs map next env represents values calleeTuple resultsChecked
      have step := inlineBinding_sound ast image.read env middle stmt name args names values foundBinding invocation
        ((map.integer_sound ast (.call name args) env image.read fp represents).symm.trans noInteger) count bindings
      obtain ⟨output, callerSource, tuple⟩ := ihRest next rest middle represented terms tailChecked
      exact ⟨output, .next step callerSource, tuple⟩

end LeanVmSecurity.Recursion.Translation.Dsl
