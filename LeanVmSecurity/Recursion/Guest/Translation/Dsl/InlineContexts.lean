/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineInvocation

/-! Scalar expression contexts compose a checked inline invocation inside the original source arithmetic. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An expression context selects a single scalar call while retaining the original arithmetic tree. -/
inductive ScalarContext where
  /-- The selected subexpression is the actual source call. -/
  | hole
  /-- The selected call occurs in the left addition operand. -/
  | addLeft (inner : ScalarContext)
  /-- The selected call occurs in the right addition operand. -/
  | addRight (inner : ScalarContext)
  /-- The selected call occurs in the left multiplication operand. -/
  | mulLeft (inner : ScalarContext)
  /-- The selected call occurs in the right multiplication operand. -/
  | mulRight (inner : ScalarContext)
  /-- The selected call is divided by an independently encoded nonzero literal. -/
  | divLeft (inner : ScalarContext)

/-- Recover the exact source callee and arguments at the certified arithmetic path. -/
def ScalarContext.select : ScalarContext → Expr → Option (String × List Expr)
  | .hole, .call name args => some (name, args)
  | .addLeft inner, .add left _ | .mulLeft inner, .mul left _ | .divLeft inner, .fieldDiv left _ => inner.select left
  | .addRight inner, .add _ right | .mulRight inner, .mul _ right => inner.select right
  | _, _ => none

/-- Encode a pure scalar sibling without accepting a buffer or an unevaluated source call. -/
def FrameMap.encodeScalar (map : FrameMap) (ast : Ast) (e : Expr) : Option Term := do
  let .scalar term ← map.encode ast e | none
  pure term

/-- A defined scalar encoding evaluates the exact original source sibling. -/
theorem FrameMap.encodeScalar_sound (map : FrameMap) (ast : Ast) (env : Env)
    (read : K → Option E) (fp : K) (represented : map.Represents env read fp)
    (e : Expr) (term : Term) (x : E) (encoded : map.encodeScalar ast e = some term)
    (evaluated : term.eval read fp = some x) : Eval ast read env e (.scalar x) := by
  obtain ⟨value, found, rest⟩ := Option.bind_eq_some_iff.mp encoded
  cases value <;> try cases rest
  exact map.encode_sound ast env read fp represented e _ _ found (congrArg (Option.map Value.scalar) evaluated)

/-- Substitute a symbolic returned scalar into the exact selected source arithmetic context. -/
def ScalarContext.encode (ast : Ast) (map : FrameMap) (returned : Term) : ScalarContext → Expr → Option Term
  | .hole, .call _ _ => some returned
  | .addLeft inner, .add left right => do
    pure (.add (← inner.encode ast map returned left) (← map.encodeScalar ast right))
  | .addRight inner, .add left right => do
    pure (.add (← map.encodeScalar ast left) (← inner.encode ast map returned right))
  | .mulLeft inner, .mul left right => do
    pure (.mul (← inner.encode ast map returned left) (← map.encodeScalar ast right))
  | .mulRight inner, .mul left right => do
    pure (.mul (← map.encodeScalar ast left) (← inner.encode ast map returned right))
  | .divLeft inner, .fieldDiv left right => do
    let numerator ← inner.encode ast map returned left
    let .constant denominator ← map.encodeScalar ast right | none
    guard (denominator ≠ 0)
    pure (.mul numerator (.constant denominator⁻¹))
  | _, _ => none

/-- Context substitution reconstructs source evaluation without rewriting its AST or lexical environment. -/
theorem ScalarContext.encode_sound (ast : Ast) (map : FrameMap) (env : Env) (read : K → Option E)
    (fp : K) (represented : map.Represents env read fp) (returned : Term) (x : E)
    (returnedValue : returned.eval read fp = some x) (context : ScalarContext) (e : Expr)
    (name : String) (args : List Expr) (selected : context.select e = some (name, args))
    (invocation : Invoke ast read env name args [.scalar x]) (term : Term) (y : E)
    (encoded : context.encode ast map returned e = some term) (evaluated : term.eval read fp = some y) :
    Eval ast read env e (.scalar y) := by
  induction context generalizing e term y with
  | hole =>
    cases e <;> try cases selected
    cases encoded
    have same : x = y := Option.some.inj (returnedValue.symm.trans evaluated)
    exact same ▸ Eval.call invocation
  | addLeft inner ih =>
    cases e <;> try cases selected
    rename_i left right
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨b, hb, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨u, hu, rest⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨v, hv, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    exact .add (ih left selected a u ha hu)
      (map.encodeScalar_sound ast env read fp represented right b v hb hv)
  | addRight inner ih =>
    cases e <;> try cases selected
    rename_i left right
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨b, hb, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨u, hu, rest⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨v, hv, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    exact .add (map.encodeScalar_sound ast env read fp represented left a u ha hu)
      (ih right selected b v hb hv)
  | mulLeft inner ih =>
    cases e <;> try cases selected
    rename_i left right
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨b, hb, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨u, hu, rest⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨v, hv, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    exact .mul (ih left selected a u ha hu)
      (map.encodeScalar_sound ast env read fp represented right b v hb hv)
  | mulRight inner ih =>
    cases e <;> try cases selected
    rename_i left right
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨b, hb, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    obtain ⟨u, hu, rest⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨v, hv, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    exact .mul (map.encodeScalar_sound ast env read fp represented left a u ha hu)
      (ih right selected b v hb hv)

  | divLeft inner ih =>
    cases e <;> try cases selected
    rename_i left right
    obtain ⟨numerator, numeratorEncoded, tail⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨denominator, denominatorEncoded, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases denominator <;> try cases tail
    rename_i denominator
    obtain ⟨nonzero, same⟩ := guard_some tail
    cases same
    obtain ⟨u, numeratorRead, tail⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨v, inverseRead, same⟩ := Option.bind_eq_some_iff.mp tail
    change some denominator⁻¹ = some v at inverseRead
    have inverseSame := Option.some.inj inverseRead
    subst v
    cases same
    simpa only [div_eq_mul_inv] using
      Eval.fieldDiv (ih left selected numerator u numeratorEncoded numeratorRead)
        (map.encodeScalar_sound ast env read fp represented right (.constant denominator) denominator denominatorEncoded rfl)
        nonzero

/-- A selected scalar call context cannot be a source list-allocation expression. -/
theorem ScalarContext.notList (context : ScalarContext) (e : Expr) (name : String) (args : List Expr)
    (selected : context.select e = some (name, args)) : ∀ es, e ≠ .listLit es := by
  intro es same
  subst e
  cases context <;> cases selected

/-- Check a nested inline invocation and bind the enclosing scalar expression at its exact destination. -/
def checkContextInline (ast : Ast) (premises : List Equation) (map : FrameMap) (context : ScalarContext)
    (parameters : List InlineParameterEvidence) (callee : StaticCertificate) (target : Compiler.FrameBinding)
    (proof : ValueEvidence) (stmt : Stmt) : Option FrameMap := do
  let .let_ _ destination e := stmt | none
  let (name, args) ← context.select e
  let [.scalar returned] ← checkInlineInvocation ast premises map name args parameters callee | none
  let actual ← context.encode ast map returned e
  guard (target.integer = map.integer ast e ∧ (ValueTerm.scalar actual).checkEq premises target.location.term proof)
  pure ((destination, target) :: map)

/-- Nested inline calls reconstruct the actual source expression and preserve every exact caller binding. -/
theorem checkContextInline_sound (ast : Ast) (premises : List Equation) (map : FrameMap)
    (context : ScalarContext) (parameters : List InlineParameterEvidence) (callee : StaticCertificate)
    (target : Compiler.FrameBinding) (proof : ValueEvidence) (stmt : Stmt) (next : FrameMap)
    (checked : checkContextInline ast premises map context parameters callee target proof stmt = some next)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    ∃ final, Statement ast read env stmt (.next final) ∧ next.Represents final read fp := by
  cases stmt <;> try cases checked
  rename_i line destination e
  obtain ⟨selected, selectedChecked, rest⟩ := Option.bind_eq_some_iff.mp checked
  rcases selected with ⟨name, args⟩
  obtain ⟨terms, invocationChecked, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases terms with
  | nil => cases rest
  | cons returned tail =>
    cases tail with
    | cons => cases returned <;> cases rest
    | nil =>
      cases returned <;> try cases rest
      rename_i returned
      obtain ⟨actual, encoded, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨accepted, same⟩ := guard_some rest
      cases same
      obtain ⟨values, invocation, tuple⟩ := checkInlineInvocation_sound ast premises map name args parameters callee
        [.scalar returned] invocationChecked read fp env represented valid
      obtain ⟨value, valueRead, tail⟩ := Option.bind_eq_some_iff.mp tuple
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp valueRead
      change some [Value.scalar x] = some values at tail
      cases tail
      obtain ⟨value, sourceRead, targetRead⟩ := ValueTerm.checkEq_sound premises read fp valid
        (.scalar actual) target.location.term proof accepted.2
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp sourceRead
      have source := context.encode_sound ast map env read fp represented returned x hx e name args
        selectedChecked invocation actual y encoded hy
      have targetValue := target.total_value read fp (.scalar y) (target.location.term_sound read fp ▸ targetRead)
      refine ⟨bind env destination (.scalar y) target.integer, ?_, represented.bind destination target _ targetValue⟩
      have integerSame := accepted.1.trans (map.integer_sound ast e env read fp represented)
      rw [integerSame]
      exact .let_ (context.notList e name args selectedChecked) source

end LeanVmSecurity.Recursion.Translation.Dsl
