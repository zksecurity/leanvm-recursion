/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineContexts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

/-! Scalar call results reconstruct their exact enclosing source binding, store or assertion expression. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ContextStatement
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The scalar expression belonging to a source binding, memory store or equality assertion. -/
def expression : Stmt → Option Expr
  | .let_ _ _ e | .store _ _ _ e => some e
  | .assertEq _ a b => some (.add a b)
  | _ => none

/-- A scalar source expression binds one exact destination or stores through one checked address. -/
inductive Evidence where
  /-- The complete scalar binding retains its integer metadata and actual location. -/
  | binding (target : Compiler.FrameBinding) (proof : ValueEvidence)
  /-- A memory store equates its actual demanded cell with the complete scalar expression. -/
  | store (proof : EqualityProof)
  /-- Equality assertions retain both original expressions through their characteristic-two sum. -/
  | assertion (proof : EqualityProof)

/-- Check the complete enclosing source statement after substituting its returned scalar term. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (context : ScalarContext)
    (returned : Term) (stmt : Stmt) : Evidence → Option FrameMap
  | .binding target proof => do
    let .let_ _ name e := stmt | none
    let actual ← context.encode ast map returned e
    guard (target.integer = map.integer ast e ∧ (ValueTerm.scalar actual).checkEq premises target.location.term proof)
    pure ((name, target) :: map)
  | .store proof => do
    let .store _ base index e := stmt | none
    let actual ← context.encode ast map returned e
    let target ← encodeStore ast map base index
    guard (checkTermEq premises target actual proof)
    pure map
  | .assertion proof => do
    let .assertEq _ a b := stmt | none
    let actual ← context.encode ast map returned (.add a b)
    guard (checkTermEq premises actual (.constant 0) proof)
    pure map

/-- Checked scalar substitution preserves the original source expression and every exact memory access. -/
theorem check_sound (ast : Ast) (map : FrameMap) (premises : List Equation) (context : ScalarContext)
    (returned : Term) (stmt : Stmt) (e : Expr) (name : String) (args : List Expr) (evidence : Evidence) (next : FrameMap)
    (found : expression stmt = some e) (selected : context.select e = some (name, args))
    (checked : check ast map premises context returned stmt evidence = some next)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (x : E)
    (returnedRead : returned.eval read fp = some x) (invocation : Invoke ast read env name args [.scalar x]) :
    ∃ final, Statement ast read env stmt (.next final) ∧ next.Represents final read fp := by
  cases evidence with
  | binding target proof =>
    cases stmt <;> try cases checked
    rename_i line destination original
    cases found
    obtain ⟨actual, encoded, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨accepted, same⟩ := guard_some tail
    cases same
    obtain ⟨value, sourceRead, targetRead⟩ := ValueTerm.checkEq_sound premises read fp valid
      (.scalar actual) target.location.term proof accepted.2
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp sourceRead
    have source := context.encode_sound ast map env read fp represented returned x returnedRead e name args
      selected invocation actual y encoded hy
    have targetValue := target.total_value read fp (.scalar y) (target.location.term_sound read fp ▸ targetRead)
    refine ⟨bind env destination (.scalar y) target.integer, ?_, represented.bind destination target _ targetValue⟩
    have integerSame := accepted.1.trans (map.integer_sound ast e env read fp represented)
    rw [integerSame]
    exact .let_ (context.notList e name args selected) source
  | store proof =>
    cases stmt <;> try cases checked
    rename_i line base index original
    cases found
    obtain ⟨actual, encoded, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨target, address, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨accepted, same⟩ := guard_some tail
    cases same
    obtain ⟨value, stored, evaluated⟩ := checkTermEq_sound premises target actual proof read fp valid accepted
    have source := context.encode_sound ast map env read fp represented returned x returnedRead e name args
      selected invocation actual value encoded evaluated
    exact ⟨env, encodeStore_sound ast map read fp env represented line base index e target value address stored source, represented⟩
  | assertion proof =>
    cases stmt <;> try cases checked
    rename_i line a b
    cases found
    obtain ⟨actual, encoded, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨accepted, same⟩ := guard_some tail
    cases same
    obtain ⟨value, evaluated, zero⟩ := checkTermEq_sound premises actual (.constant 0) proof read fp valid accepted
    have valueZero : value = 0 := (Option.some.inj zero).symm
    subst value
    cases context with
    | addLeft inner =>
      obtain ⟨lhs, leftEncoded, tail⟩ := Option.bind_eq_some_iff.mp encoded
      obtain ⟨rhs, rightEncoded, same⟩ := Option.bind_eq_some_iff.mp tail
      cases same
      obtain ⟨u, leftRead, tail⟩ := Option.bind_eq_some_iff.mp evaluated
      obtain ⟨v, rightRead, sum⟩ := Option.bind_eq_some_iff.mp tail
      exact ⟨env, .assertEq
        (inner.encode_sound ast map env read fp represented returned x returnedRead a name args
          selected invocation lhs u leftEncoded leftRead)
        (map.encodeScalar_sound ast env read fp represented b rhs v rightEncoded rightRead)
        (CharTwo.add_eq_zero.mp (Option.some.inj sum)), represented⟩
    | addRight inner =>
      obtain ⟨lhs, leftEncoded, tail⟩ := Option.bind_eq_some_iff.mp encoded
      obtain ⟨rhs, rightEncoded, same⟩ := Option.bind_eq_some_iff.mp tail
      cases same
      obtain ⟨u, leftRead, tail⟩ := Option.bind_eq_some_iff.mp evaluated
      obtain ⟨v, rightRead, sum⟩ := Option.bind_eq_some_iff.mp tail
      exact ⟨env, .assertEq
        (map.encodeScalar_sound ast env read fp represented a lhs u leftEncoded leftRead)
        (inner.encode_sound ast map env read fp represented returned x returnedRead b name args
          selected invocation rhs v rightEncoded rightRead)
        (CharTwo.add_eq_zero.mp (Option.some.inj sum)), represented⟩
    | hole | mulLeft _ | mulRight _ | divLeft _ => cases selected

end LeanVmSecurity.Recursion.Translation.Dsl.ContextStatement
