/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Inline

/-! Inline return bindings retain exact physical aliases and bind each tuple component in source order. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Check every inline result binding without substituting a by-value buffer copy for its physical alias. -/
def checkInlineResults (premises : List Equation) : FrameMap → List String → List ValueTerm →
    List Compiler.FrameBinding → List ValueEvidence → Option FrameMap
  | map, [], [], [], [] => some map
  | map, name :: names, actual :: actuals, target :: targets, evidence :: proofs => do
    guard (target.integer = none ∧ actual.checkEq premises target.location.term evidence)
    checkInlineResults premises ((name, target) :: map) names actuals targets proofs
  | _, _, _, _, _ => none

/-- Checked inline results bind the complete source tuple and preserve every exact caller-frame location. -/
theorem checkInlineResults_sound (ast : Ast) (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (names : List String) (terms : List ValueTerm)
    (targets : List Compiler.FrameBinding) (proofs : List ValueEvidence) (map result : FrameMap)
    (env : Env) (represented : map.Represents env read fp) (values : List Value)
    (tuple : valueTuple read fp terms = some values)
    (checked : checkInlineResults premises map names terms targets proofs = some result) :
    names.length = values.length ∧ ∃ final, Bindings ast read env names values final ∧ result.Represents final read fp := by
  induction names generalizing terms targets proofs map env values with
  | nil =>
    cases terms <;> cases targets <;> cases proofs <;> cases checked
    cases tuple
    exact ⟨rfl, env, .nil, represented⟩
  | cons name names ih =>
    cases terms with
    | nil => cases targets <;> cases proofs <;> cases checked
    | cons term terms =>
      cases targets with
      | nil => cases proofs <;> cases checked
      | cons target targets =>
        cases proofs with
        | nil => cases checked
        | cons proof proofs =>
          obtain ⟨accepted, rest⟩ := guard_some checked
          obtain ⟨value, actual, destination⟩ := ValueTerm.checkEq_sound premises read fp valid term
            target.location.term proof accepted.2
          simp only [valueTuple, List.mapM_cons] at tuple
          obtain ⟨x, hx, tuple⟩ := Option.bind_eq_some_iff.mp tuple
          have equal : x = value := Option.some.inj (hx.symm.trans actual)
          subst x
          obtain ⟨tail, tailRead, same⟩ := Option.bind_eq_some_iff.mp tuple
          cases same
          have bound := represented.bind name target value
            (Compiler.FrameBinding.total_value target read fp value (target.location.term_sound read fp ▸ destination))
          rw [accepted.1] at bound
          obtain ⟨width, final, bindings, finalMap⟩ := ih terms targets proofs ((name, target) :: map)
            (bind env name value none) bound tail tailRead rest
          exact ⟨congrArg Nat.succ width, final, .cons bindings, finalMap⟩

/-- Common scalar join destinations retain their actual defined reads after every selected arm. -/
def inlineResultFacts (targets : List Compiler.FrameBinding) : List Equation := targets.flatMap fun binding =>
  match binding.location.term with
  | .scalar term => [⟨term, term⟩]
  | _ => []

/-- Every exported join read follows from its independently checked original result equality. -/
theorem inlineResultFacts_sound (premises : List Equation) (map : FrameMap) (names : List String)
    (terms : List ValueTerm) (targets : List Compiler.FrameBinding) (proofs : List ValueEvidence) (next : FrameMap)
    (checked : checkInlineResults premises map names terms targets proofs = some next)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    ∀ eq ∈ inlineResultFacts targets, eq.Holds read fp := by
  induction names generalizing map terms targets proofs with
  | nil => cases terms <;> cases targets <;> cases proofs <;> cases checked; intro eq member; cases member
  | cons name names ih =>
    cases terms with
    | nil => cases targets <;> cases proofs <;> cases checked
    | cons term terms =>
      cases targets with
      | nil => cases proofs <;> cases checked
      | cons target targets =>
        cases proofs with
        | nil => cases checked
        | cons proof proofs =>
          obtain ⟨accepted, tail⟩ := guard_some checked
          have restValid := ih ((name, target) :: map) terms targets proofs tail
          intro eq member
          simp only [inlineResultFacts, List.flatMap_cons, List.mem_append] at member
          rcases member with current | later
          · obtain ⟨value, _, access⟩ := ValueTerm.checkEq_sound premises read fp valid term target.location.term proof accepted.2
            cases selected : target.location.term with
            | scalar operand =>
              simp only [selected, List.mem_singleton] at current
              subst eq
              rw [selected] at access
              obtain ⟨x, accessed, rfl⟩ := Option.map_eq_some_iff.mp access
              exact ⟨x, accessed, accessed⟩
            | buffer | bufferAt | heapRun | array => simp only [selected] at current; cases current
          · exact restValid eq later

/-- Identify exactly the scalar-call or tuple-call binding statement represented by a certificate. -/
def inlineBinding : Stmt → Option (String × List Expr × List String)
  | .let_ _ destination (.call name args) => some (name, args, [destination])
  | .letTuple _ destinations name args => some (name, args, destinations)
  | _ => none

/-- A decoded call binding executes the actual source call and binds every result in source order. -/
theorem inlineBinding_sound (ast : Ast) (read : K → Option E) (env final : Env) (stmt : Stmt)
    (name : String) (args : List Expr) (names : List String) (values : List Value)
    (decoded : inlineBinding stmt = some (name, args, names))
    (invocation : Invoke ast read env name args values)
    (noInteger : bindingInteger ast env (.call name args) = none)
    (width : names.length = values.length) (bindings : Bindings ast read env names values final) :
    Statement ast read env stmt (.next final) := by
  cases stmt <;> try cases decoded
  case let_ line destination e =>
    cases e <;> try cases decoded
    cases values with
    | nil => cases width
    | cons value values =>
      have empty : values = [] := List.eq_nil_of_length_eq_zero (by simpa only [List.length_cons, List.length_singleton, List.length_nil, Nat.succ_inj] using width.symm)
      subst values
      cases bindings
      rename_i tail
      cases tail
      have source := Statement.let_ (ast := ast) (read := read) (env := env) (line := line) (name := destination)
        (fun _ h => Expr.noConfusion h) (Eval.call invocation)
      rw [noInteger] at source
      exact source
  case letTuple =>
    exact .tuple invocation width bindings

end LeanVmSecurity.Recursion.Translation.Dsl
