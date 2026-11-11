/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

/-! Match targets preserve the exact ordered mixture of lexical bindings and checked memory writes. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.TargetBindings
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A result target carries its exact lexical binding or independently checked physical cell equality. -/
inductive Evidence where
  /-- A named source result retains its exact compiler descriptor. -/
  | name (binding : Compiler.FrameBinding) (proof : ValueEvidence)
  /-- A source memory target retains the actual checked store address. -/
  | cell (proof : EqualityProof)

/-- Check every target under the environment established by all preceding named results. -/
def check (ast : Ast) (premises : List Equation) : FrameMap → List Expr → List ValueTerm →
    List Evidence → Option FrameMap
  | map, [], [], [] => some map
  | map, .var name :: targets, term :: terms, .name binding proof :: evidence => do
    guard (binding.integer = none ∧ term.checkEq premises binding.location.term proof)
    check ast premises ((name, binding) :: map) targets terms evidence
  | map, .index base index :: targets, .scalar value :: terms, .cell proof :: evidence => do
    let address ← encodeStore ast map base index
    guard (checkTermEq premises address value proof)
    check ast premises map targets terms evidence
  | _, _, _, _ => none

/-- A demanded encoded store address supplies exactly the source memory target's access premises. -/
theorem cell_sound (ast : Ast) (map : FrameMap) (read : K → Option E) (fp : K)
    (env : Env) (represented : map.Represents env read fp) (base index : Expr)
    (address : Term) (x : E) (encoded : encodeStore ast map base index = some address)
    (accessed : address.eval read fp = some x) (targets : List Expr) (values : List Value) (final : Env)
    (continuation : Targets ast read env targets values final) :
    Targets ast read env (.index base index :: targets) (.scalar x :: values) final := by
  obtain ⟨baseTerm, baseEncoded, tail⟩ := Option.bind_eq_some_iff.mp encoded
  cases baseTerm with
  | buffer offset size =>
    obtain ⟨k, integerRead, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨bound, same⟩ := guard_some tail
    cases same
    exact .stack (map.encode_sound ast env read fp represented base _ _ baseEncoded rfl)
      ((map.integer_sound ast index env read fp represented) ▸ integerRead) bound
      (by simpa only [Term.eval, mul_assoc] using accessed) continuation
  | bufferAt frame offset size =>
    obtain ⟨k, integerRead, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨bound, same⟩ := guard_some tail
    cases same
    obtain ⟨pointer, pointerRead, remaining⟩ := Option.bind_eq_some_iff.mp accessed
    obtain ⟨inside, stored⟩ := guard_some remaining
    have baseEval : (ValueTerm.bufferAt frame offset size).eval read fp =
        some (.buffer (pointer.limb 0 * offset) size) := by
      rw [ValueTerm.eval, Compiler.resolveFrame_of read fp frame pointer pointerRead inside]
      rfl
    exact .stack (map.encode_sound ast env read fp represented base _ _ baseEncoded baseEval)
      ((map.integer_sound ast index env read fp represented) ▸ integerRead) bound
      (by simpa only [mul_assoc] using stored) continuation
  | scalar pointer =>
    obtain ⟨indexTerm, indexEncoded, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases indexTerm with
    | scalar value =>
      cases tail
      obtain ⟨product, productRead, tail⟩ := Option.bind_eq_some_iff.mp accessed
      obtain ⟨inside, stored⟩ := guard_some tail
      obtain ⟨p, pointerRead, tail⟩ := Option.bind_eq_some_iff.mp productRead
      obtain ⟨i, indexRead, same⟩ := Option.bind_eq_some_iff.mp tail
      cases same
      exact .heap
        (map.encode_sound ast env read fp represented base _ _ baseEncoded (congrArg (Option.map Value.scalar) pointerRead))
        (map.encode_sound ast env read fp represented index _ _ indexEncoded (congrArg (Option.map Value.scalar) indexRead))
        inside (by simpa only [mul_one] using stored) continuation
    | buffer | bufferAt | heapRun | array => cases tail
  | heapRun | array => cases tail

/-- Accepted target checking reconstructs the complete original target relation and exact successor environment. -/
theorem check_sound (ast : Ast) (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (targets : List Expr) (terms : List ValueTerm)
    (evidence : List Evidence) (map next : FrameMap) (env : Env)
    (represented : map.Represents env read fp) (values : List Value)
    (tuple : valueTuple read fp terms = some values)
    (accepted : check ast premises map targets terms evidence = some next) :
    ∃ final, Targets ast read env targets values final ∧ next.Represents final read fp := by
  induction targets generalizing terms evidence map env values with
  | nil =>
    cases terms <;> cases evidence <;> cases accepted
    cases tuple
    exact ⟨env, .nil, represented⟩
  | cons target targets ih =>
    cases terms with
    | nil => cases target <;> cases evidence <;> cases accepted
    | cons term terms =>
      cases evidence with
      | nil => cases target <;> cases term <;> cases accepted
      | cons head evidence =>
        cases target <;> cases head <;> try cases accepted
        case index.name => cases term <;> cases accepted
        case var.name name binding proof =>
          obtain ⟨checked, tail⟩ := guard_some accepted
          obtain ⟨value, termRead, targetRead⟩ := ValueTerm.checkEq_sound premises read fp valid term
            binding.location.term proof checked.2
          simp only [valueTuple, List.mapM_cons] at tuple
          obtain ⟨head, headRead, tuple⟩ := Option.bind_eq_some_iff.mp tuple
          have same : head = value := Option.some.inj (headRead.symm.trans termRead)
          subst head
          obtain ⟨rest, restRead, same⟩ := Option.bind_eq_some_iff.mp tuple
          cases same
          have nextRepresents := represented.bind name binding value
            (Compiler.FrameBinding.total_value binding read fp value (binding.location.term_sound read fp ▸ targetRead))
          rw [checked.1] at nextRepresents
          obtain ⟨final, source, representedFinal⟩ := ih terms evidence ((name, binding) :: map)
            (bind env name value none) nextRepresents rest restRead tail
          exact ⟨final, .name source, representedFinal⟩
        case index.cell base index proof =>
          cases term <;> try cases accepted
          rename_i value
          obtain ⟨address, encoded, tail⟩ := Option.bind_eq_some_iff.mp accepted
          obtain ⟨checked, tail⟩ := guard_some tail
          obtain ⟨word, addressRead, valueRead⟩ := checkTermEq_sound premises address value proof read fp valid checked
          have termRead : (ValueTerm.scalar value).eval read fp = some (.scalar word) :=
            congrArg (Option.map Value.scalar) valueRead
          simp only [valueTuple, List.mapM_cons] at tuple
          obtain ⟨head, headRead, tuple⟩ := Option.bind_eq_some_iff.mp tuple
          have same : head = .scalar word := Option.some.inj (headRead.symm.trans termRead)
          subst head
          obtain ⟨rest, restRead, same⟩ := Option.bind_eq_some_iff.mp tuple
          cases same
          obtain ⟨final, source, representedFinal⟩ := ih terms evidence map env represented rest restRead tail
          exact ⟨final, cell_sound ast map read fp env represented base index address word encoded addressRead
            targets rest final source, representedFinal⟩

end LeanVmSecurity.Recursion.Translation.Dsl.TargetBindings
