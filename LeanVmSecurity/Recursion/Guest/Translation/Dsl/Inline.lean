/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Abi

/-! Inline parameters retain exact physical aliases in the caller frame without by-value buffer copies. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A parameter certificate either computes a Const value or verifies its runtime transfer. -/
inductive InlineParameterEvidence where
  /-- Resolve the actual Const expression using the caller's static environment. -/
  | const
  /-- Reuse a lexical variable without resolving unread scalar or buffer locations. -/
  | lexical
  /-- Transfer a runtime argument into the exact callee location. -/
  | runtime (location : Compiler.Location) (transfer : ValueEvidence)

/-- Compute exact inline parameter bindings, retaining arity, shape and Const substitutions. -/
def checkInlineParameters (ast : Ast) (caller : FrameMap) (premises : List Equation) :
    List Param → List Expr → List InlineParameterEvidence → Option FrameMap
  | [], [], [] => some []
  | ⟨name, .const⟩ :: ps, e :: es, .const :: certificates => do
    let replacement ← constArgument ast (caller.environment (fun _ => none) 1) e
    let binding ← match replacement with
      | .lit n => some (⟨some n, .constant (n, n / 2 ^ 64, 0)⟩ : Compiler.FrameBinding)
      | .gpow n => some ⟨none, .address none n none⟩
      | _ => none
    pure ((name, binding) :: (← checkInlineParameters ast caller premises ps es certificates))
  | ⟨name, .runtime .scalar⟩ :: ps, e :: es, .lexical :: certificates => do
    let .var actual := e | none
    let binding ← caller.lookup actual
    pure ((name, ⟨none, binding.location⟩) :: (← checkInlineParameters ast caller premises ps es certificates))
  | ⟨name, .runtime .scalar⟩ :: ps, e :: es, .runtime location transfer :: certificates => do
    let actual ← caller.encode ast e
    guard (actual.checkEq premises location.term transfer)
    pure ((name, ⟨none, location⟩) :: (← checkInlineParameters ast caller premises ps es certificates))
  | ⟨name, .runtime (.stackBuf n)⟩ :: ps, e :: es, .runtime (.stack offset size) transfer :: certificates => do
    guard (size = n)
    let actual ← caller.encode ast e
    guard (actual.checkEq premises (.buffer (gpow offset) size) transfer)
    pure ((name, ⟨none, .stack offset size⟩) :: (← checkInlineParameters ast caller premises ps es certificates))
  | _, _, _ => none

/-- Computed inline parameters satisfy the source calling convention at the exact exported locations. -/
theorem checkInlineParameters_sound (ast : Ast) (caller : FrameMap) (premises : List Equation)
    (read : K → Option E) (fp : K) (env : Env) (represents : caller.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (params : List Param) (args : List Expr)
    (certificates : List InlineParameterEvidence) (result : FrameMap)
    (checked : checkInlineParameters ast caller premises params args certificates = some result) :
    ∃ formal, Parameters ast read env true params args formal ∧ result.Represents formal read fp := by
  induction params generalizing args certificates result with
  | nil =>
    cases args <;> cases certificates <;> cases checked
    exact ⟨[], .nil, by intro name; rfl⟩
  | cons param params ih =>
    rcases param with ⟨name, kind⟩
    cases args with
    | nil =>
      cases kind with
      | const => cases certificates <;> cases checked
      | runtime shape => cases shape <;> cases certificates <;> cases checked
    | cons e es =>
      cases certificates with
      | nil =>
        cases kind with
        | const => cases checked
        | runtime shape => cases shape <;> cases e <;> cases checked
      | cons certificate certificates =>
        cases kind with
        | const =>
          cases certificate with
          | runtime | lexical => cases checked
          | const =>
            obtain ⟨replacement, hc, rest⟩ := Option.bind_eq_some_iff.mp checked
            have sourceConst : constArgument ast env e = some replacement := by
              have same : StaticAgreement (caller.environment (fun _ => none) 1) env := by
                have h := caller.staticAgreement (fun _ => none) read 1 fp
                constructor
                · intro query
                  rw [represents query, ← caller.lookup_environment]
                  exact h.1 query
                · intro query
                  rw [represents query, ← caller.lookup_environment]
                  exact h.2 query
              exact (constArgument_congr ast _ _ same e) ▸ hc
            cases replacement <;> try cases rest
            case lit n =>
              change (checkInlineParameters ast caller premises params es certificates >>= fun tail =>
                some ((name, ⟨some n, .constant (n, n / 2 ^ 64, 0)⟩) :: tail)) = some result at rest
              obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
              cases same
              obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
              refine ⟨bind formal name (.scalar (literal n)) (some n), .const sourceConst parameters, ?_⟩
              exact represented.bind name ⟨some n, .constant (n, n / 2 ^ 64, 0)⟩ _ rfl
            case gpow n =>
              change (checkInlineParameters ast caller premises params es certificates >>= fun tail =>
                some ((name, ⟨none, .address none n none⟩) :: tail)) = some result at rest
              obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
              cases same
              obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
              refine ⟨bind formal name (.scalar (ofK (gpow n))) none, .constGPow sourceConst parameters, ?_⟩
              exact represented.bind name ⟨none, .address none n none⟩ _ rfl
        | runtime shape =>
          cases shape with
          | stackBuf n =>
              cases certificate with
              | const | lexical => cases checked
              | runtime location transfer =>
                cases location <;> try cases checked
                rename_i offset size
                obtain ⟨sizeChecked, rest⟩ := guard_some checked
                obtain ⟨actual, he, rest⟩ := Option.bind_eq_some_iff.mp rest
                obtain ⟨accepted, rest⟩ := guard_some rest
                obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
                cases same
                obtain ⟨a, ha, hb⟩ := ValueTerm.checkEq_sound premises read fp valid actual (.buffer (gpow offset) size) transfer accepted
                have actualValue : a = .buffer (fp * gpow offset) size := (Option.some.inj hb).symm
                subst a
                obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
                have sourceArg := caller.encode_sound ast env read fp represents e actual (.buffer (fp * gpow offset) size) he ha
                subst size
                refine ⟨bind formal name (.buffer (fp * gpow offset) n) none, .inlineStack sourceArg parameters, ?_⟩
                exact represented.bind name ⟨none, .stack offset n⟩ _ rfl
          | scalar =>
              cases certificate with
              | const => cases checked
              | lexical =>
                cases e <;> try cases checked
                rename_i actual
                obtain ⟨binding, located, rest⟩ := Option.bind_eq_some_iff.mp checked
                obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
                cases same
                obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
                have found := represents actual
                rw [located] at found
                refine ⟨bind formal name (binding.total read fp).value none,
                  .inlineScalar (.var found) parameters, ?_⟩
                exact represented.bind name ⟨none, binding.location⟩ _ rfl
              | runtime location transfer =>
                obtain ⟨actual, he, rest⟩ := Option.bind_eq_some_iff.mp checked
                obtain ⟨accepted, rest⟩ := guard_some rest
                obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
                cases same
                obtain ⟨a, ha, hb⟩ := ValueTerm.checkEq_sound premises read fp valid actual location.term transfer accepted
                obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
                have sourceArg := caller.encode_sound ast env read fp represents e actual a he ha
                refine ⟨bind formal name a none, .inlineScalar sourceArg parameters, ?_⟩
                apply represented.bind name ⟨none, location⟩ a
                exact Compiler.FrameBinding.total_value ⟨none, location⟩ read fp a (location.term_sound read fp ▸ hb)

end LeanVmSecurity.Recursion.Translation.Dsl
