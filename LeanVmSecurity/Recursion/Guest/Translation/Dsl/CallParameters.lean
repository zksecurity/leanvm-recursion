/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameTransfers
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Argument

/-! Source parameter environments for calls through arbitrary advised frame pointers. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Caller ABI values preserve exact local scalar terms and buffer addresses. -/
def ValueTerm.abi : ValueTerm → Option AbiValue
  | .scalar term => some (.scalar term)
  | .buffer offset size => some (.buffer (.frame 1) offset size)
  | .bufferAt frame offset size => some (.buffer frame offset size)
  | _ => none

/-- Caller ABI conversion preserves values without resolving unused buffer cells. -/
theorem ValueTerm.abi_sound (term : ValueTerm) (abi : AbiValue) (read : K → Option E) (fp : K)
    (converted : term.abi = some abi) : abi.eval read fp = term.eval read fp := by
  cases term with
  | scalar term => cases converted; rfl
  | buffer offset size =>
    cases converted
    exact AbiValue.buffer_eval read fp fp offset (.frame 1) size (by simp only [Term.eval, mul_one])
  | bufferAt frame offset size => cases converted; exact AbiValue.buffer_resolve read fp frame offset size
  | heapRun | array => cases converted

/-- A runtime call parameter certifies its Const substitution or transfer through the actual advised frame pointer. -/
inductive CallParameterEvidence where
  /-- Resolve the actual Const expression using the caller's static environment. -/
  | const
  /-- Transfer a runtime argument into the exact callee location. -/
  | runtime (location : Compiler.Location) (expression : ArgumentEvidence) (transfer : AbiTransferEvidence)

/-- Check exact callee bindings using caller expressions and cross-frame ABI transfers. -/
def checkCallParameters (ast : Ast) (caller : FrameMap) (frame : Term) (premises : List Equation) (bases : List Term) :
    List Param → List Expr → List CallParameterEvidence → Option FrameMap
  | [], [], [] => some []
  | ⟨name, .const⟩ :: ps, e :: es, .const :: certificates => do
    let replacement ← constArgument ast (caller.environment (fun _ => none) 1) e
    let binding ← match replacement with
      | .lit n => some (⟨some n, .constant (n, n / 2 ^ 64, 0)⟩ : Compiler.FrameBinding)
      | .gpow n => some ⟨none, .address none n none⟩
      | _ => none
    pure ((name, binding) :: (← checkCallParameters ast caller frame premises bases ps es certificates))
  | ⟨name, .runtime shape⟩ :: ps, e :: es, .runtime location expression transfer :: certificates => do
    let actual ← expression.check ast caller premises e
    let direct ← actual.abi
    let formal ← location.term.inFrame frame
    guard (checkAbiTransfer premises bases shape direct formal transfer)
    pure ((name, ⟨none, location⟩) :: (← checkCallParameters ast caller frame premises bases ps es certificates))
  | _, _, _ => none

/-- Checked call parameters satisfy source invocation at the exact advised callee frame and compiler locations. -/
theorem checkCallParameters_sound (ast : Ast) (caller : FrameMap) (frame : Term) (premises : List Equation) (bases : List Term)
    (read : K → Option E) (fp callee : K) (env : Env) (represents : caller.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (baseValid : ∀ term ∈ bases, BaseFact read fp term)
    (pointer : frame.eval read fp = some (ofK callee)) (params : List Param) (args : List Expr)
    (certificates : List CallParameterEvidence) (result : FrameMap)
    (checked : checkCallParameters ast caller frame premises bases params args certificates = some result) :
    ∃ formal, Parameters ast read env false params args formal ∧ result.Represents formal read callee := by
  induction params generalizing args certificates result with
  | nil =>
    cases args <;> cases certificates <;> cases checked
    exact ⟨[], .nil, by intro name; rfl⟩
  | cons param params ih =>
    rcases param with ⟨name, kind⟩
    cases args with
    | nil => cases kind <;> cases certificates <;> cases checked
    | cons e es =>
      cases certificates with
      | nil => cases kind <;> cases checked
      | cons certificate certificates =>
        cases kind with
        | const =>
          cases certificate with
          | runtime => cases checked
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
              change (checkCallParameters ast caller frame premises bases params es certificates >>= fun tail =>
                some ((name, ⟨some n, .constant (n, n / 2 ^ 64, 0)⟩) :: tail)) = some result at rest
              obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
              cases same
              obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
              refine ⟨bind formal name (.scalar (literal n)) (some n), .const sourceConst parameters, ?_⟩
              exact represented.bind name ⟨some n, .constant (n, n / 2 ^ 64, 0)⟩ _ rfl
            case gpow n =>
              change (checkCallParameters ast caller frame premises bases params es certificates >>= fun tail =>
                some ((name, ⟨none, .address none n none⟩) :: tail)) = some result at rest
              obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
              cases same
              obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
              refine ⟨bind formal name (.scalar (ofK (gpow n))) none, .constGPow sourceConst parameters, ?_⟩
              exact represented.bind name ⟨none, .address none n none⟩ _ rfl
        | runtime shape =>
          cases certificate with
          | const => cases checked
          | runtime location expression transfer =>
            obtain ⟨actual, he, rest⟩ := Option.bind_eq_some_iff.mp checked
            obtain ⟨direct, hd, rest⟩ := Option.bind_eq_some_iff.mp rest
            obtain ⟨indirect, hi, rest⟩ := Option.bind_eq_some_iff.mp rest
            obtain ⟨accepted, rest⟩ := guard_some rest
            obtain ⟨tail, ht, same⟩ := Option.bind_eq_some_iff.mp rest
            cases same
            obtain ⟨a, b, ha, hb, transferred⟩ := checkAbiTransfer_sound premises bases read fp valid baseValid shape direct indirect transfer accepted
            obtain ⟨formal, parameters, represented⟩ := ih es certificates tail ht
            have sourceArg := expression.check_sound ast caller premises e actual he read fp env represents valid a
              (actual.abi_sound direct read fp hd ▸ ha)
            refine ⟨bind formal name b none, .runtime sourceArg transferred parameters, ?_⟩
            apply represented.bind name ⟨none, location⟩ b
            exact Compiler.FrameBinding.total_value ⟨none, location⟩ read callee b (location.term_sound read callee ▸
              (ValueTerm.inFrame_sound frame location.term indirect read fp callee pointer hi ▸ hb))

end LeanVmSecurity.Recursion.Translation.Dsl
