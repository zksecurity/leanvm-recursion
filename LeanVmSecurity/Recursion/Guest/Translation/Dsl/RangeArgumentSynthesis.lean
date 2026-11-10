/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangeArgument
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ArgumentSynthesis

/-! Untrusted complement search composes exact source argument evaluation with bounded address evidence. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.RangeArgumentSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every selected complement must pass the complete argument and exponent assertion checker. -/
def candidate (ast : Ast) (premises : List Equation) (map : FrameMap) (statement : Stmt) :
    Option RangeArgument.Evidence := do
  let .assertLt _ expression bound := statement | none
  let (argument, .scalar value) ← ArgumentSynthesis.expression ast map premises expression | none
  let upper ← match bound with
    | .const n => pure (Term.constant (ofK (gpow n)))
    | .runtime expression => do
      let .scalar term ← map.encode ast expression | none
      pure term
  let accessed := Term.load value 1
  let leftRead ← Derive.equality premises accessed accessed
  (Derive.defined premises).findSome? fun (term, _) => do
    let .load complement 1 := term | none
    let rightRead ← Derive.equality premises term term
    let product ← Derive.equality premises (.mul (.mul value complement) (.constant (ofK g))) upper
    let evidence : RangeArgument.Evidence := ⟨argument, ⟨complement, leftRead, rightRead, product⟩⟩
    guard (RangeArgument.check ast map premises statement evidence)
    pure evidence

end LeanVmSecurity.Recursion.Translation.Dsl.RangeArgumentSynthesis
