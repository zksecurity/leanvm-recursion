/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.TargetBindings
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis

/-! Ordered match-result search consumes compiler descriptors only for newly bound lexical names. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.TargetBindingsSynthesis

/-- Construct each exact lexical or physical target under the preceding target bindings. -/
def construct (ast : Ast) (premises : List Equation) : FrameMap → List Expr → List ValueTerm →
    List Compiler.FrameBinding → Option (List TargetBindings.Evidence × FrameMap)
  | map, [], [], [] => some ([], map)
  | map, .var name :: targets, value :: values, binding :: bindings => do
    let proof ← Synthesis.binding premises value binding.location.term
    let (rest, next) ← construct ast premises ((name, binding) :: map) targets values bindings
    pure (.name binding proof :: rest, next)
  | map, .index base index :: targets, .scalar value :: values, bindings => do
    let address ← encodeStore ast map base index
    let proof ← Derive.equality premises address value
    let (rest, next) ← construct ast premises map targets values bindings
    pure (.cell proof :: rest, next)
  | _, _, _, _ => none

/-- Every emitted target sequence passes the independent complete target checker. -/
def candidate (ast : Ast) (premises : List Equation) (map : FrameMap) (targets : List Expr)
    (terms : List ValueTerm) (bindings : List Compiler.FrameBinding) :
    Option (List TargetBindings.Evidence × FrameMap) := do
  let (evidence, next) ← construct ast premises map targets terms bindings
  guard (TargetBindings.check ast premises map targets terms evidence == some next)
  pure (evidence, next)

end LeanVmSecurity.Recursion.Translation.Dsl.TargetBindingsSynthesis
