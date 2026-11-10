/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Argument
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Untrusted argument synthesis retains exact source expressions and independently checks each quotient. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ArgumentSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A literal divisor admits a pure symbolic quotient only after its nonzero fact and exact product are checked. -/
def expression (ast : Ast) (map : FrameMap) (premises : List Equation) (source : Expr) :
    Option (ArgumentEvidence × ValueTerm) := do
  match source with
  | .fieldDiv a b =>
    let .scalar numerator ← map.encode ast a | none
    let .scalar denominator@(.constant value) ← map.encode ast b | none
    guard (value ≠ 0)
    let quotient := Term.mul numerator (.constant value⁻¹)
    let evidence := ArgumentEvidence.division quotient
      (← Derive.equality premises (.mul quotient denominator) numerator)
      (← Derive.nonzero premises denominator)
    pure (evidence, ← evidence.check ast map premises source)
  | _ => pure (.encoded, ← map.encode ast source)

end LeanVmSecurity.Recursion.Translation.Dsl.ArgumentSynthesis
