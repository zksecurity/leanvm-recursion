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
  let known := Derive.defined premises
  let index := Derive.searchIndex premises known
  let accessed := Term.load value 1
  let leftRead ← Derive.equalityIndexed premises index accessed accessed
  let normalized := (Derive.normalizeIndexed index [] 16 [] value).toList.map (·.1)
  let aliases := value :: normalized ++ (index.originalPaths.getD value []).map (·.1) ++
    normalized.flatMap (fun term => (index.originalPaths.getD term []).map (·.1))
  let products := premises.flatMap fun equation => [equation.left, equation.right]
  let direct := products.flatMap fun term => match term with
    | .mul a b => (if aliases.contains a then [b] else []) ++ (if aliases.contains b then [a] else [])
    | _ => []
  let candidates := direct ++ known.filterMap fun (term, _) => match term with
    | .load complement 1 => some complement
    | _ => none
  candidates.eraseDups.findSome? fun complement => do
    let rightRead ← Derive.equalityIndexed premises index (.load complement 1) (.load complement 1)
    let product ← (Derive.equalityIndexed premises index (.mul (.mul value complement) (.constant (ofK g))) upper).orElse fun _ => do
      let inverse := ofK g⁻¹
      let scaled ← Derive.equalityIndexed premises index (.mul value complement) (.mul upper (.constant inverse))
      let defined ← Derive.equalityIndexed premises index upper upper
      pure (.trans (.mul scaled (.constant (ofK g)))
        (.trans (.mulAssoc defined (.constant inverse) (.constant (ofK g)))
          (.trans (.mul defined (.constantMul inverse (ofK g))) (.mulOne defined))))
    let evidence : RangeArgument.Evidence := ⟨argument, ⟨complement, leftRead, rightRead, product⟩⟩
    guard (RangeArgument.check ast map premises statement evidence)
    pure evidence

end LeanVmSecurity.Recursion.Translation.Dsl.RangeArgumentSynthesis
