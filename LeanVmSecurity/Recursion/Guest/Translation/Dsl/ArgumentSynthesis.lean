/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Argument
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NonzeroCasesSynthesis

/-! Untrusted argument synthesis retains exact source expressions and independently checks each quotient. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ArgumentSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Exact quotient terms come from demanded multiplication operands or a provably nonzero literal inverse. -/
def quotient (premises : List Equation) (numerator denominator : Term) : Option (Term × ArgumentEvidence) := do
  let index := Derive.searchIndex premises (Derive.defined premises)
  let construct : Term → Option (Term × ArgumentEvidence) := fun quotient => do
    let multiplication ← Derive.equalityIndexed premises index (.mul quotient denominator) numerator
    let nonzero ← NonzeroCasesSynthesis.division premises index numerator denominator quotient
    pure (quotient, ArgumentEvidence.division quotient multiplication nonzero)
  let aliases := denominator :: (index.paths.getD denominator []).map (·.1)
  let directed := premises.reverse.flatMap fun equation => [equation.left, equation.right]
  if let some actual := directed.findSome? (fun product => do
      let .mul a b := product | none
      let candidates := (if aliases.contains a then [b] else []) ++ (if aliases.contains b then [a] else [])
      candidates.findSome? construct) then return actual
  if let some actual := premises.findSome? (fun equation =>
      [equation.left, equation.right].findSome? fun product => do
        let .mul a b := product | none
        [a, b].findSome? construct) then return actual
  if let some (.constant value, _) := Derive.normalizeIndexed index [] 8 [] denominator then
    if value ≠ 0 then return ← construct (.mul numerator (.constant value⁻¹))
  none

/-- Recursive operand certificates retain the exact source tree, quotient equations and nonzero facts. -/
def expression (ast : Ast) (map : FrameMap) (premises : List Equation) (source : Expr) :
    Option (ArgumentEvidence × ValueTerm) := do
  if let some term := map.encode ast source then return (.encoded, term)
  match source with
  | .fieldDiv a b =>
    let .scalar numerator ← map.encode ast a | none
    let .scalar denominator ← map.encode ast b | none
    let (_, evidence) ← quotient premises numerator denominator
    pure (evidence, ← evidence.check ast map premises source)
  | .add a b =>
    let (left, _) ← expression ast map premises a
    let (right, _) ← expression ast map premises b
    let evidence := ArgumentEvidence.add left right
    pure (evidence, ← evidence.check ast map premises source)
  | .mul a b =>
    let (left, _) ← expression ast map premises a
    let (right, _) ← expression ast map premises b
    let evidence := ArgumentEvidence.mul left right
    pure (evidence, ← evidence.check ast map premises source)
  | .index a i =>
    let (base, _) ← expression ast map premises a
    let (index, _) ← expression ast map premises i
    let evidence := ArgumentEvidence.heapIndex base index
    pure (evidence, ← evidence.check ast map premises source)
  | _ => none

end LeanVmSecurity.Recursion.Translation.Dsl.ArgumentSynthesis
