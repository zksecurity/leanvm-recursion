/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ByteBound
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NonzeroCasesSynthesis

/-! Untrusted byte-width search distributes Horner scales and checks each initialized byte-table lookup. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ByteBoundSynthesis
open LeanVmSecurity.Field

/-- Literal reconstruction accepts only a complete checked equality to an actual four-byte constant. -/
def literal (premises : List Equation) (index : DerivationIndex) (term : Term) : Option ByteBound.Evidence := do
  let (.constant value, proof) ← Derive.normalizeClosed {index with aliases := false} 32 16 term | none
  guard (ByteBound.Within32 value)
  let certificate := ByteBound.Evidence.equal proof (.literal value)
  guard (certificate.check premises == some term)
  pure certificate

/-- A bounded byte lookup checks every possible selected literal at the identical original endpoint. -/
def finite (premises : List Equation) (index : DerivationIndex) (term : Term) : Option ByteBound.Evidence := do
  let nearby := NonzeroCasesSynthesis.dependencies index 12 [] [term]
  premises.zipIdx.findSome? fun (equation, position) => do
    guard (equation.right == .constant 0)
    let (selector, capacity) ← FiniteRoots.decode equation.left
    guard (0 < capacity ∧ capacity ≤ 256 ∧ nearby.contains selector)
    let branches ← (List.finRange capacity).mapM fun i => do
      let value := Term.constant (ofK (gpow i.val))
      let refined := premises ++ [⟨selector, value⟩]
      literal refined (Derive.refineLiteral index selector value (.premise premises.length)) term
    let certificate := ByteBound.Evidence.cases selector capacity term (.premise position)
      (fun i => branches[i.val]?.getD (.literal 0))
    guard (certificate.check premises == some term)
    pure certificate

/-- Exact original aliases expose arithmetic structure without replacing source operands by advice. -/
def forms (index : DerivationIndex) (term : Term) : List (Term × EqualityProof) :=
  (index.reflexive term).toList.map (term, ·) ++ (index.originalPaths.getD term [])

/-- Recursive width search retains each original Horner operation and its complete literal scale. -/
def scaled (premises : List Equation) (index : DerivationIndex) :
    Nat → List Term → Term → E → Option ByteBound.Evidence
  | 0, _, _, _ => none
  | fuel + 1, visited, term, factor => do
    guard (!visited.contains term)
    let target := Term.mul term (.constant factor)
    if let some proof := literal premises index target then return proof
    let checked := fun certificate => do
      guard (ByteBound.Evidence.check premises certificate == some target)
      pure certificate
    ((forms index term).findSome? fun (shape, equality) => do
      match shape with
      | .add a b =>
        let left ← scaled premises index fuel (term :: visited) a factor
        let right ← scaled premises index fuel (term :: visited) b factor
        checked (.equal (.mul equality (.constant factor)) (.distribute a b (.constant factor) left right))
      | .mul a b =>
        [(a, b, equality), (b, a, EqualityProof.trans equality
          (.mulComm (← index.reflexive a) (← index.reflexive b)))].findSome? fun (source, coefficient, reordered) => do
          let (.constant value, coefficientProof) ← Derive.normalizeClosed index 16 8 coefficient | none
          let evidence ← scaled premises index fuel (term :: visited) source (value * factor)
          let defined ← index.reflexive source
          let proof := EqualityProof.trans (.mul reordered (.constant factor))
            (.trans (.mul (.mul defined coefficientProof) (.constant factor))
              (.trans (.mulAssoc defined (.constant value) (.constant factor))
                (.mul defined (.constantMul value factor))))
          checked (.equal proof evidence)
      | _ => none).orElse fun _ => finite premises index target

/-- Exported counter certificates independently check the original unscaled source expression. -/
def candidate (premises : List Equation) (term : Term) : Option ByteBound.Evidence := do
  let index := Derive.searchIndex premises (Derive.defined premises)
  let evidence ← scaled premises index 16 [] term 1
  let defined ← index.reflexive term
  let certificate := ByteBound.Evidence.equal (.symm (.mulOne defined)) evidence
  guard (certificate.check premises == some term)
  pure certificate

end LeanVmSecurity.Recursion.Translation.Dsl.ByteBoundSynthesis
