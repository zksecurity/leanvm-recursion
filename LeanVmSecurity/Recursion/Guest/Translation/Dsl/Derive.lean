/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

/-! Untrusted equality-certificate construction feeds the independently proved equality checker. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Derive
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A normal-form candidate carries a derivation from the original defined term. -/
abbrev Normal := Term × EqualityProof

/-- Enumerate defined operands of an actual established equality without inventing memory reads. -/
def operands (term : Term) (proof : EqualityProof) : List Normal :=
  (term, proof) :: match term with
  | .add a b | .mul a b => operands a (.operand 0 proof) ++ operands b (.operand 1 proof)
  | .pow a _ | .load a _ => operands a (.operand 0 proof)
  | _ => []

/-- Actual premises supply defined reflexive equalities for every operand they read. -/
def defined (premises : List Equation) : List Normal :=
  premises.zipIdx.flatMap fun (eq, index) =>
    operands eq.left (.left (.premise index)) ++ operands eq.right (.right (.premise index))

/-- Pure leaves and previously read operands have finite definedness evidence. -/
def reflexive (known : List Normal) (term : Term) : Option EqualityProof :=
  match term with
  | .constant x => some (.constant x)
  | .frame offset => some (.frame offset)
  | _ => (known.find? (fun p => decide (p.1 = term))).map Prod.snd

/-- Rewriting follows only actual equalities and avoids terms already on the current derivation path. -/
def rewrite (premises : List Equation) (visited : List Term) (term : Term) : Option Normal :=
  (premises.zipIdx.findSome? fun (eq, index) =>
    if eq.left = term ∧ eq.right ≠ term ∧ !visited.contains eq.right then some (eq.right, .premise index)
    else if eq.right = term ∧ eq.left ≠ term ∧ !visited.contains eq.left then some (eq.left, .symm (.premise index))
    else none)

/-- Normalize one arithmetic constructor using checked literal arithmetic and defined identity rules. -/
def arithmetic (term : Term) (proof : EqualityProof) : Normal :=
  match term with
  | .add (.constant a) (.constant b) => (.constant (a + b), .trans proof (.constantAdd a b))
  | .mul (.constant a) (.constant b) => (.constant (a * b), .trans proof (.constantMul a b))
  | .pow (.constant a) n => (.constant (a ^ n), .trans proof (.constantPow a n))
  | .add (.constant a) b =>
    if a = 0 then (b, .trans proof (.zeroAdd (.operand 1 (.right proof)))) else (term, proof)
  | .mul (.constant a) b =>
    if a = 1 then (b, .trans proof (.oneMul (.operand 1 (.right proof)))) else (term, proof)
  | .add a (.constant b) =>
    if b = 0 then (a, .trans proof (.addZero (.operand 0 (.right proof)))) else (term, proof)
  | .mul a (.constant b) =>
    if b = 1 then (a, .trans proof (.mulOne (.operand 0 (.right proof)))) else (term, proof)
  | _ => (term, proof)

/-- Bounded certificate search is untrusted; every resulting derivation is checked before use. -/
def normalize (premises : List Equation) (known : List Normal) : Nat → List Term → Term → Option Normal
  | 0, _, term => do pure (term, ← reflexive known term)
  | fuel + 1, visited, term => do
    if visited.contains term then pure (term, ← reflexive known term)
    else
      let visited := term :: visited
      match term with
      | .constant _ | .frame _ => pure (term, ← reflexive known term)
      | .add a b =>
        let left ← normalize premises known fuel visited a
        let right ← normalize premises known fuel visited b
        pure (arithmetic (.add left.1 right.1) (.add left.2 right.2))
      | .mul a b =>
        let left ← normalize premises known fuel visited a
        let right ← normalize premises known fuel visited b
        pure (arithmetic (.mul left.1 right.1) (.mul left.2 right.2))
      | .pow a n =>
        let base ← normalize premises known fuel visited a
        pure (arithmetic (.pow base.1 n) (.pow base.2 n))
      | _ =>
        match rewrite premises visited term with
        | some edge =>
          match normalize premises known fuel visited edge.1 with
          | some next => pure (next.1, .trans edge.2 next.2)
          | none => pure (term, ← reflexive known term)
        | none => pure (term, ← reflexive known term)

/-- Construct an equality certificate and reject it unless its checked endpoints are exact. -/
def equality (premises : List Equation) (left right : Term) : Option EqualityProof := do
  let direct := premises.zipIdx.findSome? fun (eq, index) =>
    if eq.left = left ∧ eq.right = right then some (.premise index)
    else if eq.left = right ∧ eq.right = left then some (.symm (.premise index)) else none
  if let some proof := direct then return proof
  let known := defined premises
  if left = right then
    if let some proof := reflexive known left then return proof
  let fuel := premises.length + 1
  let a ← normalize premises known fuel [] left
  let b ← normalize premises known fuel [] right
  guard (a.1 = b.1)
  let proof := EqualityProof.trans a.2 (.symm b.2)
  guard (checkTermEq premises left right proof)
  pure proof

end LeanVmSecurity.Recursion.Translation.Dsl.Derive
