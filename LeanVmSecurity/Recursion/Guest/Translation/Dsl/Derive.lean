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
  | .add a b => return .add (← reflexive known a) (← reflexive known b)
  | .mul a b => return .mul (← reflexive known a) (← reflexive known b)
  | .pow a n => return .pow (← reflexive known a) n
  | _ => (known.find? (fun p => decide (p.1 = term))).map Prod.snd

/-- Saved-parent reads use copied helper ABI values as their stable normal form. -/
def parentRead : Term → Bool
  | .load (.local offset) _ => offset == g
  | .load pointer _ => parentRead pointer
  | _ => false

/-- Rewriting follows only actual equalities and avoids terms already on the current derivation path. -/
def rewrite (premises : List Equation) (visited : List Term) (term : Term) : Option Normal :=
  (premises.zipIdx.findSome? fun (eq, index) =>
    if eq.left = term ∧ eq.right ≠ term ∧ !visited.contains eq.right then some (eq.right, .premise index)
    else if eq.right = term ∧ eq.left ≠ term ∧ !parentRead eq.left ∧ !visited.contains eq.left then some (eq.left, .symm (.premise index))
    else none)

/-- Normalize one arithmetic constructor using checked literal arithmetic and defined identity rules. -/
def arithmetic (term : Term) (proof : EqualityProof) : Normal :=
  match term with
  | .mul (.frame offset) (.constant factor) =>
    if IsInK factor then
      (.frame (offset * factor.limb 0), .trans proof (.frameScale offset (factor.limb 0)))
    else (term, proof)
  | .mul (.mul a (.constant b)) (.constant c) =>
    let defined := EqualityProof.operand 0 (.operand 0 (.right proof))
    let associate := EqualityProof.mulAssoc defined (.constant b) (.constant c)
    let combine := EqualityProof.mul defined (.constantMul b c)
    (.mul a (.constant (b * c)), .trans proof (.trans associate combine))
  | .mul (.mul a (.constant b)) c =>
    let defined := EqualityProof.right proof
    let swap := EqualityProof.mulSwap (.operand 0 (.operand 0 defined)) (.constant b) (.operand 1 defined)
    (.mul (.mul a c) (.constant b), .trans proof swap)
  | .mul a (.mul b c) =>
    let defined := EqualityProof.right proof
    let associate := EqualityProof.mulAssoc (.operand 0 defined)
      (.operand 0 (.operand 1 defined)) (.operand 1 (.operand 1 defined))
    (.mul (.mul a b) c, .trans proof (.symm associate))
  | .add (.constant a) (.constant b) => (.constant (a + b), .trans proof (.constantAdd a b))
  | .mul (.constant a) (.constant b) => (.constant (a * b), .trans proof (.constantMul a b))
  | .pow (.constant a) n => (.constant (a ^ n), .trans proof (.constantPow a n))
  | .add (.constant a) b =>
    if a = 0 then (b, .trans proof (.zeroAdd (.operand 1 (.right proof)))) else (term, proof)
  | .mul (.constant a) b =>
    if a = 1 then (b, .trans proof (.oneMul (.operand 1 (.right proof))))
    else (.mul b (.constant a), .trans proof (.mulComm (.constant a) (.operand 1 (.right proof))))
  | .add a (.constant b) =>
    if b = 0 then (a, .trans proof (.addZero (.operand 0 (.right proof)))) else (term, proof)
  | .mul a (.constant b) =>
    if b = 1 then (a, .trans proof (.mulOne (.operand 0 (.right proof)))) else (term, proof)
  | _ => (term, proof)

/-- Freeze every operand of the requested endpoint so shared compiler temporaries remain symbolic. -/
def subterms (term : Term) : List Term :=
  term :: match term with
    | .add a b | .mul a b => subterms a ++ subterms b
    | .pow a _ | .load a _ => subterms a
    | _ => []

/-- Bounded certificate search is untrusted; every resulting derivation is checked before use. -/
def normalize (premises : List Equation) (known : List Normal) (stops : List Term) : Nat → List Term → Term → Option Normal
  | 0, _, term => do pure (term, ← reflexive known term)
  | fuel + 1, visited, term => do
    if stops.contains term || visited.contains term then pure (term, ← reflexive known term)
    else
      let visited := term :: visited
      match term with
      | .constant _ | .frame _ => pure (term, ← reflexive known term)
      | .local offset =>
        if offset = 1 ∨ offset = g then pure (term, ← reflexive known term)
        else
          match rewrite premises visited term with
          | some edge =>
            match normalize premises known stops fuel visited edge.1 with
            | some next => pure (next.1, .trans edge.2 next.2)
            | none => pure (term, ← reflexive known term)
          | none => pure (term, ← reflexive known term)
      | .add a b =>
        let left ← normalize premises known stops fuel visited a
        let right ← normalize premises known stops fuel visited b
        pure (arithmetic (.add left.1 right.1) (.add left.2 right.2))
      | .mul a b =>
        let left ← normalize premises known stops fuel visited a
        let right ← normalize premises known stops fuel visited b
        pure (arithmetic (.mul left.1 right.1) (.mul left.2 right.2))
      | .pow a n =>
        let base ← normalize premises known stops fuel visited a
        let proof := EqualityProof.pow base.2 n
        match base.1 with
        | .constant _ => pure (arithmetic (.pow base.1 n) proof)
        | _ =>
          if n = 0 then pure (.constant 1, .trans proof (.powZero (.right base.2)))
          else if n = 1 then pure (base.1, .trans proof (.powOne (.right base.2)))
          else
            let half ← normalize premises known stops fuel visited (.pow base.1 (n / 2))
            let square := arithmetic (.mul half.1 half.1)
              (.trans (.powEven (.right base.2) (n / 2)) (.mul half.2 half.2))
            if n % 2 = 0 then pure (square.1, .trans proof square.2)
            else pure (arithmetic (.mul square.1 base.1)
              (.trans proof (.trans (.powOdd (.right base.2) (n / 2)) (.mul square.2 (.right base.2)))))
      | .load pointer offset =>
        match rewrite premises visited term with
        | some edge =>
          match normalize premises known stops fuel visited edge.1 with
          | some next => pure (next.1, .trans edge.2 next.2)
          | none => pure (term, ← reflexive known term)
        | none =>
          let address ← normalize premises known stops fuel visited pointer
          let rebased := Term.load address.1 offset
          if let .frame origin := address.1 then
            let localTerm := Term.local (origin * offset)
            let result ← normalize premises known stops fuel visited localTerm
            let access := EqualityProof.loadFrame origin offset (.left result.2)
            let transported := EqualityProof.load (.symm address.2) offset (.left access)
            pure (result.1, .trans (.symm transported) (.trans access result.2))
          else
            let accessedAlias := known.findSome? fun (candidate, accessed) => do
              let .load original actualOffset := candidate | none
              guard (actualOffset = offset)
              let normalized ← normalize premises known stops fuel visited original
              guard (normalized.1 = address.1)
              let transport := EqualityProof.load (.trans normalized.2 (.symm address.2)) offset accessed
              pure (candidate, EqualityProof.symm transport)
            if let some (candidate, transport) := accessedAlias then
              let next ← normalize premises known stops fuel visited candidate
              pure (next.1, .trans transport next.2)
            else if rebased = term then pure (term, ← reflexive known term)
            else
              let next ← normalize premises known stops fuel visited rebased
              let transport := EqualityProof.load (.symm address.2) offset (.left next.2)
              pure (next.1, .trans (.symm transport) next.2)

/-- Close normalized arithmetic under actual whole-expression equations with a finite visited-term budget. -/
def expand (premises : List Equation) (known : List Normal) (stops : List Term) :
    Nat → List Term → Term → Option Normal
  | 0, _, term => normalize premises known stops 8 [] term
  | fuel + 1, visited, term => do
    if stops.contains term || visited.contains term then return (term, ← reflexive known term)
    let nextVisited := term :: visited
    let normalized ← match term with
      | .add a b => do
        let left ← expand premises known stops fuel nextVisited a
        let right ← expand premises known stops fuel nextVisited b
        pure (arithmetic (.add left.1 right.1) (.add left.2 right.2))
      | .mul a b => do
        let left ← expand premises known stops fuel nextVisited a
        let right ← expand premises known stops fuel nextVisited b
        pure (arithmetic (.mul left.1 right.1) (.mul left.2 right.2))
      | _ => normalize premises known stops 8 visited term
    match rewrite premises nextVisited normalized.1 with
    | none => pure normalized
    | some edge =>
      let final ← expand premises known stops fuel (normalized.1 :: nextVisited) edge.1
      pure (final.1, .trans normalized.2 (.trans edge.2 final.2))

/-- Traverse actual equality edges breadth first, visiting each symbolic endpoint at most once. -/
def searchPath (premises : List Equation) (target : Term) :
    Nat → List Term → List Normal → Option EqualityProof
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, seen, (term, proof) :: queue =>
    if term = target then some proof
    else
      let next := premises.zipIdx.foldl (fun (state : List Term × List Normal) (eq, index) =>
        let edge := if eq.left = term then some (eq.right, EqualityProof.premise index)
          else if eq.right = term then some (eq.left, EqualityProof.symm (.premise index)) else none
        match edge with
        | none => state
        | some (other, equality) =>
          if state.1.contains other then state
          else (other :: state.1, (other, .trans proof equality) :: state.2)) (seen, [])
      searchPath premises target fuel next.1 (queue ++ next.2)

/-- Equation-path construction starts from a defined reflexive endpoint and has a finite linear node budget. -/
def path (premises : List Equation) (target : Term) (initial : Normal) : Option EqualityProof :=
  searchPath premises target (2 * premises.length + 2) [initial.1] [initial]

/-- Construct an equality certificate and reject it unless its checked endpoints are exact. -/
def equality (premises : List Equation) (left right : Term) : Option EqualityProof := do
  let direct := premises.zipIdx.findSome? fun (eq, index) =>
    if eq.left = left ∧ eq.right = right then some (.premise index)
    else if eq.left = right ∧ eq.right = left then some (.symm (.premise index)) else none
  if let some proof := direct then return proof
  let known := defined premises
  if left = right then
    if let some proof := reflexive known left then return proof
  if let some backward := normalize premises known (subterms left) 8 [] right then
    if let some finish := path premises left (backward.1, .right backward.2) then
      let proof := EqualityProof.symm (.trans backward.2 finish)
      if checkTermEq premises left right proof then return proof
  if let some forward := normalize premises known (subterms right) 8 [] left then
    if let some finish := path premises right (forward.1, .right forward.2) then
      let proof := EqualityProof.trans forward.2 finish
      if checkTermEq premises left right proof then return proof
  if let some forward := expand premises known (subterms right) 8 [] left then
    if let some backward := expand premises known (subterms left) 8 [] right then
      if let some finish := path premises backward.1 (forward.1, .right forward.2) then
        let proof := EqualityProof.trans forward.2 (.trans finish (.symm backward.2))
        if checkTermEq premises left right proof then return proof
  let fuel := premises.length + 1
  let a ← normalize premises known [] fuel [] left
  let b ← normalize premises known [] fuel [] right
  let joined ← path premises b.1 (a.1, .right a.2)
  let proof := EqualityProof.trans a.2 (.trans joined (.symm b.2))
  guard (checkTermEq premises left right proof)
  pure proof

/-- Every factor of an established nonzero product inherits a checked nonzero derivation. -/
def nonzeroFactors (term : Term) (proof : NonzeroProof) : List (Term × NonzeroProof) :=
  (term, proof) :: match term with
    | .mul a b => nonzeroFactors a (.left proof) ++ nonzeroFactors b (.right proof)
    | _ => []

/-- Find nonzero literals or factors of actual multiplication constraints with a nonzero literal result. -/
def nonzero (premises : List Equation) (term : Term) : Option NonzeroProof := do
  let known := defined premises
  if let some normalized := normalize premises known [] 8 [] term then
    if let .constant value := normalized.1 then
      if value ≠ 0 then return .equal normalized.2 (.constant value)
  premises.zipIdx.findSome? fun (eq, index) => Id.run do
    for (product, result, equality) in [(eq.left, eq.right, EqualityProof.premise index),
        (eq.right, eq.left, EqualityProof.symm (.premise index))] do
      let .mul _ _ := product | continue
      let some resultNormal := normalize premises known [] 8 [] result | continue
      let .constant value := resultNormal.1 | continue
      if value = 0 then continue
      let productProof := NonzeroProof.equal (.trans equality resultNormal.2) (.constant value)
      for (factor, proof) in nonzeroFactors product productProof do
        let some normalized := normalize premises known (subterms term) 8 [] factor | continue
        let some joined := path premises term (normalized.1, .right normalized.2) | continue
        let certificate := NonzeroProof.equal (.symm (.trans normalized.2 joined)) proof
        if certificate.check premises = some term then return some certificate
    return none

end LeanVmSecurity.Recursion.Translation.Dsl.Derive
