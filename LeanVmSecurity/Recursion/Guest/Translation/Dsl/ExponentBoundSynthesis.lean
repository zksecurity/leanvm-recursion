/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentBound
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Untrusted finite exponent search follows actual scalar aliases and checked idempotent bit products. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ExponentBoundSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Actual original equality edges expose one finite layer of scalar definitions without inventing a premise. -/
def forms (index : DerivationIndex) (term : Term) : List Term :=
  (term :: (index.originalPaths.getD term []).map (·.1)).eraseDups

/-- Literal exponent lookup walks generator powers without attempting symbolic equality at each exponent. -/
def literalExponent (limit : Nat) (value : E) : Option Nat := Id.run do
  let mut power : K := 1
  for exponent in [:limit] do
    if value == ofK power then return some exponent
    power := g * power
  return none

/-- Candidate intermediate bounds retain the exact initialized generator literals in their original order. -/
def intermediateBounds (index : DerivationIndex) (limit : Nat) : List Nat := Id.run do
  let mut bounds := []
  let mut previous : K := 1
  for bound in [1:limit] do
    let power := g * previous
    if index.defined.contains (.constant (ofK power)) ||
        index.defined.contains (.constant (ofK previous)) then
      bounds := bound :: bounds
    previous := power
  return limit :: bounds.reverse

/-- A checked bit-select factor has either exponent zero or the exact selected power. -/
def choice (premises : List Equation) (index : DerivationIndex) (limit : Nat) (term : Term) :
    Option ExponentBound.Evidence := do
  let .add a b := term | none
  [(a, b), (b, a)].findSome? fun (one, product) => do
    let _ ← Derive.equalityIndexed premises index one (.constant 1)
    (forms index product).findSome? fun expression => do
      let .mul a b := expression | none
      [(a, b), (b, a)].findSome? fun (bit, coefficient) => do
        let (.constant literal, _) ← Derive.normalizeClosed index 32 8 coefficient | none
        let exponent ← literalExponent limit (1 + literal)
        let _ ← Derive.equalityIndexed premises index coefficient (.constant (1 + ofK (gpow exponent)))
        let idempotent ← Derive.equalityIndexed premises index (.mul bit bit) bit
        let certificate := ExponentBound.Evidence.choice bit exponent idempotent
        let (actual, _) ← certificate.check premises
        let proof ← Derive.equalityIndexed premises index term actual
        pure (.equal proof certificate)

/-- A demanded source value and its checked complement establish the original strict exponent bound. -/
def demanded (premises : List Equation) (index : DerivationIndex) (limits : List Nat) (term : Term) :
    Option ExponentBound.Evidence := do
  let accessed := Term.load term 1
  let leftRead ← Derive.equalityIndexed premises index accessed accessed
  let normalized ← Derive.normalizeIndexed index [] 16 [] term
  let aliases := forms index normalized.1 ++ forms index term
  let products := (premises.flatMap fun equation => [equation.left, equation.right]).flatMap fun expression =>
    expression :: match expression with
      | .mul a b => [a, b]
      | _ => []
  let complements := products.flatMap fun expression =>
    match expression with
    | .mul a b => (if aliases.contains a then [b] else []) ++ (if aliases.contains b then [a] else [])
    | _ => []
  complements.eraseDups.findSome? fun complement => do
    let candidate := Term.load complement 1
    let rightRead ← Derive.equalityIndexed premises index candidate candidate
    limits.findSome? fun limit => do
      let product ← Derive.equalityIndexed premises index
        (.mul (.mul term complement) (.constant (ofK g))) (.constant (ofK (gpow limit)))
      let evidence : ExponentBound.Evidence := .range term limit ⟨complement, leftRead, rightRead, product⟩
      guard (ExponentBound.check premises term limit evidence)
      pure evidence

/-- Shared normalized operands select an exact existing root equation before broader equality search. -/
def rooted (premises : List Equation) (index : DerivationIndex) (limit : Nat) (term : Term) :
    Option ExponentBound.Evidence := do
  let normals := (Derive.normalizeClosed { index with aliases := false } 32 4 term).toList ++
    (Derive.rootCanonical index term).toList
  normals.findSome? fun normal =>
    (index.rootValues.get.getD normal.1 []).findSome? fun edge => do
      guard (edge.bound ≤ limit)
      let certificate := ExponentBound.Evidence.equal (.trans normal.2 (.symm edge.normalization))
        (.roots edge.value edge.bound (.premise edge.premise))
      guard (ExponentBound.check premises term limit certificate)
      pure certificate

/-- Repeated finite-bound subproblems share advisory results for their exact depth and source operand. -/
abbrev SearchCache := Std.HashMap (Nat × Term) (Option ExponentBound.Evidence)

/-- Recursive candidate construction retains finite bounds through exact aliases, products and powers. -/
def constructCached (premises : List Equation) (index : DerivationIndex) (limit : Nat) :
    Nat → List Term → Term → StateM SearchCache (Option ExponentBound.Evidence)
  | 0, _, _ => pure none
  | fuel + 1, visited, term => do
    if visited.contains term then return none
    let key := (fuel + 1, term)
    if let some cached := (← get)[key]? then return cached
    if (← get).size ≥ 4096 then return none
    modify (·.insert key none)
    let result ← (do
      let liftOption := fun {α : Type} (value : Option α) =>
        (OptionT.mk (pure value) : OptionT (StateM SearchCache) α)
      let checked := fun (certificate : ExponentBound.Evidence) => liftOption do
        guard (ExponentBound.check premises term limit certificate)
        pure certificate
      let recur := fun value => OptionT.mk (constructCached premises index limit fuel (term :: visited) value)
      if let .constant value := term then
        return ← liftOption <| do
          let n ← literalExponent limit value
          guard (ExponentBound.check premises term limit (.constant n))
          pure (.constant n)
      if let some certificate := rooted premises index limit term then return certificate
      if let some rooted := premises.zipIdx.findSome? (fun (equation, i) => do
          guard (equation.right == .constant 0)
          let (value, bound) ← FiniteRoots.decode equation.left
          guard (bound ≤ limit)
          let equality ← Derive.equalityIndexed premises index term value
          let certificate := ExponentBound.Evidence.equal equality (.roots value bound (.premise i))
          guard (ExponentBound.check premises term limit certificate)
          pure certificate) then
        return rooted
      let bounds := intermediateBounds index limit
      if let some selected := choice premises index limit term then return ← checked selected
      if let some ranged := demanded premises index bounds term then return ← checked ranged
      match term with
      | .mul a b =>
        let certificate ← liftM <| (do
          let left ← recur a
          let right ← recur b
          checked (.multiply left right)).run
        if let some certificate := certificate then return certificate
      | .pow base exponent =>
        let certificate ← liftM <| (do
          let inner ← recur base
          checked (.power inner exponent)).run
        if let some certificate := certificate then return certificate
      | _ => pure ()
      if let some normalized := Derive.normalizeIndexed index [] 16 [] term then
        if normalized.1 != term then
          let certificate ← liftM <| (do
            let source ← recur normalized.1
            checked (.equal normalized.2 source)).run
          if let some certificate := certificate then return certificate
      let result ← liftM <| (index.originalPaths.getD term []).findSomeM? fun (alternative, proof) =>
        (do
          let source ← recur alternative
          checked (.equal proof source)).run
      liftOption result : OptionT (StateM SearchCache) ExponentBound.Evidence).run
    modify (·.insert key result)
    return result

/-- A standalone bounded search shares exact repeated subproblems while checking every resulting certificate. -/
def construct (premises : List Equation) (index : DerivationIndex) (limit fuel : Nat)
    (visited : List Term) (term : Term) : Option ExponentBound.Evidence :=
  ((constructCached premises index limit fuel visited term).run {}).1

/-- A proved counter interval selects exact indexed root equations without duplicating the complete source trace. -/
def finiteSelection (premises : List Equation) (index : DerivationIndex) (term : Term) (limit : Nat) :
    Option ExponentBound.Evidence := do
  let counter := Term.local (gpow 2)
  (premises.zipIdx).findSome? fun (equation, position) => do
    guard (equation.right == .constant 0)
    let (value, capacity) ← FiniteRoots.decode equation.left
    guard (value == counter)
    let branches ← (List.finRange capacity).mapM fun selected => do
      let refined := premises ++ [⟨counter, .constant (ofK (gpow selected.val))⟩]
      let literal := Term.constant (ofK (gpow selected.val))
      let selectedIndex := { index with
        premiseArray := index.premiseArray.push ⟨counter, literal⟩
        equations := index.equations.insert counter ((literal, .premise premises.length) :: index.equations.getD counter [])
        defined := index.defined.insert counter (.left (.premise premises.length)) }
      rooted refined selectedIndex limit term
    let evidence : ExponentBound.Evidence := .finiteCases counter capacity term limit
      (.roots counter capacity (.premise position))
      (fun selected => branches[selected.val]?.getD (.constant 0))
    guard (ExponentBound.check premises term limit evidence)
    pure evidence

/-- Every discovered finite exponent bound passes the independent checker at the exact original endpoint. -/
def candidateIndexed (premises : List Equation) (index : DerivationIndex) (term : Term) (limit : Nat) :
    Option ExponentBound.Evidence :=
  (rooted premises index limit term).orElse fun _ =>
    (finiteSelection premises index term limit).orElse fun _ => construct premises index limit 16 [] term

/-- Standalone finite-bound search constructs one index for its exact original premises. -/
def candidate (premises : List Equation) (term : Term) (limit : Nat) : Option ExponentBound.Evidence :=
  candidateIndexed premises (Derive.searchIndex premises (Derive.defined premises)) term limit

end LeanVmSecurity.Recursion.Translation.Dsl.ExponentBoundSynthesis
