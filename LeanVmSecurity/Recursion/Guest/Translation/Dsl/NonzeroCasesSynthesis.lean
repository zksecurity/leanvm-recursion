/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Finite nonzero search retains every original bounded selector and checks every refined lookup branch. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.NonzeroCasesSynthesis
open LeanVmSecurity.Field

/-- Nearby original instruction edges order the finite search without supplying a semantic premise. -/
def dependencies (index : DerivationIndex) : Nat → List Term → List Term → List Term
  | 0, seen, _ => seen
  | depth + 1, seen, frontier =>
    let fresh := frontier.filter fun term => !seen.contains term
    let next := fresh.flatMap fun term =>
      (Derive.subterms term).tail ++ ((index.originalPaths.getD term []).take 2).map (·.1)
    dependencies index depth (seen ++ fresh) next

/-- Literal table reads and exact product factors retain every original alias and complete address product. -/
def literalFactors (index : DerivationIndex) : Nat → List Term → Term → Option NonzeroProof
  | 0, _, _ => none
  | fuel + 1, visited, term => do
    guard (!visited.contains term)
    let visited := term :: visited
    if let .constant value := term then
      guard (value ≠ 0)
      return .constant value
    if let .mul left right := term then
      if let some first := literalFactors index fuel visited left then
        if let some second := literalFactors index fuel visited right then return .multiply first second
    if let .load pointer offset := term then
      if let some address := Derive.normalizeIndexed {index with aliases := false, reads := [], readAddresses := Thunk.mk fun _ => {}} [] 32 [] pointer then
        if let some accessed := index.reflexive term then
          if let some (.constant value, equality) := Derive.literalRead index pointer offset address accessed then
            if value ≠ 0 then return .equal equality (.constant value)
    let closure := index.congruence.get
    let canonical ← CongruenceSearch.canonical closure term
    let aliases := closure.parents.toList.filterMap fun (candidate, _) => do
      guard (!visited.contains candidate)
      match candidate with | .constant .. | .mul .. | .load .. => pure () | _ => none
      let root ← CongruenceSearch.root closure (closure.parents.size + 1) candidate
      guard (root.1 == canonical.1)
      pure (candidate, EqualityProof.trans canonical.2 (.symm root.2))
    let aliases := aliases.mergeSort fun a b =>
      (match a.1 with | .mul .. => 0 | _ => 1) ≤ (match b.1 with | .mul .. => 0 | _ => 1)
    let alternatives := (if canonical.1 == term then [] else [canonical]) ++ aliases
    alternatives.findSome? fun (candidate, equality) => do
      pure (.equal equality (← literalFactors index fuel visited candidate))

/-- Finite refinements supply only nonzero certificates independently checked at the identical original term. -/
def direct (premises : List Equation) (index : DerivationIndex) (term : Term) : Option NonzeroProof := do
  if let some (.constant value, equality) := Derive.normalizeClosed {index with aliases := false} 32 8 term then
    if value ≠ 0 then
      let proof := NonzeroProof.equal equality (.constant value)
      if proof.check premises == some term then return proof
  if let some proof := (Derive.nonzeroIndexed premises index term).orElse fun _ => literalFactors index 8 [] term then
    guard (proof.check premises == some term)
    return proof
  if let some proof := premises.zipIdx.findSome? (fun (fact, position) => do
      let .load pointer offset := fact.left | none
      let (.constant right, rightProof) ← Derive.normalizeClosed {index with aliases := false} 32 8 fact.right | none
      let address ← Derive.normalizeClosed {index with aliases := false} 32 8 pointer
      let (.constant left, leftProof) ← Derive.literalRead index pointer offset address (.left (.premise position)) | none
      guard (left ≠ right)
      let proof := NonzeroProof.absurd term left right (.trans (.symm leftProof) (.trans (.premise position) rightProof))
      guard (proof.check premises == some term)
      pure proof) then return proof
  premises.zipIdx.findSome? fun (fact, position) => do
    match fact.left with | .roots .. => none | _ => pure ()
    let (.constant left, leftProof) ← Derive.normalizeIndexed index [] 16 [] fact.left | none
    let (.constant right, rightProof) ← Derive.normalizeIndexed index [] 16 [] fact.right | none
    guard (left ≠ right)
    let proof := NonzeroProof.absurd term left right (.trans (.symm leftProof) (.trans (.premise position) rightProof))
    guard (proof.check premises == some term)
    pure proof

/-- Each finite selector refinement proves the identical requested term nonzero in every original root case. -/
def construct : Nat → List Term → List Equation → DerivationIndex → Term → Option NonzeroProof
  | 0, _, premises, index, term => direct premises index term
  | depth + 1, visited, premises, index, term => do
    if let some proof := direct premises index term then return proof
    let closure := index.congruence.get
    let representative := CongruenceSearch.canonical closure term
    let members := closure.parents.toList.filterMap fun (candidate, _) => do
      let root ← CongruenceSearch.root closure (closure.parents.size + 1) candidate
      guard (representative.any fun actual => actual.1 == root.1)
      pure candidate
    let anchors := representative.toList.map (·.1) ++ members ++ [term]
    let normalized := anchors.filterMap fun source =>
      (Derive.normalizeClosed {index with aliases := false} 32 8 source).map (·.1)
    let nearby := dependencies index 12 [] (normalized ++ anchors)
    let roots := (premises.zipIdx.filterMap fun (equation, position) => do
      guard (equation.right == .constant 0)
      let (selector, count) ← FiniteRoots.decode equation.left
      guard (0 < count ∧ count ≤ 64 ∧ !visited.contains selector ∧ nearby.contains selector)
      pure (selector, count, position)).mergeSort fun a b =>
        nearby.idxOf a.1 ≤ nearby.idxOf b.1
    roots.findSome? fun (selector, count, position) => do
      let branches ← (List.finRange count).mapM fun chosen => do
        let literal := Term.constant (ofK (gpow chosen.val))
        let refined := premises ++ [⟨selector, literal⟩]
        let fresh := Derive.refineLiteral index selector literal (.premise premises.length)
        construct depth (selector :: visited) refined fresh term
      let proof := NonzeroProof.cases selector count (.premise position) term
        (fun i => branches[i.val]?.getD (.constant 0))
      guard (proof.check premises == some term)
      pure proof

/-- Bounded lookup search supplies only independently accepted nonzero certificates. -/
def candidate (premises : List Equation) (term : Term) : Option NonzeroProof :=
  construct 2 [] premises (Derive.searchIndex premises (Derive.defined premises)) term

/-- A quotient denominator follows from its exact constrained product and an independently nonzero numerator. -/
def division (premises : List Equation) (index : DerivationIndex)
    (numerator denominator quotient : Term) : Option NonzeroProof := do
  if let some proof := Derive.divisionNonzero premises index numerator denominator quotient then return proof
  if let some nonzero := candidate premises numerator then
    if let some multiplication := Derive.equalityIndexed premises index (.mul quotient denominator) numerator then
      let proof := NonzeroProof.right (.equal multiplication nonzero)
      if proof.check premises == some denominator then return proof
  candidate premises denominator

end LeanVmSecurity.Recursion.Translation.Dsl.NonzeroCasesSynthesis
