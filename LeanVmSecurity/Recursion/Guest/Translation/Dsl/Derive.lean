/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DerivationIndex
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PowerSearch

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
  | .local offset => offset == g
  | .load pointer _ | .pow pointer _ => parentRead pointer
  | .mul left right | .add left right => parentRead left || parentRead right
  | _ => false

/-- Build deterministic premise and definedness buckets without treating lookup results as trusted facts. -/
def searchIndex (premises : List Equation) (known : List Normal) : DerivationIndex := Id.run do
  let mut index : DerivationIndex := ⟨{}, {}, [], {}⟩
  for (term, proof) in known do
    if !index.defined.contains term then
      index := { index with defined := index.defined.insert term proof }
      if let .load .. := term then index := { index with reads := index.reads ++ [(term, proof)] }
  for (eq, i) in premises.zipIdx do
    index := index.insert eq.left eq.right (.premise i)
    if !parentRead eq.left then index := index.insert eq.right eq.left (.symm (.premise i))
    let paths := index.paths.alter eq.left fun edges => some (edges.getD [] ++ [(eq.right, .premise i)])
    let paths := paths.alter eq.right fun edges => some (edges.getD [] ++ [(eq.left, .symm (.premise i))])
    index := { index with paths := paths }
  return index

/-- Retain a short original-read derivation whenever a normalized operand is independently defined. -/
def endpoint (index : DerivationIndex) (term : Term) (fallback : EqualityProof) : EqualityProof :=
  (index.reflexive term).getD fallback

/-- Normalize one arithmetic constructor using checked literal arithmetic and defined identity rules. -/
def arithmeticCore (index : DerivationIndex) (term : Term) (proof : EqualityProof) : Normal :=
  match term with
  | .mul (.frame offset) (.constant factor) =>
    if IsInK factor then
      (.frame (offset * factor.limb 0), .trans proof (.frameScale offset (factor.limb 0)))
    else (term, proof)
  | .mul (.mul a (.constant b)) (.constant c) =>
    let defined := endpoint index a (.operand 0 (.operand 0 (.right proof)))
    let associate := EqualityProof.mulAssoc defined (.constant b) (.constant c)
    let combine := EqualityProof.mul defined (.constantMul b c)
    (.mul a (.constant (b * c)), .trans proof (.trans associate combine))
  | .mul (.mul a (.constant b)) c =>
    let defined := endpoint index term (.right proof)
    let swap := EqualityProof.mulSwap (.operand 0 (.operand 0 defined)) (.constant b) (.operand 1 defined)
    (.mul (.mul a c) (.constant b), .trans proof swap)
  | .mul a (.mul b c) =>
    let defined := endpoint index term (.right proof)
    let associate := EqualityProof.mulAssoc (.operand 0 defined)
      (.operand 0 (.operand 1 defined)) (.operand 1 (.operand 1 defined))
    (.mul (.mul a b) c, .trans proof (.symm associate))
  | .add (.constant a) (.constant b) => (.constant (a + b), .trans proof (.constantAdd a b))
  | .mul (.constant a) (.constant b) => (.constant (a * b), .trans proof (.constantMul a b))
  | .pow (.constant a) n => (.constant (a ^ n), .trans proof (.constantPow a n))
  | .add (.constant a) b =>
    if a = 0 then (b, .trans proof (.zeroAdd (endpoint index b (.operand 1 (.right proof))))) else (term, proof)
  | .mul (.constant a) b =>
    if a = 1 then (b, .trans proof (.oneMul (endpoint index b (.operand 1 (.right proof)))))
    else (.mul b (.constant a), .trans proof (.mulComm (.constant a) (endpoint index b (.operand 1 (.right proof)))))
  | .add a (.constant b) =>
    if b = 0 then (a, .trans proof (.addZero (endpoint index a (.operand 0 (.right proof))))) else (term, proof)
  | .mul a (.constant b) =>
    if b = 1 then (a, .trans proof (.mulOne (endpoint index a (.operand 0 (.right proof))))) else (term, proof)
  | _ => (term, proof)

/-- Retain an actual instruction alias for normalized arithmetic while keeping literal and frame endpoints pure. -/
def arithmetic (index : DerivationIndex) (term : Term) (proof : EqualityProof) : Normal :=
  let result := arithmeticCore index term proof
  match result.1 with
  | .add .. | .mul .. | .pow .. => (PowerSearch.instructionAlias index result).getD result
  | _ => result

/-- Freeze every operand of the requested endpoint so shared compiler temporaries remain symbolic. -/
def subterms (term : Term) : List Term :=
  term :: match term with
    | .add a b | .mul a b => subterms a ++ subterms b
    | .pow a _ | .load a _ => subterms a
    | _ => []

/-- Bounded certificate search is untrusted; every resulting derivation is checked before use. -/
def normalizeIndexed (index : DerivationIndex) (stops : List Term) : Nat → List Term → Term → Option Normal
  | 0, _, term => do pure (term, ← index.reflexive term)
  | fuel + 1, visited, term => do
    if stops.contains term || visited.contains term then pure (term, ← index.reflexive term)
    else
      let visited := term :: visited
      match term with
      | .constant _ | .frame _ => pure (term, ← index.reflexive term)
      | .local offset =>
        if offset = 1 ∨ offset = g then pure (term, ← index.reflexive term)
        else
          match index.rewrite visited term with
          | some edge =>
            match normalizeIndexed index stops fuel visited edge.1 with
            | some next => pure (next.1, .trans edge.2 next.2)
            | none => pure (term, ← index.reflexive term)
          | none => pure (term, ← index.reflexive term)
      | .add a b =>
        let left ← normalizeIndexed index stops fuel visited a
        let right ← normalizeIndexed index stops fuel visited b
        pure (arithmetic index (.add left.1 right.1) (.add left.2 right.2))
      | .mul a b =>
        let left ← normalizeIndexed index stops fuel visited a
        let right ← normalizeIndexed index stops fuel visited b
        pure (arithmetic index (.mul left.1 right.1) (.mul left.2 right.2))
      | .pow a n =>
        let base ← normalizeIndexed index stops fuel visited a
        let proof := EqualityProof.pow base.2 n
        match base.1 with
        | .constant _ => pure (arithmetic index (.pow base.1 n) proof)
        | _ => do
          if let some reduced := PowerSearch.power index base.1 n then
            return (reduced.1, .trans proof reduced.2)
          if n = 0 then pure (.constant 1, .trans proof (.powZero (endpoint index base.1 (.right base.2))))
          else if n = 1 then pure (base.1, .trans proof (.powOne (endpoint index base.1 (.right base.2))))
          else
            let half ← normalizeIndexed index stops fuel visited (.pow base.1 (n / 2))
            let square := arithmetic index (.mul half.1 half.1)
              (.trans (.powEven (endpoint index base.1 (.right base.2)) (n / 2)) (.mul half.2 half.2))
            if n % 2 = 0 then pure (square.1, .trans proof square.2)
            else pure (arithmetic index (.mul square.1 base.1)
              (.trans proof (.trans (.powOdd (endpoint index base.1 (.right base.2)) (n / 2)) (.mul square.2 (endpoint index base.1 (.right base.2))))))
      | .load pointer offset =>
        match index.rewrite visited term with
        | some edge =>
          match normalizeIndexed index stops fuel visited edge.1 with
          | some next => pure (next.1, .trans edge.2 next.2)
          | none => pure (term, ← index.reflexive term)
        | none =>
          let address ← normalizeIndexed index stops fuel visited pointer
          let rebased := Term.load address.1 offset
          if let .frame origin := address.1 then
            let localTerm := Term.local (origin * offset)
            let result ← normalizeIndexed index stops fuel visited localTerm
            let access := EqualityProof.loadFrame origin offset (.left result.2)
            let transported := EqualityProof.load (.symm address.2) offset (.left access)
            pure (result.1, .trans (.symm transported) (.trans access result.2))
          else
            if rebased = term then
              if let some accessed := index.reflexive term then return (term, accessed)
            if rebased ≠ term then
              if let some accessed := index.reflexive rebased then
                let next ← normalizeIndexed index stops fuel visited rebased
                let transport := EqualityProof.load (.symm address.2) offset accessed
                return (next.1, .trans (.symm transport) next.2)
            let accessedAlias := index.reads.findSome? fun (candidate, accessed) => do
              let .load original actualOffset := candidate | none
              guard (actualOffset = offset)
              let normalized ← normalizeIndexed index stops fuel visited original
              guard (normalized.1 = address.1)
              let transport := EqualityProof.load (.trans normalized.2 (.symm address.2)) offset accessed
              pure (candidate, EqualityProof.symm transport)
            if let some (candidate, transport) := accessedAlias then
              let next ← normalizeIndexed index stops fuel visited candidate
              pure (next.1, .trans transport next.2)
            else if rebased = term then pure (term, ← index.reflexive term)
            else
              let next ← normalizeIndexed index stops fuel visited rebased
              let transport := EqualityProof.load (.symm address.2) offset (.left next.2)
              pure (next.1, .trans (.symm transport) next.2)

/-- Public normalization builds its finite search index once before descending through symbolic operands. -/
def normalize (premises : List Equation) (known : List Normal) (stops : List Term) :
    Nat → List Term → Term → Option Normal := normalizeIndexed (searchIndex premises known) stops

/-- Close normalized arithmetic under actual whole-expression equations with a finite visited-term budget. -/
def expandIndexed (index : DerivationIndex) (stops : List Term) :
    Nat → List Term → Term → Option Normal
  | 0, _, term => normalizeIndexed index stops 8 [] term
  | fuel + 1, visited, term => do
    if stops.contains term || visited.contains term then return (term, ← index.reflexive term)
    let nextVisited := term :: visited
    let normalized ← match term with
      | .add a b => do
        let left ← expandIndexed index stops fuel nextVisited a
        let right ← expandIndexed index stops fuel nextVisited b
        pure (arithmetic index (.add left.1 right.1) (.add left.2 right.2))
      | .mul a b => do
        let left ← expandIndexed index stops fuel nextVisited a
        let right ← expandIndexed index stops fuel nextVisited b
        pure (arithmetic index (.mul left.1 right.1) (.mul left.2 right.2))
      | _ => normalizeIndexed index stops 8 visited term
    match index.rewrite nextVisited normalized.1 with
    | none => pure normalized
    | some edge =>
      let final ← expandIndexed index stops fuel (normalized.1 :: nextVisited) edge.1
      pure (final.1, .trans normalized.2 (.trans edge.2 final.2))

/-- Whole-expression expansion shares one finite index across every recursive normalization search. -/
def expand (premises : List Equation) (known : List Normal) (stops : List Term) :
    Nat → List Term → Term → Option Normal := expandIndexed (searchIndex premises known) stops

/-- Traverse indexed actual equality edges breadth first without scanning unrelated instructions. -/
def searchPathIndexed (index : DerivationIndex) (target : Term) :
    Nat → List Term → List Normal → Option EqualityProof
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, seen, (term, proof) :: queue =>
    if term = target then some proof
    else
      let next := (index.paths.getD term []).foldl (fun (state : List Term × List Normal) (other, equality) =>
        if state.1.contains other then state
        else (other :: state.1, (other, .trans proof equality) :: state.2)) (seen, [])
      searchPathIndexed index target fuel next.1 (queue ++ next.2)

/-- Equation-path construction starts from a defined reflexive endpoint and has a finite linear node budget. -/
def pathIndexed (index : DerivationIndex) (budget : Nat) (target : Term) (initial : Normal) : Option EqualityProof :=
  searchPathIndexed index target (2 * budget + 2) [initial.1] [initial]

/-- Standalone equality-path queries construct the same ordered premise index used by normalization. -/
def path (premises : List Equation) (target : Term) (initial : Normal) : Option EqualityProof :=
  pathIndexed (searchIndex premises []) premises.length target initial

/-- Simplify pure arithmetic around defined symbolic operands without unfolding any instruction alias. -/
def simplify (index : DerivationIndex) : Term → Option Normal
  | .add a b => do
    let left ← simplify index a
    let right ← simplify index b
    pure (arithmetic index (.add left.1 right.1) (.add left.2 right.2))
  | .mul a b => do
    let left ← simplify index a
    let right ← simplify index b
    pure (arithmetic index (.mul left.1 right.1) (.mul left.2 right.2))
  | .pow a n => do
    let base ← simplify index a
    pure (arithmetic index (.pow base.1 n) (.pow base.2 n))
  | term => do pure (term, ← index.reflexive term)

/-- Compare actual equation endpoints structurally before expanding shared arithmetic instruction chains. -/
def align (index : DerivationIndex) (budget : Nat) : Nat → Term → Term → Option EqualityProof
  | 0, _, _ => none
  | fuel + 1, left, right => do
    if let some defined := index.reflexive left then
      if let some proof := pathIndexed index budget right (left, defined) then return proof
    let variants := fun term =>
      ((term, none) :: (index.paths.getD term []).map (fun (target, proof) => (target, some proof))).flatMap fun (target, edge) =>
        (target, edge) :: match simplify index target with
          | some (normal, proof) => if normal = target then [] else
              [(normal, some (match edge with | none => proof | some edge => .trans edge proof))]
          | none => []
    (variants left).findSome? fun (a, first) => (variants right).findSome? fun (b, last) => do
      let core ← match a, b with
        | .add a b, .add c d => do pure (.add (← align index budget fuel a c) (← align index budget fuel b d))
        | .mul a b, .mul c d =>
          (show Option EqualityProof from do pure (.mul (← align index budget fuel a c) (← align index budget fuel b d))).orElse fun _ => do
            let first ← align index budget fuel a d
            let second ← align index budget fuel b c
            pure (.trans (.mul first second) (.mulComm (.right first) (.right second)))
        | .pow a n, .pow b m => do
          guard (n = m)
          pure (.pow (← align index budget fuel a b) n)
        | .load a n, .load b m => do
          guard (n = m)
          let pointer ← (align index budget fuel a b).orElse fun _ => do
            let lhs ← normalizeIndexed index (subterms b) 8 [] a
            let rhs ← normalizeIndexed index (subterms a) 8 [] b
            let shared ← pathIndexed index budget rhs.1 (lhs.1, endpoint index lhs.1 (.right lhs.2))
            pure (.trans lhs.2 (.trans shared (.symm rhs.2)))
          if let some accessed := index.reflexive (.load a n) then pure (.load pointer n accessed)
          else pure (.symm (.load (.symm pointer) n (← index.reflexive (.load b n))))
        | .constant _, _ | _, .constant _ => do
          let lhs ← normalizeIndexed index (subterms b) 8 [] a
          let rhs ← normalizeIndexed index (subterms a) 8 [] b
          let joined ← pathIndexed index budget rhs.1 (lhs.1, endpoint index lhs.1 (.right lhs.2))
          pure (.trans lhs.2 (.trans joined (.symm rhs.2)))
        | _, _ => none
      let proof := match first with | none => core | some proof => .trans proof core
      pure (match last with | none => proof | some last => .trans proof (.symm last))

/-- Reuse one untrusted premise index while independently checking every derived equality and its exact endpoints. -/
def equalityIndexed (premises : List Equation) (index : DerivationIndex) (left right : Term) : Option EqualityProof := do
  let direct := premises.zipIdx.findSome? fun (eq, index) =>
    if eq.left = left ∧ eq.right = right then some (.premise index)
    else if eq.left = right ∧ eq.right = left then some (.symm (.premise index)) else none
  if let some proof := direct then return proof
  if left = right then
    if let some proof := index.reflexive left then return proof
  if let some proof := align index premises.length 8 left right then
    if checkTermEq premises left right proof then return proof
  if let some backward := normalizeIndexed index (subterms left) 8 [] right then
    if let some finish := pathIndexed index premises.length left (backward.1, endpoint index backward.1 (.right backward.2)) then
      let proof := EqualityProof.symm (.trans backward.2 finish)
      if checkTermEq premises left right proof then return proof
  if let some forward := normalizeIndexed index (subterms right) 8 [] left then
    if let some finish := pathIndexed index premises.length right (forward.1, endpoint index forward.1 (.right forward.2)) then
      let proof := EqualityProof.trans forward.2 finish
      if checkTermEq premises left right proof then return proof
  if let some forward := normalizeIndexed index (subterms right) 8 [] left then
    if let some backward := normalizeIndexed index (subterms left) 8 [] right then
      if let some joined := align index premises.length 8 forward.1 backward.1 then
        let proof := EqualityProof.trans forward.2 (.trans joined (.symm backward.2))
        if checkTermEq premises left right proof then return proof
  if let some forward := expandIndexed index (subterms right) 8 [] left then
    if let some backward := expandIndexed index (subterms left) 8 [] right then
      if let some finish := pathIndexed index premises.length backward.1 (forward.1, endpoint index forward.1 (.right forward.2)) then
        let proof := EqualityProof.trans forward.2 (.trans finish (.symm backward.2))
        if checkTermEq premises left right proof then return proof
  let a ← normalizeIndexed index [] 8 [] left
  let b ← normalizeIndexed index [] 8 [] right
  let joined ← pathIndexed index premises.length b.1 (a.1, endpoint index a.1 (.right a.2))
  let proof := EqualityProof.trans a.2 (.trans joined (.symm b.2))
  guard (checkTermEq premises left right proof)
  pure proof

/-- Build an untrusted premise index for one independently checked equality derivation. -/
def equality (premises : List Equation) (left right : Term) : Option EqualityProof :=
  equalityIndexed premises (searchIndex premises (defined premises)) left right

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
