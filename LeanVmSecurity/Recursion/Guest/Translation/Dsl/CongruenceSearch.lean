/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DerivationIndex
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots

/-! Finite untrusted congruence search shares actual operand aliases and emits independently checked equality proofs. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CongruenceSearch
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Congruence construction retains shared forest edges, original definedness and an ordered equality ledger. -/
abbrev Index := CongruenceIndex

/-- Collect only free lexical references while retaining every local shadowing scope. -/
def dependencies (proof : EqualityProof) (bound : List Nat) : StateM (Std.HashSet Nat) Unit := do
  match proof with
  | .reference key => if !bound.contains key then modify (·.insert key)
  | .share key first second =>
    dependencies first bound
    dependencies second (key :: bound)
  | .symm p | .square p | .powZero p | .powOne p | .left p | .right p
  | .addZero p | .zeroAdd p | .oneMul p | .mulOne p | .mulZero p | .zeroMul p | .addSelf p
  | .operand _ p | .loadFrame _ _ p | .loadScale _ _ p | .powEven p _ | .powOdd p _
  | .powAdd p _ _ | .powMul p _ _ | .pow p _ | .limb p _ | .roots p _ _ => dependencies p bound
  | .trans a b | .add a b | .addComm a b | .mul a b | .mulComm a b | .mulPow a b _
  | .load a _ b | .limbAdd a b _ =>
    dependencies a bound
    dependencies b bound
  | .addAssoc a b c | .addSwap a b c | .mulAssoc a b c | .mulSwap a b c =>
    dependencies a bound
    dependencies b bound
    dependencies c bound
  | .premise _ | .frameScale .. | .constant _ | .constantAdd .. | .constantMul ..
  | .frame _ | .constantPow .. | .constantRoots .. | .constantLimb .. => pure ()

/-- Close exactly the ledger dependencies of an exported derivation in their original checked order. -/
def close (index : Index) (proof : EqualityProof) : EqualityProof := Id.run do
  let mut required := ((dependencies proof []).run {}).2
  let mut result := proof
  for cursor in [:index.bindings.size] do
    if required.isEmpty then break
    let key := index.bindings.size - cursor
    if !required.contains key then continue
    required := required.erase key
    if let some binding := index.bindings[key - 1]? then
      required := ((dependencies binding []).run required).2
      result := .share key binding result
  return result

/-- Literals, frames and compositions of defined operands have checked reflexive evidence. -/
def reflexive (index : Index) (term : Term) : Option EqualityProof :=
  index.defined[term]?.orElse fun _ =>
  match term with
  | .constant value => some (.constant value)
  | .frame offset => some (.frame offset)
  | .add a b => return .add (← reflexive index a) (← reflexive index b)
  | .mul a b => if a == b then return .square (← reflexive index a)
    else return .mul (← reflexive index a) (← reflexive index b)
  | .pow a n => return .pow (← reflexive index a) n
  | .limb a i => return .limb (← reflexive index a) i
  | .roots a start count => return .roots (← reflexive index a) start count
  | term => index.defined[term]?

/-- A finite forest traversal retains the exact derivation from the original expression to its root. -/
def rootCore (index : Index) : Nat → Term → Option SearchEdge
  | 0, _ => none
  | fuel + 1, term => do
    if let some (parent, proof) := index.parents[term]? then
      let (target, rest) ← rootCore index fuel parent
      pure (target, .trans proof rest)
    else pure (term, ← reflexive index term)

/-- Exported representative paths close every shared forest equation at its exact lexical scope. -/
def root (index : Index) (fuel : Nat) (term : Term) : Option SearchEdge := do
  let result ← rootCore index fuel term
  pure (result.1, close index result.2)

/-- Pure literals and physical frame addresses precede scalar aliases and compound expressions. -/
def priority : Term → Nat
  | .constant _ => 0
  | .frame _ => 1
  | .local _ => 2
  | .load .. => 3
  | _ => 4

/-- Merge two derived classes while retaining a proof for every new forest edge and defined endpoint. -/
def merge (index : Index) (left right : Term) (proof : EqualityProof) : Index := Id.run do
  let definitions := if index.defined.contains left then index.defined else index.defined.insert left (.left proof)
  let definitions := if definitions.contains right then definitions else definitions.insert right (.right proof)
  let index := { index with defined := definitions }
  let some a := rootCore index (index.parents.size + 1) left | return index
  let some b := rootCore index (index.parents.size + 1) right | return index
  if a.1 == b.1 then return index
  let joined := EqualityProof.trans (.symm a.2) (.trans proof b.2)
  let reference := EqualityProof.reference (index.bindings.size + 1)
  let index := { index with bindings := index.bindings.push joined }
  if priority a.1 ≤ priority b.1 then
    return { index with parents := index.parents.insert b.1 (a.1, .symm reference) }
  return { index with parents := index.parents.insert a.1 (b.1, reference) }

/-- Fold literal arithmetic and exact frame scaling without expanding an already established scalar alias. -/
def arithmeticCore (term : Term) (proof : EqualityProof) : SearchEdge :=
  match term with
  | .mul (.frame offset) (.constant factor) =>
    if IsInK factor then (.frame (offset * factor.limb 0), .trans proof (.frameScale offset (factor.limb 0)))
    else (term, proof)
  | .add (.constant a) (.constant b) => (.constant (a + b), .trans proof (.constantAdd a b))
  | .mul (.constant a) (.constant b) => (.constant (a * b), .trans proof (.constantMul a b))
  | .pow (.constant a) n => (.constant (a ^ n), .trans proof (.constantPow a n))
  | .limb (.constant a) i => (.constant (ofK (a.limb i)), .trans proof (.constantLimb a i))
  | .pow a n =>
    if n = 0 then (.constant 1, .trans proof (.powZero (.operand 0 (.right proof))))
    else if n = 1 then (a, .trans proof (.powOne (.operand 0 (.right proof))))
    else (term, proof)
  | .mul (.mul a (.constant b)) (.constant c) =>
    let defined := EqualityProof.operand 0 (.operand 0 (.right proof))
    (.mul a (.constant (b * c)), .trans proof
      (.trans (.mulAssoc defined (.constant b) (.constant c)) (.mul defined (.constantMul b c))))
  | .add (.constant a) b =>
    if a = 0 then (b, .trans proof (.zeroAdd (.operand 1 (.right proof))))
    else (.add b (.constant a), .trans proof (.addComm (.constant a) (.operand 1 (.right proof))))
  | .mul (.constant a) b =>
    if a = 1 then (b, .trans proof (.oneMul (.operand 1 (.right proof))))
    else (.mul b (.constant a), .trans proof (.mulComm (.constant a) (.operand 1 (.right proof))))
  | .add a (.constant b) =>
    if b = 0 then (a, .trans proof (.addZero (.operand 0 (.right proof)))) else (term, proof)
  | .mul a (.constant b) =>
    if b = 1 then (a, .trans proof (.mulOne (.operand 0 (.right proof)))) else (term, proof)
  | _ => (term, proof)

/-- Each arithmetic rewrite checks its incoming derivation once before reusing its exact lexical endpoints. -/
def arithmetic (term : Term) (proof : EqualityProof) : SearchEdge :=
  let result := arithmeticCore term (.reference 0)
  (result.1, .share 0 proof result.2)

/-- Deterministic commutative ordering preserves both actual defined operands and the original endpoint proof. -/
def commuteCore (edge : SearchEdge) : SearchEdge :=
  let outOfOrder : Term → Term → Bool := fun a b =>
    match a, b with
    | .constant _, .constant _ => a.searchHash.toNat > b.searchHash.toNat
    | .constant _, _ => true
    | _, .constant _ => false
    | _, _ => a.searchHash.toNat > b.searchHash.toNat
  match edge.1 with
  | .add a b =>
    if outOfOrder a b then (.add b a, .trans edge.2 (.addComm (.operand 0 (.right edge.2)) (.operand 1 (.right edge.2))))
    else edge
  | .mul a b =>
    if outOfOrder a b then (.mul b a, .trans edge.2 (.mulComm (.operand 0 (.right edge.2)) (.operand 1 (.right edge.2))))
    else edge
  | _ => edge

/-- Commutative rewrites retain one checked binding for both original operand projections. -/
def commute (edge : SearchEdge) : SearchEdge :=
  let result := commuteCore (edge.1, .reference 0)
  (result.1, .share 0 edge.2 result.2)

/-- A canonical load retains the actual access while using the selected address equality in its active lexical scope. -/
def canonicalLoad (index : Index) (pointer : Term) (offset : K) (address : SearchEdge) : Option SearchEdge := do
  if let .frame origin := address.1 then
    let localTerm := Term.local (origin * offset)
    if let some defined := reflexive index localTerm then
      let access := EqualityProof.loadFrame origin offset defined
      let transport := EqualityProof.load (.symm address.2) offset (.left access)
      let target ← rootCore index (index.parents.size + 1) localTerm
      return (target.1, .trans (.symm transport) (.trans access target.2))
  let key := Term.load address.1 offset
  let accessed ← (reflexive index (.load pointer offset)).map (fun read => EqualityProof.load address.2 offset read) |>.orElse fun _ => do
    let actual ← reflexive index key
    pure (.symm (.load (.symm address.2) offset actual))
  let extended := if index.defined.contains key then index
    else { index with defined := index.defined.insert key (.right accessed) }
  let target ← rootCore extended (extended.parents.size + 1) key
  pure (target.1, .trans accessed target.2)

/-- Canonical operand results share exact syntax within one unchanged representative forest. -/
abbrev CanonicalCache := Std.HashMap Term (Option SearchEdge)

/-- Repeated subterms share their independently checkable derivation under the same forest and lexical ledger. -/
def canonicalCached (index : Index) (term : Term) : StateM CanonicalCache (Option SearchEdge) := do
  if let some result := (← get)[term]? then return result
  let result ← match term with
    | .add a b => do
      let some left ← canonicalCached index a | return none
      let some right ← canonicalCached index b | return none
      let result := commute (arithmetic (.add left.1 right.1) (.add left.2 right.2))
      let some target := rootCore index (index.parents.size + 1) result.1 | return none
      pure (some (target.1, .trans result.2 target.2))
    | .mul a b => do
      let some left ← canonicalCached index a | return none
      let some right ← if a == b then pure (some left) else canonicalCached index b | return none
      let operands := if a == b then EqualityProof.square left.2 else .mul left.2 right.2
      let result := commute (arithmetic (.mul left.1 right.1) operands)
      let some target := rootCore index (index.parents.size + 1) result.1 | return none
      pure (some (target.1, .trans result.2 target.2))
    | .pow a n => do
      let some base ← canonicalCached index a | return none
      let result := arithmetic (.pow base.1 n) (.pow base.2 n)
      let some target := rootCore index (index.parents.size + 1) result.1 | return none
      pure (some (target.1, .trans result.2 target.2))
    | .limb a i => do
      let some value ← canonicalCached index a | return none
      let result := arithmetic (.limb value.1 i) (.limb value.2 i)
      let some target := rootCore index (index.parents.size + 1) result.1 | return none
      pure (some (target.1, .trans result.2 target.2))
    | .load pointer offset => do
      let some address ← canonicalCached index pointer | return none
      let some result := canonicalLoad index pointer offset (address.1, .reference 0) | return none
      pure (some (result.1, .share 0 address.2 result.2))
    | term => pure (rootCore index (index.parents.size + 1) term)
  modify (·.insert term result)
  return result

/-- Canonicalization starts with an empty exact-term cache for the selected representative forest. -/
def canonicalCore (index : Index) (term : Term) : Option SearchEdge :=
  (canonicalCached index term).run' {}

/-- Canonical operand search exports only closed independently checkable equality derivations. -/
def canonical (index : Index) (term : Term) : Option SearchEdge := do
  let result ← canonicalCore index term
  pure (result.1, close index result.2)

/-- Revisit actual premise operands under the currently established finite representative forest. -/
def pass (premises : List Equation) (index : Index) : Index := Id.run do
  let mut current := index
  let mut cache : CanonicalCache := {}
  for eq in premises do
    if (FiniteRoots.decode eq.left).isSome then continue
    for term in [eq.left, eq.right] do
      let (result, nextCache) := (canonicalCached current term).run cache
      cache := nextCache
      let some (normal, proof) := result | continue
      let next := merge current term normal proof
      if next.parents.size != current.parents.size || next.defined.size != current.defined.size then
        cache := {}
      current := next
  return current

/-- Prefix extension retains checked forest edges and their lexical ledger while visiting every current premise. -/
def extend (previous : Index) (premises : List Equation)
    (defined : Std.HashMap Term EqualityProof) : Index := Id.run do
  let definitions := defined.fold (fun entries term proof =>
    if entries.contains term then entries else entries.insert term proof) previous.defined
  let mut index := { previous with defined := definitions }
  for (eq, i) in premises.zipIdx do
    if (FiniteRoots.decode eq.left).isSome then continue
    index := merge index eq.left eq.right (.premise i)
  for _ in List.range 4 do
    let next := pass premises index
    let stable := next.parents.size == index.parents.size && next.defined.size == index.defined.size
    index := next
    if stable then break
  return index

/-- A fixed finite closure budget constructs candidates and supplies no unchecked semantic premises. -/
def build (premises : List Equation) (defined : Std.HashMap Term EqualityProof) : Index :=
  extend ⟨{}, {}, #[]⟩ premises defined

/-- Congruent normal forms produce a complete original-endpoint derivation for the independent checker. -/
def equality (index : Index) (left right : Term) : Option EqualityProof := do
  let a ← canonicalCore index left
  let b ← canonicalCore index right
  guard (a.1 = b.1)
  pure (close index (.trans a.2 (.symm b.2)))

end LeanVmSecurity.Recursion.Translation.Dsl.CongruenceSearch
