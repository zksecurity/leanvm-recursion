/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DerivationIndex
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PowerSearch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CongruenceSearch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots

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
  | .pow a _ | .load a _ | .limb a _ | .roots a _ _ => operands a (.operand 0 proof)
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
  | .limb a i => return .limb (← reflexive known a) i
  | .roots a start count => return .roots (← reflexive known a) start count
  | _ => (known.find? (fun p => decide (p.1 = term))).map Prod.snd

/-- Saved-parent reads use copied helper ABI values as their stable normal form. -/
def parentRead : Term → Bool
  | .local offset => offset == g
  | .load pointer _ | .pow pointer _ => parentRead pointer
  | .mul left right | .add left right => parentRead left || parentRead right
  | _ => false

/-- A literal multiplication constraint supplies a checked quotient alias through its exact nonzero inverse. -/
def literalQuotient (left right : Term) (proof : EqualityProof) : Option (Term × Term × EqualityProof) := do
  let .mul value (.constant scale) := left | none
  guard (scale ≠ 0)
  let inverse := scale⁻¹
  guard (scale * inverse = 1)
  let defined := EqualityProof.operand 0 (.left proof)
  let cancel := EqualityProof.trans (.mulAssoc defined (.constant scale) (.constant inverse))
    (.trans (.mul defined (.constantMul scale inverse)) (.mulOne defined))
  pure (value, .mul right (.constant inverse), .trans (.symm cancel) (.mul proof (.constant inverse)))

/-- Finite undirected components are advisory reachability filters for exact equation-path search. -/
def pathComponents (paths : Std.HashMap Term (List SearchEdge)) : Std.HashMap Term Nat := Id.run do
  let mut graph : Std.HashMap Term (List Term) := {}
  for (source, edges) in paths.toList do
    for (target, _) in edges do
      graph := graph.alter source fun previous => some (target :: previous.getD [])
      graph := graph.alter target fun previous => some (source :: previous.getD [])
  let mut classes : Std.HashMap Term Nat := {}
  for (root, _) in graph.toList do
    if classes.contains root then continue
    let component := classes.size
    classes := classes.insert root component
    let mut queue := #[root]
    let mut cursor := 0
    for _ in [0:graph.size] do
      let some term := queue[cursor]? | break
      cursor := cursor + 1
      for other in graph.getD term [] do
        if !classes.contains other then
          classes := classes.insert other component
          queue := queue.push other
  return classes

/-- Append exact indexed premises without changing any earlier premise index or derivation endpoint. -/
def appendRawIndex (previous : DerivationIndex) (offset : Nat) (premises : List Equation) (known : List Normal) : DerivationIndex := Id.run do
  let mut index := {previous with reads := previous.reads.reverse}
  for (term, proof) in known do
    if !index.defined.contains term then
      index := { index with defined := index.defined.insert term proof }
      if let .load .. := term then index := { index with reads := (term, proof) :: index.reads }
  let mut leading : Std.HashMap Term (Array SearchEdge) := {}
  let mut trailing : Std.HashMap Term (Array SearchEdge) := {}
  let mut paths : Std.HashMap Term (Array SearchEdge) := {}
  let mut products : Std.HashMap Term (Array (Term × Term × EqualityProof)) := {}
  for (eq, localIndex) in premises.zipIdx do
    let i := offset + localIndex
    for (source, target, proof) in [(eq.left, eq.right, EqualityProof.premise i)] ++
        (if parentRead eq.left then [] else [(eq.right, eq.left, EqualityProof.symm (.premise i))]) do
      match target with
      | .constant _ => leading := leading.alter source fun edges => some ((edges.getD #[]).push (target, proof))
      | _ => trailing := trailing.alter source fun edges => some ((edges.getD #[]).push (target, proof))
    paths := paths.alter eq.left fun edges => some ((edges.getD #[]).push (eq.right, .premise i))
    paths := paths.alter eq.right fun edges => some ((edges.getD #[]).push (eq.left, .symm (.premise i)))
    for (left, right, proof) in [(eq.left, eq.right, EqualityProof.premise i),
        (eq.right, eq.left, EqualityProof.symm (.premise i))] do
      if let .mul a b := left then
        products := products.alter a fun entries => some ((entries.getD #[]).push (b, right, proof))
        let swapped := EqualityProof.trans
          (.mulComm (.operand 1 (.left proof)) (.operand 0 (.left proof))) proof
        products := products.alter b fun entries => some ((entries.getD #[]).push (a, right, swapped))
  let equations := leading.fold (fun equations source edges =>
    equations.alter source fun old => some (edges.toList.reverse ++ old.getD [])) index.equations
  let equations := trailing.fold (fun equations source edges =>
    equations.alter source fun old => some (old.getD [] ++ edges.toList)) equations
  let appendPaths := fun (old : Std.HashMap Term (List SearchEdge)) =>
    paths.fold (fun result source edges => result.alter source fun previous =>
      some (previous.getD [] ++ edges.toList)) old
  let multiplications := products.fold (fun result source edges => result.alter source fun previous =>
    some (previous.getD [] ++ edges.toList)) index.multiplications
  index := { index with
    premiseArray := index.premiseArray ++ premises.toArray
    equations := equations
    paths := appendPaths index.paths
    originalPaths := appendPaths index.originalPaths
    multiplications := multiplications }
  let components := Thunk.mk fun _ => pathComponents index.paths
  return { index with reads := index.reads.reverse, pathClasses := components, originalPathClasses := Thunk.mk fun _ => pathComponents index.originalPaths }

/-- Build deterministic premise and definedness buckets without treating lookup results as trusted facts. -/
def rawIndex (premises : List Equation) (known : List Normal) : DerivationIndex :=
  appendRawIndex ⟨#[], 0, false, true, {}, {}, Thunk.mk fun _ => {}, Thunk.mk fun _ => {}, {}, {}, [], {}, {},
    Thunk.mk fun _ => ⟨{}, {}, #[]⟩, Thunk.mk fun _ => {}, Thunk.mk fun _ => {}⟩ 0 premises known

/-- Retain a short original-read derivation whenever a normalized operand is independently defined. -/
def endpoint (index : DerivationIndex) (term : Term) (fallback : EqualityProof) : EqualityProof :=
  (index.reflexive term).getD fallback

/-- Adjacent powers retain their exact defined base and combine through a checked exponent identity. -/
def powerProduct (index : DerivationIndex) (a b : Term) (first second : EqualityProof) : Option Normal := do
  let (x, n, base, left) := match a with
    | .pow value exponent => (value, exponent, endpoint index value (.operand 0 first), first)
    | _ => (a, 1, first, EqualityProof.symm (.powOne first))
  let (y, m, right) := match b with
    | .pow value exponent => (value, exponent, second)
    | _ => (b, 1, EqualityProof.symm (.powOne second))
  guard (x == y)
  match x with
  | .constant _ => none
  | _ => pure (.pow x (n + m), .trans (.mul left right) (.powAdd base n m))

/-- Normalize one arithmetic constructor using checked literal arithmetic and defined identity rules. -/
def arithmeticCore (index : DerivationIndex) (term : Term) (proof : EqualityProof) : Normal := Id.run do
  if let .add a b := term then
    if a == b then return (.constant 0, .trans proof (.addSelf (endpoint index a (.operand 0 (.right proof)))))
  if !index.aliases then
    if let .mul a b := term then
      let first := endpoint index a (.operand 0 (.right proof))
      let second := endpoint index b (.operand 1 (.right proof))
      if let some result := powerProduct index a b first second then
        return (result.1, .trans proof result.2)
      if let .mul x y := a then
        let dx := endpoint index x (.operand 0 first)
        let dy := endpoint index y (.operand 1 first)
        if let some result := powerProduct index y b dy second then
          return (.mul x result.1, .trans proof (.trans (.mulAssoc dx dy second) (.mul dx result.2)))
  return match term with
  | .mul (.frame offset) (.constant factor) =>
    if IsInK factor then
      (.frame (offset * factor.limb 0), .trans proof (.frameScale offset (factor.limb 0)))
    else (term, proof)
  | .add (.add a (.constant b)) (.constant c) =>
    let defined := endpoint index a (.operand 0 (.operand 0 (.right proof)))
    let associate := EqualityProof.addAssoc defined (.constant b) (.constant c)
    let combine := EqualityProof.add defined (.constantAdd b c)
    (.add a (.constant (b + c)), .trans proof (.trans associate combine))
  | .add (.add a (.constant b)) c =>
    let defined := endpoint index term (.right proof)
    let swap := EqualityProof.addSwap (.operand 0 (.operand 0 defined)) (.constant b) (.operand 1 defined)
    (.add (.add a c) (.constant b), .trans proof swap)
  | .add a (.add b c) =>
    let defined := endpoint index term (.right proof)
    let associate := EqualityProof.addAssoc (.operand 0 defined)
      (.operand 0 (.operand 1 defined)) (.operand 1 (.operand 1 defined))
    (.add (.add a b) c, .trans proof (.symm associate))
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
  | .roots (.constant a) start count => (.constant (rootProduct a start count), .trans proof (.constantRoots a start count))
  | .limb (.constant a) i => (.constant (ofK (a.limb i)), .trans proof (.constantLimb a i))
  | .add (.constant a) b =>
    if a = 0 then (b, .trans proof (.zeroAdd (endpoint index b (.operand 1 (.right proof)))))
    else (.add b (.constant a), .trans proof (.addComm (.constant a) (endpoint index b (.operand 1 (.right proof)))))
  | .mul (.constant a) b =>
    if a = 0 then (.constant 0, .trans proof (.zeroMul (endpoint index b (.operand 1 (.right proof)))))
    else if a = 1 then (b, .trans proof (.oneMul (endpoint index b (.operand 1 (.right proof)))))
    else (.mul b (.constant a), .trans proof (.mulComm (.constant a) (endpoint index b (.operand 1 (.right proof)))))
  | .add a (.constant b) =>
    if b = 0 then (a, .trans proof (.addZero (endpoint index a (.operand 0 (.right proof))))) else (term, proof)
  | .mul a (.constant b) =>
    if b = 0 then (.constant 0, .trans proof (.mulZero (endpoint index a (.operand 0 (.right proof)))))
    else if b = 1 then (a, .trans proof (.mulOne (endpoint index a (.operand 0 (.right proof))))) else (term, proof)
  | _ => (term, proof)

/-- Retain each normalized operand's checked definedness for subsequent finite search passes. -/
def retainNormal (index : DerivationIndex) (normal : Normal) : DerivationIndex :=
  { index with scopedDefined := ((operands normal.1 (.right normal.2)).foldr
      (fun (term, proof) known => known.insert term proof) index.scopedDefined) }

/-- Finite product reassociation retains checked operands and moves literal scales to the final factor. -/
def productNormal (index : DerivationIndex) : Nat → Normal → Normal
  | 0, normal => normal
  | fuel + 1, normal =>
    match normal.1 with
    | .mul a b =>
      let key := index.nextReference
      let shared : Normal := (normal.1, .right (.reference key))
      let index := retainNormal { index with nextReference := key + 1 } shared
      let left := productNormal index fuel (a, endpoint index a (.operand 0 shared.2))
      let right := productNormal index fuel (b, endpoint index b (.operand 1 shared.2))
      let next := arithmeticCore index (.mul left.1 right.1) (.trans shared.2 (.mul left.2 right.2))
      let result := if next.1 == normal.1 then next else productNormal index fuel next
      (result.1, .share key normal.2 (.trans (.reference key) result.2))
    | _ => normal

/-- Retain an actual instruction alias for normalized arithmetic while keeping literal and frame endpoints pure. -/
def arithmetic (index : DerivationIndex) (term : Term) (proof : EqualityProof) : Normal :=
  let result := arithmeticCore index term proof
  if !index.aliases then productNormal index 32 result else
  match result.1 with
  | .add .. | .mul .. | .pow .. =>
    (PowerSearch.instructionAlias index (term, proof)).getD
      ((PowerSearch.instructionAlias index result).getD result)
  | _ => result

/-- Freeze every operand of the requested endpoint so shared compiler temporaries remain symbolic. -/
def subterms (term : Term) : List Term :=
  term :: match term with
    | .add a b | .mul a b => subterms a ++ subterms b
    | .pow a _ | .load a _ | .limb a _ | .roots a _ _ => subterms a
    | _ => []

/-- A literal-valued actual read transports through its independently normalized complete address product. -/
def literalRead (index : DerivationIndex) (pointer : Term) (offset : K) (address : Normal)
    (accessed : EqualityProof) : Option Normal := do
  guard (offset ≠ 0)
  let wanted := arithmetic { index with aliases := false } (.mul address.1 (.constant (ofK offset)))
    (.mul address.2 (.constant (ofK offset)))
  (index.readAddresses.get.getD wanted.1 []).findSome? fun (candidate, actual, normalized) => do
    let .load original actualOffset := candidate | none
    let (.constant value, equation) ← (index.originalPaths.getD candidate []).find?
      (fun (result, _) => match result with | .constant _ => true | _ => false) | none
    let first := EqualityProof.loadScale pointer offset accessed
    let middle := EqualityProof.load (.trans wanted.2 (.symm normalized)) 1 (.right first)
    let last := EqualityProof.loadScale original actualOffset actual
    pure (.constant value, .trans first (.trans middle (.trans (.symm last) equation)))

/-- A finite normalization closure preserves checked intermediate operands between each bounded pass. -/
def closeNormalization (step : DerivationIndex → Term → Option Normal) :
    Nat → DerivationIndex → Term → Option Normal
  | 0, index, term => do pure (term, ← index.reflexive term)
  | rounds + 1, index, term => do
    let first ← step index term
    if first.1 == term then return first
    let key := index.nextReference
    let shared := (first.1, EqualityProof.reference key)
    let retained := retainNormal { index with nextReference := key + 1 } shared
    match closeNormalization step rounds retained first.1 with
    | some next => pure (next.1, .share key first.2 (.trans (.reference key) next.2))
    | none => pure first

/-- A checked recursive normalization result is shared throughout its lexical continuation. -/
def shareNormal (index : DerivationIndex) (normal : Normal)
    (continuation : DerivationIndex → Normal → Option Normal) : Option Normal := do
  let key := index.nextReference
  let shared := (normal.1, EqualityProof.reference key)
  let derived := retainNormal { index with nextReference := key + 1 } shared
  let next ← continuation derived shared
  pure (next.1, .share key normal.2 next.2)

/-- Bounded certificate search is untrusted; every resulting derivation is checked before use. -/
def normalizeIndexed (index : DerivationIndex) (stops : List Term) : Nat → List Term → Term → Option Normal
  | 0, _, term => do pure (term, ← index.reflexive term)
  | fuel + 1, visited, term =>
    (show Option Normal from do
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
          shareNormal index left fun index left => do
            let right ← normalizeIndexed index stops fuel visited b
            shareNormal index right fun index right => do
              pure (arithmetic index (.add left.1 right.1) (.add left.2 right.2))
        | .mul a b =>
          let left ← normalizeIndexed index stops fuel visited a
          shareNormal index left fun index left => do
            if a == b then return arithmetic index (.mul left.1 left.1) (.square left.2)
            let right ← normalizeIndexed index stops fuel visited b
            shareNormal index right fun index right => do
              pure (arithmetic index (.mul left.1 right.1) (.mul left.2 right.2))
        | .roots value start count =>
          let normalized ← normalizeIndexed index stops fuel visited value
          shareNormal index normalized fun index normalized => do
            pure (arithmetic index (.roots normalized.1 start count) (.roots normalized.2 start count))
        | .limb value i => do
          if let some edge := index.rewrite visited term then
            let next ← normalizeIndexed index stops fuel visited edge.1
            return (next.1, .trans edge.2 next.2)
          let normalized ← normalizeIndexed index stops fuel visited value
          shareNormal index normalized fun index normalized => do
            let projected := (normalized :: (index.paths.getD normalized.1 []).map (fun (target, edge) =>
              (target, EqualityProof.trans normalized.2 edge))).findSome? fun (target, transport) => do
                let edge ← index.rewrite visited (.limb target i)
                let next ← normalizeIndexed index stops fuel visited edge.1
                pure (next.1, EqualityProof.trans (.limb transport i) (.trans edge.2 next.2))
            if let some result := projected then return result
            let normalized := ((index.paths.getD value []).find? fun (target, _) =>
              match target with | .add .. => true | _ => false).getD normalized
            let projection := EqualityProof.limb normalized.2 i
            if let .add a b := normalized.1 then
              let left ← normalizeIndexed index stops fuel visited (.limb a i)
              let right ← normalizeIndexed index stops fuel visited (.limb b i)
              let distribute := EqualityProof.limbAdd (.operand 0 (.right normalized.2)) (.operand 1 (.right normalized.2)) i
              return arithmetic index (.add left.1 right.1) (.trans projection (.trans distribute (.add left.2 right.2)))
            pure (arithmetic index (.limb normalized.1 i) projection)
        | .pow a n =>
          if index.aliases then
            if let some reduced := PowerSearch.power index a n then return reduced
          let base ← normalizeIndexed index stops fuel visited a
          shareNormal index base fun index base => do
            let proof := EqualityProof.pow base.2 n
            match base.1 with
            | .constant _ => pure (arithmetic index (.pow base.1 n) proof)
            | .mul a (.constant factor) => do
              let defined := endpoint index a (.operand 0 (.right base.2))
              let distributed := EqualityProof.mulPow defined (.constant factor) n
              let evaluated := EqualityProof.mul (.pow defined n) (.constantPow factor n)
              let next ← normalizeIndexed index stops fuel visited (.mul (.pow a n) (.constant (factor ^ n)))
              pure (next.1, .trans proof (.trans distributed (.trans evaluated next.2)))
            | .mul a b => do
              if !index.aliases then
                let da := endpoint index a (.operand 0 (.right base.2))
                let db := endpoint index b (.operand 1 (.right base.2))
                let left ← normalizeIndexed index stops fuel visited (.pow a n)
                let right ← normalizeIndexed index stops fuel visited (.pow b n)
                return arithmetic index (.mul left.1 right.1)
                  (.trans proof (.trans (.mulPow da db n) (.mul left.2 right.2)))
              return arithmetic index (.pow base.1 n) proof
            | .pow inner exponent => do
              if !index.aliases then
                let defined := endpoint index inner (.operand 0 (.right base.2))
                let next ← normalizeIndexed index stops fuel visited (.pow inner (exponent * n))
                return (next.1, .trans proof (.trans (.powMul defined exponent n) next.2))
              return arithmetic index (.pow base.1 n) proof
            | _ => do
              if !index.aliases then
                if n == 0 then return (.constant 1, .trans proof (.powZero (endpoint index base.1 (.right base.2))))
                if n == 1 then return (base.1, .trans proof (.powOne (endpoint index base.1 (.right base.2))))
                return arithmetic index (.pow base.1 n) proof
              if let some reduced := PowerSearch.power index base.1 n then
                return (reduced.1, .trans proof reduced.2)
              if 64 < n then return arithmetic index (.pow base.1 n) proof
              if n = 0 then pure (.constant 1, .trans proof (.powZero (endpoint index base.1 (.right base.2))))
              else if n = 1 then pure (base.1, .trans proof (.powOne (endpoint index base.1 (.right base.2))))
              else
                let half ← normalizeIndexed index stops fuel visited (.pow base.1 (n / 2))
                let square := arithmetic index (.mul half.1 half.1)
                  (.trans (.powEven (endpoint index base.1 (.right base.2)) (n / 2)) (.square half.2))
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
            if offset == 1 then
              if let .mul original (.constant scale) := pointer then
                if IsInK scale then
                  let unscaled := Term.load original (scale.limb 0)
                  if !visited.contains unscaled then
                    if let some accessed := index.reflexive unscaled then
                      if let some next := normalizeIndexed index stops fuel visited unscaled then
                        let transport := EqualityProof.loadScale original (scale.limb 0) accessed
                        return (next.1, .trans (.symm transport) next.2)
            let address ← normalizeIndexed { index with aliases := false } stops fuel visited pointer
            shareNormal index address fun index address => do
              let rebased := Term.load address.1 offset
              if let .frame origin := address.1 then
                let localTerm := Term.local (origin * offset)
                let result ← normalizeIndexed index stops fuel visited localTerm
                let access := EqualityProof.loadFrame origin offset (.left result.2)
                let transported := EqualityProof.load (.symm address.2) offset (.left access)
                pure (result.1, .trans (.symm transported) (.trans access result.2))
              else
                if let some accessed := index.reflexive term then
                  if index.refinedReads then
                    if let some literal := literalRead index pointer offset address accessed then return literal
                  let scaled := arithmetic index (.mul address.1 (.constant (ofK offset)))
                    (.mul address.2 (.constant (ofK offset)))
                  let original := EqualityProof.loadScale pointer offset accessed
                  if index.refinedReads then
                    if let some (candidate, known, normalized) := (index.readAddresses.get.getD scaled.1 []).find?
                        (fun (candidate, _, _) => candidate != term && !visited.contains candidate &&
                          (index.rewrite visited candidate).isSome) then
                      if let .load source actualOffset := candidate then
                        let first := EqualityProof.trans original (.load scaled.2 1 (.right original))
                        let other := EqualityProof.loadScale source actualOffset known
                        let last := EqualityProof.trans other (.load normalized 1 (.right other))
                        let next ← normalizeIndexed index stops fuel visited candidate
                        return (next.1, .trans first (.trans (.symm last) next.2))
                  return (.load scaled.1 1, .trans original (.load scaled.2 1 (.right original)))
                if rebased = term then
                  if let some accessed := index.reflexive term then return (term, accessed)
                if rebased ≠ term then
                  if let some accessed := index.reflexive rebased then
                    let next ← normalizeIndexed index stops fuel visited rebased
                    let transport := EqualityProof.load (.symm address.2) offset accessed
                    return (next.1, .trans (.symm transport) next.2)
                let aliasIndex := { index with aliases := false, reads := [], readAddresses := Thunk.mk fun _ => {} }
                let desired := Thunk.mk fun _ => do
                  let scaled := arithmetic aliasIndex (.mul address.1 (.constant (ofK offset)))
                    (.mul address.2 (.constant (ofK offset)))
                  let next ← closeNormalization (fun derived target =>
                    normalizeIndexed derived stops fuel visited target) 4 (retainNormal aliasIndex scaled) scaled.1
                  pure (next.1, .trans scaled.2 next.2)
                if offset ≠ 0 then
                  if let some wanted := desired.get then
                    if let some (candidate, accessed, normalized) := (index.readAddresses.get.getD wanted.1 []).find?
                        (fun (candidate, _, _) => !visited.contains candidate) then
                      if let .load original actualOffset := candidate then
                        let first := EqualityProof.loadScale original actualOffset accessed
                        let middle := EqualityProof.load (.trans normalized (.symm wanted.2)) 1 (.right first)
                        let last := EqualityProof.loadScale pointer offset (.right middle)
                        let transport := EqualityProof.symm (.trans first (.trans middle (.symm last)))
                        let next ← normalizeIndexed index stops fuel visited candidate
                        return (next.1, .trans transport next.2)
                let accessedAlias := index.reads.findSome? fun (candidate, accessed) => do
                  guard (!visited.contains candidate)
                  let .load original actualOffset := candidate | none
                  if actualOffset = offset then
                    if let some normalized := normalizeIndexed aliasIndex stops fuel visited original then
                      if normalized.1 = address.1 then
                        let transport := EqualityProof.load (.trans normalized.2 (.symm address.2)) offset accessed
                        return (candidate, EqualityProof.symm transport)
                  guard (actualOffset ≠ 0 ∧ offset ≠ 0)
                  let actual ← normalizeIndexed aliasIndex stops fuel visited (.mul original (.constant (ofK actualOffset)))
                  let desired ← desired.get
                  guard (actual.1 = desired.1)
                  let first := EqualityProof.loadScale original actualOffset accessed
                  let middle := EqualityProof.load (.trans actual.2 (.symm desired.2)) 1 (.right first)
                  let last := EqualityProof.loadScale pointer offset (.right middle)
                  pure (candidate, EqualityProof.symm (.trans first (.trans middle (.symm last))))
                if let some (candidate, transport) := accessedAlias then
                  let next ← normalizeIndexed index stops fuel visited candidate
                  pure (next.1, .trans transport next.2)
                else if rebased = term then pure (term, ← index.reflexive term)
                else
                  let next ← normalizeIndexed index stops fuel visited rebased
                  let transport := EqualityProof.load (.symm address.2) offset (.left next.2)
                  pure (next.1, .trans (.symm transport) next.2)).orElse fun _ => do pure (term, ← index.reflexive term)

/-- Public normalization builds its finite search index once before descending through symbolic operands. -/
def normalize (premises : List Equation) (known : List Normal) (stops : List Term) :
    Nat → List Term → Term → Option Normal := normalizeIndexed (rawIndex premises known) stops

/-- Revisit residual arithmetic after a finite alias path has stopped at an already visited subterm. -/
def normalizeClosed (index : DerivationIndex) (depth : Nat) (rounds : Nat) (term : Term) : Option Normal :=
  closeNormalization (fun derived target => normalizeIndexed { derived with aliases := false } [] depth [] target)
    rounds index term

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
    Nat → List Term → Term → Option Normal := expandIndexed (rawIndex premises known) stops

/-- Traverse indexed actual equality edges breadth first without scanning unrelated instructions. -/
def searchPathIndexed (index : DerivationIndex) (target : Term) (fuel : Nat)
    (seen : Std.HashSet Term) (queue : List Normal) : Option EqualityProof :=
  let rec visit : Nat → Std.HashSet Term → List Normal → List Normal → Option EqualityProof
    | 0, _, _, _ => none
    | _, _, [], [] => none
    | fuel + 1, seen, [], back => visit fuel seen back.reverse []
    | fuel + 1, seen, (term, proof) :: queue, back =>
      if term = target then some proof
      else
        let next := (index.paths.getD term []).foldl (fun (state : Std.HashSet Term × List Normal) (other, equality) =>
          if state.1.contains other then state
          else (state.1.insert other, (other, .trans proof equality) :: state.2)) (seen, [])
        visit fuel next.1 queue (next.2.reverse ++ back)
  visit (2 * fuel) seen queue []

/-- Equation-path construction starts from a defined reflexive endpoint and has a finite linear node budget. -/
def pathIndexed (index : DerivationIndex) (budget : Nat) (target : Term) (initial : Normal) : Option EqualityProof :=
  if initial.1 != target && !index.paths.contains target then none else
    let classes := index.pathClasses.get
    if (classes[initial.1]?).isSome && (classes[target]?).isSome && classes[initial.1]? != classes[target]? then none else
    searchPathIndexed index target (2 * budget + 2) ({ initial.1 } : Std.HashSet Term) [initial]

/-- Standalone equality-path queries construct the same ordered premise index used by normalization. -/
def path (premises : List Equation) (target : Term) (initial : Normal) : Option EqualityProof :=
  pathIndexed (rawIndex premises []) premises.length target initial

/-- Simplify pure arithmetic around defined symbolic operands without unfolding any instruction alias. -/
def simplify (index : DerivationIndex) : Term → Option Normal
  | .constant value => some (.constant value, .constant value)
  | .frame offset => some (.frame offset, .frame offset)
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
  | term =>
    match (index.paths.getD term []).find? (fun (target, _) => match target with
      | .constant _ | .frame _ => true | _ => false) with
    | some equivalent => some equivalent
    | none => do pure (term, ← index.reflexive term)

/-- Normalize every actual indirect-read address under one exact finite search environment. -/
def readAddressIndex (index : DerivationIndex) : Std.HashMap Term (List (Term × EqualityProof × EqualityProof)) := Id.run do
  let mut addresses := {}
  let addressIndex := { index with aliases := false, reads := [], readAddresses := Thunk.mk fun _ => {} }
  for (term, accessed) in index.reads do
    let .load pointer offset := term | continue
    if offset == 0 then continue
    let some normal := normalizeClosed addressIndex 24 4 (.mul pointer (.constant (ofK offset))) | continue
    addresses := addresses.alter normal.1 fun entries => some (entries.getD [] ++ [(term, accessed, normal.2)])
  return addresses


/-- Congruence representatives retain exact defined operand proofs for indexed finite-root lookup. -/
def rootCanonical (index : DerivationIndex) (value : Term) : Option Normal :=
  let closure := index.congruence.get
  CongruenceSearch.canonical closure value

/-- Refresh deferred congruence and read lookup after adding exact checked premise edges. -/
def extendSearchIndex (previous : DerivationIndex) (offset : Nat) (fresh premises : List Equation)
    (known : List Normal) : DerivationIndex := Id.run do
  let initial := appendRawIndex previous offset fresh known
  let mut index := initial
  for (eq, localIndex) in fresh.zipIdx do
    let i := offset + localIndex
    if (FiniteRoots.decode eq.left).isSome then continue
    let some left := simplify initial eq.left | continue
    let some right := simplify initial eq.right | continue
    if left.1 = right.1 || (left.1 = eq.left && right.1 = eq.right) then continue
    let proof := EqualityProof.trans (.symm left.2) (.trans (.premise i) right.2)
    let paths := index.paths.alter left.1 fun edges => some (edges.getD [] ++ [(right.1, proof)])
    let paths := paths.alter right.1 fun edges => some (edges.getD [] ++ [(left.1, .symm proof)])
    index := { index with paths := paths }
  let preceding := previous.congruence
  let congruence := Thunk.mk fun _ =>
    let closure := CongruenceSearch.extend preceding.get premises index.defined
    closure
  index := { index with congruence := congruence, pathClasses := Thunk.mk fun _ => pathComponents index.paths }
  let rootValues := Thunk.mk fun _ => Id.run do
    let mut roots : Std.HashMap Term (List RootEdge) := {}
    for (equation, i) in premises.zipIdx do
      if equation.right != .constant 0 then continue
      let some (value, bound) := FiniteRoots.decode equation.left | continue
      if let some normal := normalizeClosed { index with aliases := false } 32 4 value then
        let edge : RootEdge := ⟨i, bound, value, normal.2⟩
        roots := roots.alter normal.1 fun entries => some (entries.getD [] ++ [edge])
      if let some normal := rootCanonical index value then
        let edge : RootEdge := ⟨i, bound, value, normal.2⟩
        roots := roots.alter normal.1 fun entries => some (entries.getD [] ++ [edge])
    return roots
  let readAddresses := Thunk.mk fun _ => readAddressIndex index
  return { index with congruence := congruence, rootValues := rootValues, readAddresses := readAddresses }

/-- Index checked literal and identity consequences while retaining every original instruction premise. -/
def searchIndex (premises : List Equation) (known : List Normal) : DerivationIndex :=
  extendSearchIndex (rawIndex [] []) 0 premises premises known

/-- A checked premise-prefix extension reuses exact earlier edges and derives only new indexed operands. -/
def extendPremises (previous : DerivationIndex) (offset : Nat) (fresh premises : List Equation) : DerivationIndex :=
  let known := fresh.zipIdx.flatMap fun (equation, i) =>
    operands equation.left (.left (.premise (offset + i))) ++ operands equation.right (.right (.premise (offset + i)))
  extendSearchIndex previous offset fresh premises known

/-- Finite refinement transports its actual selector equality to the normalized operand and refreshes address lookup. -/
def refineLiteral (index : DerivationIndex) (selector literal : Term) (proof : EqualityProof) : DerivationIndex := Id.run do
  let mut refined := { index with
    premiseArray := index.premiseArray.push ⟨selector, literal⟩
    refinedReads := true
    equations := index.equations.insert selector ((literal, proof) :: index.equations.getD selector [])
    defined := index.defined.insert selector (.left proof) }
  if let some normal := normalizeClosed index 32 8 selector then
    refined := retainNormal refined normal
    let equality := EqualityProof.trans (.symm normal.2) proof
    refined := { refined with
      equations := refined.equations.insert normal.1 ((literal, equality) :: refined.equations.getD normal.1 [])
      defined := refined.defined.insert normal.1 (.left equality)
      originalPaths := refined.originalPaths.insert normal.1 ((literal, equality) :: refined.originalPaths.getD normal.1 [])
      reads := if let .load .. := normal.1 then (normal.1, .left equality) :: refined.reads else refined.reads }
  return { refined with
    readAddresses := Thunk.mk fun _ => readAddressIndex refined
    originalPathClasses := Thunk.mk fun _ => pathComponents refined.originalPaths }

/-- Advisory equality checks share one premise array; exported certificates retain independent endpoint checking. -/
def checkIndexed (index : DerivationIndex) (left right : Term) (proof : EqualityProof) : Bool :=
  match proof.checkArray index.premiseArray with
  | some equation => decide (equation.left = left ∧ equation.right = right)
  | none => false

/-- The cached-array equality check agrees with the independent checker at identical ordered premises. -/
theorem checkIndexed_eq (premises : List Equation) (index : DerivationIndex)
    (same : index.premiseArray = premises.toArray) (left right : Term) (proof : EqualityProof) :
    checkIndexed index left right proof = checkTermEq premises left right proof := by
  simp only [checkIndexed, same, checkTermEq, ValueTerm.checkEq, EqualityProof.check]
  cases proof.checkArray premises.toArray <;> rfl

/-- Repeated structural subproblems share successful and failed finite search results. -/
abbrev AlignmentCache := Std.HashMap (Nat × Term × Term) (Option EqualityProof)

/-- Reassociate a compound operand through actual instruction aliases while retaining a checked original-endpoint derivation. -/
def associationVariants (index : DerivationIndex) (term : Term) : List Normal := Id.run do
  let selected := match term with
    | .mul a b => some (a, b, true)
    | .add a b => some (a, b, false)
    | _ => none
  let some (a, b, product) := selected | return []
  let expanded := fun operand =>
    let direct := (index.reflexive operand).toList.map (operand, ·)
    direct ++ (index.paths.getD operand []).filter (fun (target, _) =>
      match target with | .mul .. => product | .add .. => !product | _ => false)
  let mut results := []
  for (left, leftProof) in expanded a do
    for (right, rightProof) in expanded b do
      let proof := if product then EqualityProof.mul leftProof rightProof else .add leftProof rightProof
      match product, left, right with
      | true, .mul x y, z =>
        let step := EqualityProof.mulAssoc (.operand 0 (.right leftProof)) (.operand 1 (.right leftProof)) (.right rightProof)
        results := results ++ [(.mul x (.mul y z), .trans proof step)]
      | false, .add x y, z =>
        let step := EqualityProof.addAssoc (.operand 0 (.right leftProof)) (.operand 1 (.right leftProof)) (.right rightProof)
        results := results ++ [(.add x (.add y z), .trans proof step)]
      | _, _, _ => pure ()
      match product, left, right with
      | true, x, .mul y z =>
        let step := EqualityProof.mulAssoc (.right leftProof) (.operand 0 (.right rightProof)) (.operand 1 (.right rightProof))
        results := results ++ [(.mul (.mul x y) z, .trans proof (.symm step))]
      | false, x, .add y z =>
        let step := EqualityProof.addAssoc (.right leftProof) (.operand 0 (.right rightProof)) (.operand 1 (.right rightProof))
        results := results ++ [(.add (.add x y) z, .trans proof (.symm step))]
      | _, _, _ => pure ()
  return results

/-- Compare actual equation endpoints with memoized structural search before expanding arithmetic chains. -/
def alignCached (index : DerivationIndex) (budget : Nat) :
    Nat → Term → Term → StateM AlignmentCache (Option EqualityProof)
  | 0, _, _ => pure none
  | fuel + 1, left, right => do
    let key := (fuel + 1, left, right)
    if let some cached := (← get)[key]? then return cached
    if (← get).size ≥ 4096 then return none
    let result ← (do
      let closure := index.congruence.get
      if let some proof := CongruenceSearch.equality closure left right then return proof
      if (FiniteRoots.decode left).isSome || (FiniteRoots.decode right).isSome then
        if let some defined := index.reflexive left then
          if let some proof := pathIndexed index budget right (left, defined) then return proof
      let variants : Term → List (Term × Option EqualityProof) := fun term =>
        let original := (term, none) :: (index.paths.getD term []).map (fun (target, proof) => (target, some proof))
        let canonical := match CongruenceSearch.canonical closure term with
          | some (normal, proof) => if normal == term then [] else
              (normal, some proof) :: (index.paths.getD normal []).map (fun (target, edge) =>
                (target, some (EqualityProof.trans proof edge)))
          | none => []
        (original ++ canonical).flatMap fun (target, edge) =>
          (target, edge) :: match simplify index target with
            | some (normal, proof) => if normal = target then [] else
                let completed := match edge with | none => proof | some edge => .trans edge proof
                let aliases := match normal with
                  | .local _ | Term.load .. => (index.paths.getD normal []).map fun (next, step) =>
                      (next, some (EqualityProof.trans completed step))
                  | _ => []
                (normal, some completed) :: aliases
            | none => []
      let associated := fun term => Id.run do
        let choices := variants term ++ (associationVariants index term).map (fun (target, proof) => (target, some proof))
        let mut seen : Std.HashSet Term := {}
        let mut result := []
        for choice in choices do
          if !seen.contains choice.1 then
            seen := seen.insert choice.1
            result := choice :: result
        return result.reverse
      let candidates ← liftM <| (associated left).findSomeM? fun ((a, first) : Term × Option EqualityProof) =>
        (associated right).findSomeM? fun ((b, last) : Term × Option EqualityProof) => (do
          let recur := fun x y => OptionT.mk (alignCached index budget fuel x y)
          let core : EqualityProof ← match a, b with
            | Term.add a b, Term.add c d =>
              (show OptionT (StateM AlignmentCache) EqualityProof from do
                pure (.add (← recur a c) (← recur b d))).orElse fun _ => do
                  let first ← recur a d
                  let second ← recur b c
                  pure (.trans (.add first second) (.addComm (.right first) (.right second)))
            | Term.mul a b, Term.mul c d =>
              (show OptionT (StateM AlignmentCache) EqualityProof from do
                pure (.mul (← recur a c) (← recur b d))).orElse fun _ => do
                  let first ← recur a d
                  let second ← recur b c
                  pure (.trans (.mul first second) (.mulComm (.right first) (.right second)))
            | Term.limb a n, Term.limb b m => do
              guard (n = m)
              pure (.limb (← recur a b) n)
            | Term.pow a n, Term.pow b m => do
              guard (n = m)
              pure (.pow (← recur a b) n)
            | Term.load a n, Term.load b m => do
              let pointers := fun x y => (recur x y).orElse fun _ => do
                let lhs ← OptionT.mk (pure (normalizeIndexed index (subterms y) 8 [] x))
                let rhs ← OptionT.mk (pure (normalizeIndexed index (subterms x) 8 [] y))
                let shared ← (OptionT.mk (pure (pathIndexed index budget rhs.1 (lhs.1, endpoint index lhs.1 (.right lhs.2))))).orElse
                  fun _ => recur lhs.1 rhs.1
                pure (EqualityProof.trans lhs.2 (.trans shared (.symm rhs.2)))
              if n == m then
                let pointer ← pointers a b
                if let some accessed := index.reflexive (.load a n) then pure (.load pointer n accessed)
                else pure (.symm (.load (.symm pointer) n (← OptionT.mk (pure (index.reflexive (.load b n))))))
              else
                guard (n ≠ 0 ∧ m ≠ 0)
                let pointer ← pointers (.mul a (.constant (ofK n))) (.mul b (.constant (ofK m)))
                if let some accessed := index.reflexive (.load a n) then
                  let first := EqualityProof.loadScale a n accessed
                  let middle := EqualityProof.load pointer 1 (.right first)
                  let last := EqualityProof.loadScale b m (.right middle)
                  pure (.trans first (.trans middle (.symm last)))
                else
                  let accessed ← OptionT.mk (pure (index.reflexive (.load b m)))
                  let last := EqualityProof.loadScale b m accessed
                  let middle := EqualityProof.load (.symm pointer) 1 (.right last)
                  let first := EqualityProof.loadScale a n (.right middle)
                  pure (.trans first (.trans (.symm middle) (.symm last)))
            | Term.constant _, _ | _, Term.constant _ => do
              let lhs ← OptionT.mk (pure (normalizeIndexed index (subterms b) 8 [] a))
              let rhs ← OptionT.mk (pure (normalizeIndexed index (subterms a) 8 [] b))
              let joined ← OptionT.mk (pure (pathIndexed index budget rhs.1 (lhs.1, endpoint index lhs.1 (.right lhs.2))))
              pure (.trans lhs.2 (.trans joined (.symm rhs.2)))
            | _, _ => failure
          let proof := match first with | none => core | some proof => .trans proof core
          pure (match last with | none => proof | some last => .trans proof (.symm last)) :
            OptionT (StateM AlignmentCache) EqualityProof).run
      OptionT.mk (pure candidates) : OptionT (StateM AlignmentCache) EqualityProof).run
    modify (·.insert key result)
    return result

/-- One equality query starts a fresh finite cache and independently checks its resulting derivation. -/
def align (index : DerivationIndex) (budget fuel : Nat) (left right : Term) : Option EqualityProof :=
  (alignCached index budget fuel left right).run' {}

/-- Literal quotient search cancels only a matching original multiplication with independently defined operands. -/
def quotientEquality (_premises : List Equation) (index : DerivationIndex) (target source : Term) : Option EqualityProof := do
  let .mul value (.constant inverse) := source | none
  let closure := index.congruence.get
  let equal := CongruenceSearch.equality closure
  let aliases := (target :: (index.originalPaths.getD target []).map (·.1)).eraseDups
  aliases.findSome? fun quotient =>
    (index.multiplications.getD quotient []).findSome? fun (scale, right, proof) => do
      let targetProof ← equal target quotient
      let literal : Option (E × EqualityProof) := match scale with
        | .constant x => some (x, EqualityProof.constant x)
        | _ => (index.originalPaths.getD scale []).findSome? fun (other, step) =>
            match other with | .constant x => some (x, step) | _ => none
      let (factor, scaleProof) ← literal
      guard (factor ≠ 0 ∧ factor⁻¹ = inverse)
      let valueProof ← equal right value
      let normalized := EqualityProof.trans
        (.mul (.operand 0 (.left proof)) (.symm scaleProof)) proof
      let (_, _, cancelled) ← literalQuotient (.mul quotient (.constant factor)) right normalized
      let result := EqualityProof.trans targetProof (.trans cancelled (.mul valueProof (.constant inverse)))
      guard (checkIndexed index target source result)
      pure result

/-- Product group certificates preserve original certified factors while normalizing exact capture aliases. -/
def groupPowerWith (index : DerivationIndex) (stops : List Term) : Nat → Term → Option EqualityProof
  | 0, _ => none
  | fuel + 1, value => do
    let exponent := 2 ^ 64 - 1
    if let some (_, proof) := (index.originalPaths.getD (.pow value exponent) []).find?
        (fun (target, _) => target == .constant 1) then return proof
    let normalized ← closeNormalization
      (fun index term => normalizeIndexed index stops 32 [] term) 4 {index with aliases := false} value
    if normalized.1 != value then
      if let some proof := groupPowerWith index stops fuel normalized.1 then
        return .trans (.pow normalized.2 exponent) proof
    let .mul left right := value | none
    let first ← groupPowerWith index stops fuel left
    let second ← groupPowerWith index stops fuel right
    let firstKey := index.nextReference
    let secondKey := firstKey + 1
    let firstRef := EqualityProof.reference firstKey
    let secondRef := EqualityProof.reference secondKey
    let definedLeft := EqualityProof.operand 0 (.left firstRef)
    let definedRight := EqualityProof.operand 0 (.left secondRef)
    pure (.share firstKey first (.share secondKey second
      (.trans (.mulPow definedLeft definedRight exponent)
        (.trans (.mul firstRef secondRef) (.constantMul 1 1)))))

/-- Exact original group equations select normalization stops without contributing a new premise. -/
def groupPower (index : DerivationIndex) (fuel : Nat) (value : Term) : Option EqualityProof :=
  let stops := index.premiseArray.toList.filterMap fun equation => match equation.left, equation.right with
    | .pow source 18446744073709551615, .constant one => if one == 1 then some source else none
    | _, _ => none
  groupPowerWith index stops fuel value

/-- Reuse one untrusted premise index while independently checking every derived equality and its exact endpoints. -/
def equalityCore (premises : List Equation) (index : DerivationIndex) (left right : Term) : Option EqualityProof := do
  if let .pow value 18446744073709551615 := left then
    if right == .constant 1 then
      if let some proof := groupPower index 16 value then
        if checkIndexed index left right proof then return proof
  if let some proof := quotientEquality premises index left right then return proof
  if let some proof := quotientEquality premises index right left then return .symm proof
  if let some (_, proof) := (index.originalPaths.getD left []).find? (fun (target, _) => target == right) then
    if checkIndexed index left right proof then return proof
  if left = right then
    if let some proof := index.reflexive left then return proof
    if let some normalized := normalizeIndexed index [] 24 [] left then
      let proof := EqualityProof.left normalized.2
      if checkIndexed index left right proof then return proof
  if let .roots value 0 bound := left then
    if right == .constant 0 then
      if let some normal := rootCanonical index value then
        if let some proof := (index.rootValues.get.getD normal.1 []).findSome? (fun edge => do
            guard (edge.bound == bound)
            let proof := EqualityProof.trans (.roots (.trans normal.2 (.symm edge.normalization)) 0 bound)
              (.premise edge.premise)
            guard (checkIndexed index left right proof)
            pure proof) then return proof
      if let some normal := normalizeClosed { index with aliases := false } 32 4 value then
        if let some proof := (index.rootValues.get.getD normal.1 []).findSome? (fun edge => do
            guard (edge.bound == bound)
            let proof := EqualityProof.trans (.roots (.trans normal.2 (.symm edge.normalization)) 0 bound)
              (.premise edge.premise)
            guard (checkIndexed index left right proof)
            pure proof) then return proof
  if let .roots .. := left then
    if let some forward := normalizeClosed index 32 8 left then
      if let some backward := normalizeClosed index 32 8 right then
        if forward.1 == backward.1 then
          let proof := EqualityProof.trans forward.2 (.symm backward.2)
          if checkIndexed index left right proof then return proof
  let original := { index with paths := index.originalPaths, pathClasses := index.originalPathClasses }
  if let some normalized := normalizeIndexed original (subterms left) 8 [] right then
    if let some joined := pathIndexed original premises.length left
        (normalized.1, endpoint original normalized.1 (.right normalized.2)) then
      let proof := EqualityProof.symm (.trans normalized.2 joined)
      if checkIndexed index left right proof then return proof
  if let some normalized := normalizeIndexed original (subterms right) 8 [] left then
    if let some joined := pathIndexed original premises.length right
        (normalized.1, endpoint original normalized.1 (.right normalized.2)) then
      let proof := EqualityProof.trans normalized.2 joined
      if checkIndexed index left right proof then return proof
  let closure := index.congruence.get
  if let some proof := CongruenceSearch.equality closure left right then
    if checkIndexed index left right proof then return proof
  let scaledRead := match left, right with
    | .load .., .mul (.local _) (.constant factor) | .mul (.local _) (.constant factor), .load .. => factor != 0 && factor != 1
    | _, _ => false
  if scaledRead then
    if let some forward := normalizeIndexed index [] 64 [] left then
      if let some backward := normalizeIndexed index [] 64 [] right then
        if forward.1 == backward.1 then
          let proof := EqualityProof.trans forward.2 (.symm backward.2)
          if checkIndexed index left right proof then return proof
  if let .limb .. := left then
    if let some forward := normalizeIndexed index [] 24 [] left then
      if let some backward := normalizeIndexed index [] 24 [] right then
        if forward.1 == backward.1 then
          let proof := EqualityProof.trans forward.2 (.symm backward.2)
          if checkIndexed index left right proof then return proof
  let scalarPower := match left, right with
    | .local _, .mul .. | .local _, .pow .. => (subterms right).any fun term => match term with | .pow .. => true | _ => false
    | .mul .., .local _ | .pow .., .local _ => (subterms left).any fun term => match term with | .pow .. => true | _ => false
    | _, _ => false
  if scalarPower then
    let addressIndex := { index with aliases := false }
    if let some forward := normalizeClosed addressIndex 64 16 left then
      if let some backward := normalizeClosed addressIndex 64 16 right then
        if forward.1 == backward.1 then
          let proof := EqualityProof.trans forward.2 (.symm backward.2)
          if checkIndexed index left right proof then return proof
  if (match left, right with | .load .., .mul .. | .mul .., .load .. => true | _, _ => false) then
    let addressIndex := { index with aliases := false }
    if let some forward := normalizeClosed addressIndex 64 16 left then
      if let some backward := normalizeClosed addressIndex 64 16 right then
        if forward.1 == backward.1 then
          let proof := EqualityProof.trans forward.2 (.symm backward.2)
          if checkIndexed index left right proof then return proof
  if let some proof := align index premises.length 8 left right then
    if checkIndexed index left right proof then return proof
  if (match left, right with | .load .., _ | _, .load .. => true | _, _ => false) then
    let addressIndex := { index with aliases := false }
    if let some forward := normalizeClosed addressIndex 64 16 left then
      if let some backward := normalizeClosed addressIndex 64 16 right then
        if forward.1 == backward.1 then
          let proof := EqualityProof.trans forward.2 (.symm backward.2)
          if checkIndexed index left right proof then return proof
  if let some backward := normalizeIndexed index (subterms left) 8 [] right then
    if let some finish := pathIndexed index premises.length left (backward.1, endpoint index backward.1 (.right backward.2)) then
      let proof := EqualityProof.symm (.trans backward.2 finish)
      if checkIndexed index left right proof then return proof
  if let some forward := normalizeIndexed index (subterms right) 8 [] left then
    if let some finish := pathIndexed index premises.length right (forward.1, endpoint index forward.1 (.right forward.2)) then
      let proof := EqualityProof.trans forward.2 finish
      if checkIndexed index left right proof then return proof
  if let some forward := normalizeIndexed index (subterms right) 8 [] left then
    if let some backward := normalizeIndexed index (subterms left) 8 [] right then
      if let some joined := align index premises.length 8 forward.1 backward.1 then
        let proof := EqualityProof.trans forward.2 (.trans joined (.symm backward.2))
        if checkIndexed index left right proof then return proof
  if let some forward := expandIndexed index (subterms right) 8 [] left then
    if let some backward := expandIndexed index (subterms left) 8 [] right then
      if let some finish := pathIndexed index premises.length backward.1 (forward.1, endpoint index forward.1 (.right forward.2)) then
        let proof := EqualityProof.trans forward.2 (.trans finish (.symm backward.2))
        if checkIndexed index left right proof then return proof
  let a ← normalizeIndexed index [] 8 [] left
  let b ← normalizeIndexed index [] 8 [] right
  let joined ← pathIndexed index premises.length b.1 (a.1, endpoint index a.1 (.right a.2))
  let proof := EqualityProof.trans a.2 (.trans joined (.symm b.2))
  guard (checkIndexed index left right proof)
  pure proof

/-- Finite-root aliases transport their original checked value once through each exact root. -/
def equalityIndexed (premises : List Equation) (index : DerivationIndex) (left right : Term) : Option EqualityProof := do
  if let some (_, proof) := (index.paths.getD left []).find? (fun (target, _) => target == right) then
    if checkIndexed index left right proof then return proof
  if right == .constant 0 then
    if let some (value, count) := FiniteRoots.decode left then
      if let some normal := rootCanonical index value then
        let selected := (index.rootValues.get.getD normal.1 []).findSome? fun edge => do
          guard (count == edge.bound)
          let proof := EqualityProof.trans (.roots (.trans normal.2 (.symm edge.normalization)) 0 count) (.premise edge.premise)
          guard (checkIndexed index left right proof)
          pure proof
        if let some proof := selected then return proof
      if let some normal := normalizeClosed { index with aliases := false } 32 4 value then
        let selected := (index.rootValues.get.getD normal.1 []).findSome? fun edge => do
          guard (count == edge.bound)
          let valueProof := EqualityProof.trans normal.2 (.symm edge.normalization)
          let proof := EqualityProof.trans (FiniteRoots.congruence valueProof 0 count) (.premise edge.premise)
          guard (checkIndexed index left right proof)
          pure proof
        if let some proof := selected then return proof
      let transported := premises.zipIdx.findSome? fun (equation, i) => do
        guard (equation.right == .constant 0)
        let (actual, bound) ← FiniteRoots.decode equation.left
        guard (count == bound)
        let proof ← equalityCore premises index value actual
        let result := EqualityProof.trans (FiniteRoots.congruence proof 0 count) (.premise i)
        guard (checkIndexed index left right result)
        pure result
      if let some proof := transported then return proof
  equalityCore premises index left right

/-- Build an untrusted premise index for one independently checked equality derivation. -/
def equality (premises : List Equation) (left right : Term) : Option EqualityProof :=
  equalityIndexed premises (searchIndex premises (defined premises)) left right

/-- Every factor of an established nonzero product inherits a checked nonzero derivation. -/
def nonzeroFactors (term : Term) (proof : NonzeroProof) : List (Term × NonzeroProof) :=
  (term, proof) :: match term with
    | .mul a b => nonzeroFactors a (.left proof) ++ nonzeroFactors b (.right proof)
    | .pow a n => if 0 < n then nonzeroFactors a (.power proof) else []
    | _ => []

/-- Find nonzero literals or factors of actual multiplication constraints with a nonzero literal result. -/
def nonzeroIndexed (premises : List Equation) (search : DerivationIndex) (term : Term) : Option NonzeroProof := do
  if let some normalized := normalizeIndexed search [] 8 [] term then
    if let .constant value := normalized.1 then
      if value ≠ 0 then return .equal normalized.2 (.constant value)
  let targetNormal := Thunk.mk fun _ => normalizeIndexed { search with aliases := false } [] 16 [] term
  premises.zipIdx.findSome? fun (eq, index) => Id.run do
    for (product, result, equality) in [(eq.left, eq.right, EqualityProof.premise index),
        (eq.right, eq.left, EqualityProof.symm (.premise index))] do
      if !(match product with | .mul .. | .pow .. => true | _ => false) then continue
      let literal := (search.originalPaths.getD result []).find? fun (target, _) =>
        match target with | .constant _ => true | _ => false
      let some resultNormal := literal.orElse (fun _ => normalizeIndexed search [] 8 [] result) | continue
      let .constant value := resultNormal.1 | continue
      if value = 0 then continue
      let productProof := NonzeroProof.equal (.trans equality resultNormal.2) (.constant value)
      for (factor, proof) in nonzeroFactors product productProof do
        let mut alternatives := [(factor, proof)]
        if let some (normal, normalization) := normalizeIndexed search [] 8 [] factor then
          if normal != factor then
            alternatives := alternatives ++ nonzeroFactors normal (.equal (.symm normalization) proof)
        for (candidate, evidence) in alternatives do
          let transport : Option EqualityProof := do
            if let some defined := search.reflexive term then
              if let some proof := pathIndexed search premises.length candidate (term, defined) then return proof
            let first ← targetNormal.get
            let last ← normalizeIndexed { search with aliases := false } [] 16 [] candidate
            guard (first.1 == last.1)
            pure (.trans first.2 (.symm last.2))
          let some equality := transport | continue
          let certificate := NonzeroProof.equal equality evidence
          if certificate.check premises = some term then return some certificate
    return none

/-- Standalone nonzero search indexes the exact original instruction premises once. -/
def nonzero (premises : List Equation) (term : Term) : Option NonzeroProof :=
  nonzeroIndexed premises (searchIndex premises (defined premises)) term

/-- Defined nonzero products compose exact factor evidence before transport through actual aliases. -/
def nonzeroProduct (premises : List Equation) (index : DerivationIndex) : Nat → Term → Option NonzeroProof
  | 0, _ => none
  | fuel + 1, term => do
    if let some proof := nonzeroIndexed premises index term then return proof
    if let .mul left right := term then
      if let some a := nonzeroProduct premises index fuel left then
        if let some b := nonzeroProduct premises index fuel right then return .multiply a b
    let (normal, equality) ← normalizeIndexed index [] 8 [] term
    guard (normal != term)
    pure (.equal equality (← nonzeroProduct premises index fuel normal))

/-- Complement quotient search proves denominator nonzeroness from actual source and instruction equations. -/
def divisionNonzero (premises : List Equation) (index : DerivationIndex)
    (numerator denominator quotient : Term) : Option NonzeroProof := do
  if let some (.constant value, proof) := normalizeIndexed index [] 8 [] denominator then
    if value ≠ 0 then return .equal proof (.constant value)
  let complement : Option NonzeroProof := do
    let forms := numerator :: ((normalizeIndexed { index with aliases := false } [] 8 [] numerator).toList.map (·.1))
    forms.findSome? fun form => do
      let .add left right := form | none
      [(left, right), (right, left)].findSome? fun (one, challenge) => do
        let (.constant literal, _) ← normalizeIndexed index [] 8 [] one | none
        guard (literal == 1)
        let multiplication ← equalityIndexed premises index (.mul quotient denominator) (.add (.constant 1) challenge)
        let factors : List Term := (subterms denominator ++
          ((normalizeIndexed { index with aliases := false } [] 8 [] denominator).toList.flatMap (fun (pair : Normal) => subterms pair.1)) ++
          [Term.constant 1]).filter fun term => match term with | .constant value => value != 0 | _ => false
        factors.eraseDups.findSome? fun factor => do
          let relation ← equalityIndexed premises index denominator (.mul challenge factor)
          let .constant value := factor | none
          let proof := NonzeroProof.complement denominator quotient challenge factor multiplication relation (.constant value)
          guard (proof.check premises = some denominator)
          pure proof
  if let some proof := complement then return proof
  if let some proof := nonzeroProduct premises index 4 numerator then
    if let some multiplication := equalityIndexed premises index (.mul quotient denominator) numerator then
      let evidence := NonzeroProof.right (.equal multiplication proof)
      if evidence.check premises == some denominator then return evidence
  nonzeroIndexed premises index denominator

end LeanVmSecurity.Recursion.Translation.Dsl.Derive
