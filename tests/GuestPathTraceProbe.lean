/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RegistryPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopPinned
public import LeanVmSecurityTests.GuestChildPathCurrent
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NonzeroCasesSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerPinned

/-! Untrusted finite raw-path search retains exact instructions, initialized cells and exhaustive selector cases. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.PathObservationTrace
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Search indices contain only concrete target candidates and independently checkable initialized cells. -/
structure Context where
  /-- The complete raw program remains the independent checker's input. -/
  raw : Array Translation.Pinned.RawInstruction
  /-- Concrete code addresses bound untrusted destination lookup. -/
  targets : Std.HashMap Term Nat
  /-- Only previously established complete contracts may summarize an observed callee. -/
  contracts : Array ContractCalls.Contract
  /-- Each initialized cell retains its exact offset, value and original equation index. -/
  globals : Std.HashMap Nat (Nat × E × Nat)

/-- Every concrete program address supplies only an advisory destination; actual fetched instructions remain checked. -/
def context (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) : Context := Id.run do
  let mut targets := ({} : Std.HashMap Term Nat)
  let mut address : K := 1
  for pc in List.range (raw.size + 1) do
    targets := targets.insert (.constant (ofK address)) pc
    address := address * g
  let mut globals := ({} : Std.HashMap Nat (Nat × E × Nat))
  let mut index := 0
  for instruction in raw do
    if instruction.instruction.opcode == .jump then break
    if let some _ := instructionEquation instruction.instruction then
      if let .set offset a b c := instruction then
        globals := globals.insert (gpow offset).toBitVec.toNat (offset, E.ofLimbs (K.ofBits a) (K.ofBits b) (K.ofBits c), index)
      index := index + 1
  return ⟨raw, targets, contracts, globals⟩

/-- Literal source cases and equivalent physical reads retain independent exact normalization certificates. -/
def literalValue (index : DerivationIndex) (term : Term) : Option (E × EqualityProof) :=
  ((index.originalPaths.getD term []).findSome? fun (target, proof) => match target with
    | .constant value => some (value, proof)
    | _ => none).orElse fun _ =>
  [{index with aliases := false}, {index with refinedReads := true}].findSome? fun search => do
    let (normal, proof) ← Derive.normalizeClosed search 32 8 term
    match normal with
    | .constant value => pure (value, proof)
    | .load pointer offset => do
      let address ← Derive.normalizeClosed search 32 8 pointer
      let (.constant value, literal) ← Derive.literalRead search pointer offset address (.right proof) | none
      pure (value, .trans proof literal)
    | _ => none

/-- A dispatch lookup exposes its exact absolute address before consulting the initialized table. -/
def literalRead (index : DerivationIndex) (term : Term) : Option (E × K × EqualityProof) :=
  ((index.reflexive term).toList.map (term, ·) ++ index.originalPaths.getD term []).findSome? fun (source, edge) =>
    [{index with aliases := false}, {index with refinedReads := true}].findSome? fun search => do
      let normal ← if source == term then Derive.normalizeClosed search 32 8 source
        else Derive.normalizeIndexed search [] 32 [term] source
      let .load (.constant address) offset := normal.1 | none
      pure (address, offset, .trans edge normal.2)

/-- Conflicting exact literal edges close a path only through an independently checked distinct-literal equality. -/
def literalConflict (premises : List Equation) (index : DerivationIndex) : Option Inconsistent.Evidence :=
  index.equations.toList.findSome? fun (_, edges) => do
    let literals := edges.filterMap fun (term, proof) => match term with
      | .constant value => some (value, proof)
      | _ => none
    let (first, proof) :: rest := literals | none
    let (second, other) ← rest.find? (fun (value, _) => value != first)
    let evidence : Inconsistent.Evidence := ⟨first, second, .trans (.symm proof) other⟩
    guard (Inconsistent.check premises evidence)
    pure evidence

/-- A requested smaller interval may split only an independently proved complete finite selector domain. -/
def narrowing (goals premises : List Equation) (index : DerivationIndex) : Option (Term × Nat × EqualityProof) :=
  goals.findSome? fun goal => do
    guard (goal.right == .constant 0)
    let (value, limit) ← FiniteRoots.decode goal.left
    guard ((literalValue index value).isNone)
    premises.zipIdx.findSome? fun (equation, position) => do
      guard (equation.right == .constant 0)
      let (selector, capacity) ← FiniteRoots.decode equation.left
      guard (limit < capacity ∧ capacity ≤ 64)
      guard (!(index.originalPaths.getD selector []).any fun (value, _) => match value with
        | .constant _ => true
        | _ => false)
      let same ← Derive.equalityIndexed premises index value selector
      guard (!(Derive.normalizeClosed index 16 4 selector).any (fun normalized =>
        match normalized.1 with | .constant _ => true | _ => false))
      pure (value, capacity, .trans (.roots same 0 capacity) (.premise position))

/-- Raw observations use finite local bound derivations before advancing through the original instructions. -/
def established (premises : List Equation) (index : DerivationIndex) (goal : Equation) : Option Preconditions.Evidence := do
  if goal.right == .constant 0 then
    if let some (value, limit) := FiniteRoots.decode goal.left then
      if let some proof := ExponentBoundSynthesis.rooted premises index limit value then
        return .range value limit proof
      if let some (literal, equality) := literalValue index value then
        let exponent ← (List.range limit).find? (fun exponent => literal == ofK (gpow exponent))
        let evidence := ExponentBound.Evidence.equal equality (.constant exponent)
        guard (ExponentBound.check premises value limit evidence)
        return .range value limit evidence
      return .range value limit (← ExponentBoundSynthesis.demanded premises index [limit] value)
  PreconditionSynthesis.establishedIndexed premises index goal

/-- Conditional pointer requirements select the exact empty-count comparison as an exhaustive source-value case. -/
def emptyComparison (goals premises : List Equation) (index : DerivationIndex) : Option (Term × Term × EqualityProof) :=
  goals.findSome? fun goal => do
    guard (goal.right == .constant 0)
    let .mul (.pow comparison 6277101735386680763835789423207666416102355444464034512895)
      (.add (.pow _ 18446744073709551615) (.constant one)) := goal.left | none
    guard (one == 1)
    let .add count (.constant one) := comparison | none
    guard (one == 1)
    guard (!premises.any fun equation => equation.left == comparison && equation.right == .constant 0 ||
      equation.left == (BranchFacts.nonzeroEquation comparison).left)
    let defined ← index.reflexive comparison
    pure (comparison, count, defined)

/-- An observed nonzero branch reuses its exact exhaustive-case equation without scanning unrelated products. -/
def branchNonzero (premises : List Equation) (index : DerivationIndex) (condition : Term) : Option NonzeroProof := do
  let power := Term.pow condition (2 ^ 192 - 1)
  (index.originalPaths.getD power []).findSome? fun (term, equality) => do
    let .constant value := term | none
    guard (value ≠ 0)
    let proof := NonzeroProof.power (.equal equality (.constant value))
    guard (proof.check premises == some condition)
    pure proof

/-- Exact saved registers and all rebased assumptions independently justify an observed contract summary. -/
def summary (ctx : Context) (start : Nat) (frame : Term) (premises : List Equation)
    (index : DerivationIndex) : Option (RawSummary.Certificate × ContractCalls.Contract) := do
  let candidates := ctx.contracts.toList.zipIdx |>.filter (fun (contract, _) => contract.home.entry == start)
  guard (!candidates.isEmpty)
  let (address, pcProof) ← literalValue index (.load frame 1)
  let resume ← ctx.targets[Term.constant address]?
  let saved := Term.load frame g
  let (caller, fpProof) ← Derive.normalizeClosed index 32 8 saved
  let callerBase ← if let some proof := ContractSynthesis.base [] caller then pure (.base proof)
    else pure (.read 1 (← Derive.equalityIndexed premises index (.load caller 1) (.load caller 1)))
  candidates.findSome? fun (contract, position) => do
    let assumptions ← contract.equations.mapM fun equation =>
      established premises index (Postconditions.inFrame frame equation)
    let certificate : RawSummary.Certificate := ⟨position, resume, caller, pcProof, fpProof, callerBase, assumptions⟩
    let selected ← RawSummary.check ctx.contracts start frame premises certificate
    pure (certificate, selected)

namespace Indexed

/-- A raw-path search caches an index only for its complete ordered original equations. -/
structure SearchCache where
  /-- The cached premises and all independently checkable derivations use the same absolute indices. -/
  previous : Option (List Equation × DerivationIndex) := none

/-- Pure candidate failure lifts into finite cached search without supplying semantic premises. -/
instance : MonadLift Option (OptionT (StateM SearchCache)) := ⟨fun action => OptionT.mk (pure action)⟩

/-- Exact ordered endpoint comparison prevents reuse across different branch assumptions. -/
def samePremises : List Equation → List Equation → Bool
  | [], [] => true
  | a :: rest, b :: remaining => a.left == b.left && a.right == b.right && samePremises rest remaining
  | _, _ => false

/-- A cache extension retains absolute premise indices only after the complete earlier prefix matches. -/
def getIndex (premises : List Equation) : StateM SearchCache DerivationIndex := do
  let previous := (← get).previous
  if let some (earlier, index) := previous then
    if samePremises earlier premises then return index
  let index := match previous with
    | some (earlier, index) =>
      let count := earlier.length
      if samePremises earlier (premises.take count) then
        Derive.extendPremises index count (premises.drop count) premises
      else Derive.searchIndex premises (Derive.defined premises)
    | none => Derive.searchIndex premises (Derive.defined premises)
  set ({previous := some (premises, index)} : SearchCache)
  return index

/-- Every successful search result retains the same root-frame goals through actual calls and returns. -/
def construct (ctx : Context) (goals : List Equation) :
    Nat → Nat → Term → List Equation → OptionT (StateM SearchCache) PathObservation.Certificate
  | 0, _, _, _ => failure
  | fuel + 1, start, frame, premises => do
    dbg_trace "RAW start={start} fuel={fuel} facts={premises.length}"
    let index ← getIndex premises
    if let some evidence := literalConflict premises index then return .impossible evidence
    if let some evidence := premises.zipIdx.findSome? (fun (equation, position) => do
        let .pow _ 6277101735386680763835789423207666416102355444464034512895 := equation.left | failure
        let (.constant left, first) ← Derive.normalizeClosed {index with aliases := false} 32 16 equation.left | failure
        let (.constant right, second) ← Derive.normalizeClosed {index with aliases := false} 32 16 equation.right | failure
        guard (left ≠ right)
        let evidence : Inconsistent.Evidence := ⟨left, right, .trans (.symm first) (.trans (.premise position) second)⟩
        guard (Inconsistent.check premises evidence)
        pure evidence) then
      return .impossible evidence
    if let some (certificate, contract) := summary ctx start frame premises index then
      dbg_trace "RAW SUMMARY start={start} resume={certificate.resume}"
      return .summary certificate (← construct ctx goals fuel certificate.resume certificate.caller
        (premises ++ contract.postconditions.map (Postconditions.inFrame frame)))
    if let some proofs := goals.mapM (established premises index) then
      dbg_trace "RAW FINISH start={start}"
      return .finish proofs
    if let some (comparison, count, defined) := emptyComparison goals premises index then
      let zeros := premises ++ [⟨comparison, .constant 0⟩]
      let emptyGoal : Equation := ⟨count, .constant 1⟩
      let empty ← PreconditionSynthesis.established zeros emptyGoal
      let zero ← construct ctx goals fuel start frame (zeros ++ [emptyGoal])
      let nonzero ← construct ctx goals fuel start frame (premises ++ [BranchFacts.nonzeroEquation comparison])
      return .split comparison defined (.establish empty zero) nonzero
    if let some (selector, capacity, domain) := narrowing goals premises index then
      let branches ← (List.finRange capacity).mapM fun chosen =>
        construct ctx goals fuel start frame (premises ++ [⟨selector, .constant (ofK (gpow chosen.val))⟩])
      return .cases selector capacity domain (fun i => branches[i.val]?.getD (.finish []))
    if CompilerData.functions.any (fun helper => helper.source.name == "list_split" && helper.entry + helper.size - 1 == start) then
      let bigs := Term.load frame (gpow 6)
      let groups := Term.load frame (gpow 7)
      let rest := Term.load frame (gpow 8)
      let rebuilt : Equation := ⟨.mul (.mul (.pow bigs 136) (.pow groups 17)) rest, .load frame (gpow 2)⟩
      if !premises.any (fun old => old.left == rebuilt.left && old.right == rebuilt.right) then
        if let some proof := PreconditionSynthesis.establishedIndexed premises index rebuilt then
          return .establish proof (← construct ctx goals fuel start frame (premises ++ [rebuilt]))
      let value := Term.load frame (gpow 8)
      let complement := Term.load frame (gpow 10)
      let equation : Equation := ⟨FiniteRoots.term value 0 17, .constant 0⟩
      if !premises.any (fun old => old.left == equation.left && old.right == equation.right) then
        let first := Derive.equalityIndexed premises index (.load value 1) (.load value 1)
        let second := Derive.equalityIndexed premises index (.load complement 1) (.load complement 1)
        let baseProduct := Derive.equalityIndexed premises index (.mul value complement) (.constant (ofK (gpow 16)))
        let product := baseProduct.map fun proof => EqualityProof.trans (.mul proof (.constant (ofK g)))
          (.constantMul (ofK (gpow 16)) (ofK g))
        if let (some first, some second, some product) := (first, second, product) then
          let proof : Preconditions.Evidence := .range value 17 (.range value 17 ⟨complement, first, second, product⟩)
          if proof.check premises |>.isSome then
            return .establish proof (← construct ctx goals fuel start frame (premises ++ [equation]))
    if let some (value, proof) := Derive.normalizeClosed index 16 4 frame then
      if value != frame then
        return .frame value proof (← construct ctx goals fuel start value premises)
    let mut globals : List (Nat × E × Nat) := []
    let mut equations := premises
    for (term, _) in Derive.defined premises do
      if let .load pointer offset := term then
        if let some (value, _) := literalValue index pointer then
          if IsInK value then
            if let some cell@(location, word, _) := ctx.globals[(value.limb 0 * offset).toBitVec.toNat]? then
              let equation := GlobalInitialization.cellEquation location word
              if !(equations.any fun original => original.left == equation.left && original.right == equation.right) then
                globals := globals ++ [cell]
                equations := equations ++ [equation]
    if !globals.isEmpty then
      let rest ← construct ctx goals fuel start frame equations
      return globals.foldr (fun (location, word, position) rest => .global location word (.premise position) rest) rest
    let code := ((ctx.raw.extract start (start + 64)).toList.takeWhile (fun instruction => instruction.instruction.opcode != .jump)).map (·.instruction)
    if !code.isEmpty then
      let facts := premises ++ (prefixFacts start code).1.map (Postconditions.inFrame frame)
      let closed := AddressPowers.facts (addressClosure facts)
      return .consume code (.closure (← construct ctx goals fuel (start + code.length) frame closed))
    let raw ← ctx.raw[start]?
    let instruction := raw.instruction
    let demanded := (Demand.equations instruction).map (Postconditions.inFrame frame)
    if demanded.any (fun fresh => !premises.any (fun old => old.left == fresh.left && old.right == fresh.right)) then
      let facts := premises ++ demanded
      return .demand instruction (.closure (← construct ctx goals fuel start frame (AddressPowers.facts (addressClosure facts))))
    let .jump c d f := raw | failure
    let condition := Term.load frame (gpow c)
    if let some zero := Derive.equalityIndexed premises index condition (.constant 0) then
      if let some (.constant value, literal) := Derive.normalizeClosed {index with refinedReads := true} 32 8 condition then
        if value ≠ 0 then
          return .impossible ⟨0, value, .trans (.symm zero) literal⟩
      return .untaken zero (← construct ctx goals fuel (start + 1) frame premises)
    let literalNonzero : Option NonzeroProof := do
      let (.constant value, proof) ← Derive.normalizeClosed index 32 8 condition | failure
      guard (value ≠ 0)
      pure (.equal proof (.constant value))
    if let some nonzero := literalNonzero.orElse (fun _ => branchNonzero premises index condition) then
      let destination := Term.load frame (gpow d)
      if let some (address, proof) := literalValue index destination then
        if let some target := ctx.targets[Term.constant address]? then
          return .taken target nonzero proof (← construct ctx goals fuel target (.load frame (gpow f)) premises)
      if let some (address, offset, normalized) := literalRead index destination then
        if IsInK address then
          if let some (location, value, position) := ctx.globals[(address.limb 0 * offset).toBitVec.toNat]? then
            let equation := GlobalInitialization.cellEquation location value
            if let some (_, original) := premises.zipIdx.find? (fun (old, _) => old.left == equation.left && old.right == equation.right) then
              let global := EqualityProof.premise original
              let actual := EqualityProof.loadScale (.constant address) offset (.right normalized)
              let actualValue := EqualityProof.load (.constantMul address (ofK offset)) 1 (.right actual)
              let initialized := EqualityProof.loadScale (.constant (ofK 1)) (gpow location) (.left global)
              let initializedValue := EqualityProof.load (.constantMul (ofK 1) (ofK (gpow location))) 1 (.right initialized)
              let proof := EqualityProof.trans normalized (.trans actual (.trans actualValue
                (.trans (.symm initializedValue) (.trans (.symm initialized) global))))
              if let some target := ctx.targets[Term.constant value]? then
                if checkTermEq premises destination (.constant value) proof then
                  return .taken target nonzero proof (← construct ctx goals fuel target (.load frame (gpow f)) premises)
            else
              return .global location value (.premise position)
                (← construct ctx goals fuel start frame (premises ++ [equation]))
      let normalized := (Derive.normalizeClosed {index with aliases := false} 16 8 destination).toList.map (·.1)
      let selectors := normalized.filterMap fun term => match term with | .load pointer _ => some pointer | _ => none
      let terms := (selectors ++ NonzeroCasesSynthesis.dependencies index 16 [] (normalized ++ [destination])).eraseDups
      for selector in terms do
        match selector with | .local _ | .load _ _ => pure () | _ => continue
        if (Derive.normalizeClosed index 16 8 selector).any (fun normalized =>
            match normalized.1 with | .constant _ => true | _ => false) then continue
        for bound in [17] do
          let equation : Equation := ⟨FiniteRoots.term selector 0 bound, .constant 0⟩
          if let some evidence := PreconditionSynthesis.establishedIndexed premises index equation then
            let extended := premises ++ [equation]
            let branches ← (List.finRange bound).mapM fun chosen =>
              construct ctx goals fuel start frame (extended ++ [⟨selector, .constant (ofK (gpow chosen.val))⟩])
            return .establish evidence (.cases selector bound (.premise premises.length)
              (fun i => branches[i.val]?.getD (.finish [])))

      failure
    else
      let defined ← index.reflexive condition
      let zeros := premises ++ [⟨condition, .constant 0⟩]
      let zeroIndex := Derive.searchIndex zeros (Derive.defined zeros)
      let alternatives := (index.originalPaths.getD condition []).map (·.1) ++
        (Derive.normalizeClosed {index with aliases := false} 16 8 condition).toList.map (·.1)
      let learned := alternatives.findSome? fun expression => do
        let .add a b := expression | failure
        let equation : Equation := ⟨a, b⟩
        let proof ← PreconditionSynthesis.establishedIndexed zeros zeroIndex equation
        pure (equation, proof)
      let zero ← if let some (equation, proof) := learned then
        pure (.establish proof (← construct ctx goals fuel start frame (zeros ++ [equation])))
      else construct ctx goals fuel start frame zeros
      let nonzero ← construct ctx goals fuel start frame (premises ++ [BranchFacts.nonzeroEquation condition])
      pure (.split condition defined zero nonzero)

end Indexed

/-- Raw-path construction shares exact-prefix search indices while retaining the original independent checker. -/
def construct (ctx : Context) (goals : List Equation) (fuel start : Nat) (frame : Term) (premises : List Equation) :
    Option PathObservation.Certificate :=
  ((Indexed.construct ctx goals fuel start frame premises).run.run ⟨none⟩).1

/-- A generated raw observation is exported only after its complete independent checker accepts. -/
def candidate (ctx : Context) (goals : List Equation) (start : Nat) (premises : List Equation) :
    Option PathObservation.Certificate := do
  let certificate ← construct ctx goals 4096 start (.frame 1) premises
  guard (PathObservation.check ctx.raw ctx.contracts goals start (.frame 1) premises certificate)
  pure certificate

end LeanVmSecurity.Recursion.Translation.Dsl.PathObservationTrace

namespace GuestPathTraceProbe
open LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics
def availableState (raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction) : ContractRegistry.State := Id.run do
  let functions := ContractHints.candidates.flatMap fun (index, name, constants) => Id.run do
    let some helper := CompilerData.functions[index]? | return []
    let some home := ContractConstruction.contract Pinned.source helper name constants | return []
    if name == "opening_queries" then
      return (QueryWindows.counts Pinned.source home.map).filterMap fun count => do
        let extra ← QueryWindows.equations Pinned.source home.map count
        pure { home with equations := home.equations ++ extra }
    return [home]
  let loops := LoopHints.candidates.entries.flatMap fun record => Id.run do
    let some occurrence := LoopHints.candidates.lookup record.index | return []
    let some helper := CompilerData.functions[record.index]? | return []
    let some selected := LoopPinned.obligation occurrence.outer helper occurrence.statement | return []
    if let .for_ 1566 _ _ (.runtime (.genPow exponent)) _ := occurrence.statement then
      let some count := occurrence.outer.integer Pinned.source exponent | return []
      let some prefixes := (List.range (count + 1)).mapM (QueryWindows.decodedPrefix Pinned.source occurrence.outer) | return []
      return [⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop, selected.equations, [],
        prefixes[count]!, .finite count, prefixes.map (List.map (Postconditions.inFrame (.local g)))⟩]
    if let .for_ 1410 _ _ _ _ := occurrence.statement then
      return (QueryWindows.counts Pinned.source occurrence.outer).filterMap fun count => do
        let extra ← QueryWindows.equations Pinned.source occurrence.outer count
        pure ⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop,
          selected.equations ++ extra.map (Postconditions.inFrame (.local g)), [], selected.postconditions, .finite count, []⟩
    return [⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop,
      selected.equations, [], selected.postconditions, .all, []⟩]
  let state : ContractRegistry.State := ⟨functions.toArray, loops.toArray⟩
  let some occurrence := RegistryPinned.loopOccurrence raw state 419 | return state
  let some helper := CompilerData.functions[419]? | return state
  let some selected := LoopPinned.obligation occurrence.outer helper occurrence.statement | return state
  return {state with loops := state.loops.map fun contract =>
    if contract.helper.entry == helper.entry then
      {contract with outer := occurrence.outer, equations := selected.equations, postconditions := selected.postconditions}
    else contract}

end GuestPathTraceProbe

public def main : IO Unit := do
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
  let state := GuestPathTraceProbe.availableState raw
  let ctx := LeanVmSecurity.Recursion.Translation.Dsl.PathObservationTrace.context raw state.functions
  let result := LeanVmSecurity.Recursion.Translation.Dsl.PathObservationTrace.candidate ctx ChildPathCurrent.invariants 175047 ChildPathCurrent.facts
  IO.println s!"RESULT {result.isSome}"
