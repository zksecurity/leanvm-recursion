/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RegistryPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Program

/-! Production opening-helper construction and independent complete-entry checking against advisory dependencies. -/

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl
set_option autoImplicit false
set_option maxRecDepth 65536

/-- Collect actual callee identities, using index zero to record the checked opening prefix. -/
def traceDependencies (state : ContractRegistry.State) : SourceTrace.Certificate → List Nat
  | .done | .finish _ | .edge .. => []
  | .consume _ rest | .demand _ rest | .observe _ rest | .closure rest | .imageClosure rest | .fixedRead _ rest | .step _ rest | .exponentRange _ rest
  | .counterHash _ _ rest | .paths _ _ rest | .childDigest _ rest | .duplex _ _ rest | .fullDuplex _ _ rest | .wholeSponge _ _ rest | .hash64 _ _ _ rest | .hashShort _ _ _ rest | .hashTail _ _ _ rest | .emptySponge _ _ _ rest
  | .membership _ rest | .branch rest | .unroll rest | .baseTransport _ rest => traceDependencies state rest
  | .openingBounds _ leading rest => 0 :: (traceDependencies state leading ++ traceDependencies state rest)
  | .inlineDispatch _ _ _ _ _ _ rest => traceDependencies state rest
  | .chainedDispatch _ stages _ branches rest =>
      (stages.zipIdx.flatMap fun (stage, i) =>
        ((List.range 1024).takeWhile fun j => stage.target j != 0).flatMap fun j => traceDependencies state (branches i j)) ++
        traceDependencies state rest
  | .runtimeCall call rest | .runtimeBind call _ _ _ rest | .runtimeExpression _ call _ _ rest =>
      ((state.functions[call.index]?).toList.map fun contract =>
        CompilerData.functions.toList.findIdx (fun home => home.entry == contract.home.entry)) ++ traceDependencies state rest
  | .matchDispatch certificate rest =>
      (certificate.arms.flatMap fun evidence =>
        (state.functions[evidence.call.index]?).toList.map fun contract =>
          CompilerData.functions.toList.findIdx (fun home => home.entry == contract.home.entry)) ++ traceDependencies state rest
  | .runtimeLoop entry rest =>
      ((state.loops[entry.index]?).toList.map fun contract =>
        CompilerData.functions.toList.findIdx (fun home => home.entry == contract.helper.entry)) ++ traceDependencies state rest
  | .runtimeBranch _ _ _ zero nonzero rest => traceDependencies state zero ++ traceDependencies state nonzero ++ traceDependencies state rest
  | .inlineCall _ callee rest | .inlineBind _ callee _ _ rest | .inlineExpression _ _ callee _ rest =>
      traceDependencies state callee ++ traceDependencies state rest

/-- Advisory summaries exercise candidate generation without asserting their semantic correctness. -/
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


/-- Reject a missing original prefix, an incomplete helper, or a dependency outside the explicit registry. -/
public def main : IO Unit := do
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "pinned program parsing")
  let state := availableState raw
  let some entry := RegistryPinned.candidate raw state 18 | throw (IO.userError "opening helper candidate")
  let .function function := entry | throw (IO.userError "opening helper entry shape")
  let .source certificate := function.evidence | throw (IO.userError "opening helper source certificate")
  let dependencies := (traceDependencies state certificate.source).eraseDups
  unless dependencies.contains 0 do throw (IO.userError "missing checked opening prefix")
  unless (OpeningFacts.equations (.constant 1)).length == 9 do
    throw (IO.userError "opening prefix dimension count")
  unless dependencies.all (fun index => index == 0 || RegistryPinned.checkedIndices.contains index) do
    throw (IO.userError s!"opening helper unresolved dependencies: {dependencies}")
  unless (ContractRegistry.checkEntry Pinned.source raw state entry).isSome do
    throw (IO.userError "opening helper independent checker rejected")
  IO.println s!"opening helper18: production candidate and complete checker accepted; nine prefix bounds; {(dependencies.filter (· != 0)).length} advisory dependencies"
