module
import GuestCheckDiagnostics
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramValidation
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RegistryPinned
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopPinned
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopSynthesis
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopFlowHints
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractConstruction
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractHints
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceSynthesis
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowHints
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangePinned
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerPinned
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowPinned
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemoryPinned
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemorySynthesis
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPinned
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisPinned
import LeanVmSecurity.Recursion.Guest.Translation.Program
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def prettyTerm : Term → String
  | .constant value => s!"C({value.limb 0 |>.toBitVec.toNat},{value.limb 1 |>.toBitVec.toNat},{value.limb 2 |>.toBitVec.toNat})"
  | .local offset => s!"L({offset.toBitVec.toNat})"
  | .frame offset => s!"F({offset.toBitVec.toNat})"
  | .load pointer offset => s!"load({prettyTerm pointer},{offset.toBitVec.toNat})"
  | .add a b => s!"({prettyTerm a}+{prettyTerm b})"
  | .mul a b => s!"({prettyTerm a}*{prettyTerm b})"
  | .pow a n => s!"pow({prettyTerm a},{n})"
  | .limb a i => s!"limb({prettyTerm a},{i.val})"
  | .roots a start count => s!"roots({prettyTerm a},{start},{count})"

def inspectBody (premises : List Equation) : Nat → FrameMap → List Stmt → List Synthesis.Hint → String
  | 0, _, _, _ => "fuel"
  | fuel + 1, map, statements, hints => Id.run do
    match statements with
    | .return_ _ es :: _ =>
      if (es.mapM (map.encode Pinned.source)).isSome then return "return-evidence" else return "return-expression"
    | .if_ _ eq a b yes no _ :: rest =>
      match map.integer Pinned.source a, map.integer Pinned.source b with
      | some x, some y => return inspectBody premises fuel map ((if (x == y) == eq then yes else no) ++ rest) hints
      | _, _ => return "runtime branch"
    | .unroll _ name lo hi inner :: rest =>
      match map.integer Pinned.source lo, map.integer Pinned.source hi with
      | some l, some h => return inspectBody premises fuel map (unrollBody name inner l (h-l) ++ rest) hints
      | _, _ => return "unroll bound"
    | stmt@(.assertLt ..) :: rest =>
      match MemorySynthesis.exponentRange Pinned.source premises map stmt, hints with
      | some _, _ :: hints => return inspectBody premises fuel map rest hints
      | _, _ => return "range-evidence: " ++ reprStr stmt
    | stmt :: rest =>
      if let .let_ 3102 _ expression := stmt then
        if let some (.scalar source) := map.encode Pinned.source expression then
          dbg_trace "source={prettyTerm source}"
        if let some hint := hints.head? then
          for destination in hint.bindings do
            if let .scalar target := destination.location.term then
              dbg_trace "target={prettyTerm target}"
      match hints with
      | [] => return "missing hints"
      | hint :: hints =>
        match Synthesis.clause Pinned.source premises map stmt hint with
        | none =>
          let details := match stmt with
            | .assertEq _ a b => Id.run do
              let some (.scalar left) := map.encode Pinned.source a | return "left"
              let some (.scalar right) := map.encode Pinned.source b | return "right"
              let normal := fun term => match Derive.normalize premises (Derive.defined premises) [] 8 [] term with
                | some (term, _) => prettyTerm term | none => "NONE"
              return s!"left={prettyTerm left} right={prettyTerm right} normalized left={normal left} right={normal right}"
            | .store _ base index expression => Id.run do
              let some target := encodeStore Pinned.source map base index | return "target failed"
              let some (.scalar source) := map.encode Pinned.source expression | return "source failed"
              let normal := fun term => match Derive.normalize premises (Derive.defined premises) [] 8 [] term with
                | some (term, _) => prettyTerm term | none => "NONE"
              let directed := match Derive.normalize premises (Derive.defined premises) [source] 8 [] target with
                | none => "NONE"
                | some (term, proof) => let endpoints := match proof.check premises with
                    | some eq => s!"{prettyTerm eq.left} = {prettyTerm eq.right}"
                    | none => "NONE"
                  s!"{prettyTerm term} endpoints={endpoints} checked={checkTermEq premises target source proof}"
              return s!"target={prettyTerm target} source={prettyTerm source}\nnormalized target={normal target} source={normal source}\ndirected={directed}"
            | .let_ _ _ expression => Id.run do
              let [destination] := hint.bindings | return "destinations"
              let some source := map.encode Pinned.source expression | return "expression"
              let .scalar target := destination.location.term | return "target-buffer"
              let .scalar source := source | return "source-buffer"
              let normal := fun term => match Derive.normalize premises (Derive.defined premises) [] 8 [] term with
                | some (term, _) => prettyTerm term | none => "NONE"
              let index := Derive.searchIndex premises (Derive.defined premises)
              let rec showEdges (depth : Nat) (term : Term) : String := match depth with
                | 0 => prettyTerm term
                | n+1 => prettyTerm term ++ " -> [" ++ String.intercalate "; " ((index.paths.getD term []).map fun (t,_) => showEdges n t) ++ "]"
              let aligned := match Derive.align index premises.length 8 source target with
                | none => "NONE"
                | some proof => match proof.check premises with
                  | none => "INVALID"
                  | some eq => s!"{prettyTerm eq.left} = {prettyTerm eq.right}"
              return s!"aligned={aligned}\ntarget={showEdges 2 target} source={prettyTerm source}\noperands={String.intercalate "; " ((Derive.subterms source).map (showEdges 2))}\nnormalized target={normal target} source={normal source}"
            | _ => ""
          return reprStr stmt ++ "\n" ++ details
        | some clause => match checkFrameStep Pinned.source map premises stmt clause with
          | none => return "rejected clause: " ++ reprStr stmt
          | some next => return inspectBody premises fuel next rest hints
    | [] => return "fallthrough"
def inspectLoop (index : Nat) : IO Unit := do
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
  let some helper := CompilerData.functions[index]? | throw (IO.userError "helper")
  let some occurrence := LoopHints.candidates.lookup index | throw (IO.userError "source")
  let some ob := LoopPinned.obligation occurrence.outer helper occurrence.statement | throw (IO.userError "obligation")
  let code := ((raw.extract helper.entry (helper.entry + helper.size - 2)).toList).map LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction.instruction
  let facts := extendFacts helper.entry code ob.equations []
  let some (.jump condition destination frame) := raw[helper.entry + helper.size - 2]? | throw (IO.userError "jump")
  let some (.jump returned 0 1) := raw[helper.entry + helper.size - 1]? | throw (IO.userError "return")
  let jump := Instr.jump (gpow condition) (gpow destination) (gpow frame)
  let facts := (facts.1 ++ instructionReadEquations jump, facts.2 ++ instructionBaseFacts jump)
  let pointer := Term.local (gpow frame)
  for (name,a,b) in [("comparison", Term.local (gpow condition), Term.add LoopTail.advanced ob.stop),
      ("destination", .local (gpow destination), .constant (ofK (gpow helper.entry))),
      ("return", .local (gpow returned), .constant 1),
      ("pc", .load pointer 1, .local 1), ("fp", .load pointer g, .local g),
      ("counter", .load pointer (gpow 2), LoopTail.advanced),
      ("stop", ob.stop.inFrame pointer, ob.stop)] do
    IO.println s!"{name}: {(Derive.equality facts.1 a b).isSome}"
  for (eq,i) in ob.equations.zipIdx do
    IO.println s!"invariant {i}: {(Derive.equality facts.1 (eq.left.inFrame pointer) (eq.right.inFrame pointer)).isSome}"
    for term in [eq.left.inFrame pointer, eq.right.inFrame pointer] do
      match Derive.normalize facts.1 (Derive.defined facts.1) [] (facts.1.length+1) [] term with
      | some normalized => IO.println s!"  {prettyTerm term} -> {prettyTerm normalized.1}, checked={checkTermEq facts.1 term normalized.1 normalized.2}"
      | none => IO.println s!"  {prettyTerm term} -> NONE"
  IO.println s!"captures {(LoopSynthesis.captures facts.1 (Derive.searchIndex facts.1 (Derive.defined facts.1)) facts.2 pointer 3 helper.source.params.tail).isSome}"
  IO.println s!"tail {(LoopSynthesis.tail raw helper ob.stop ob.equations []).isSome}"
  if let some tail := LoopSynthesis.tail raw helper ob.stop ob.equations [] then
    IO.println s!"checked-tail {(LoopTail.check raw helper ob.counter ob.stop ob.equations [] tail).isSome}"
    let closed := addressClosure (tail.facts helper.entry ob.equations []).1
    if let some (body, _, _) := LoopSynthesis.body Pinned.source closed 10000 (LoopState.sourceMap occurrence.outer ob.counter) ob.body occurrence.hints then
      IO.println s!"checked-body {(Fallthrough.check Pinned.source closed (LoopState.sourceMap occurrence.outer ob.counter) ob.body body).isSome}"
    else IO.println ("closed-body-failed: " ++ inspectBody closed 10000 (LoopState.sourceMap occurrence.outer ob.counter) ob.body occurrence.hints)
  IO.println s!"body {(LoopSynthesis.body Pinned.source facts.1 100 (LoopState.sourceMap occurrence.outer ob.counter) ob.body occurrence.hints).isSome}"
  IO.println (inspectBody facts.1 100 (LoopState.sourceMap occurrence.outer ob.counter) ob.body occurrence.hints)

def inspectContext (facts : List Equation) (map : FrameMap) (stmt : Stmt) (hints : List Synthesis.Hint) : IO (FrameMap × List Synthesis.Hint) := do
  let .let_ line _ expression := stmt | throw (IO.userError "context-stmt")
  let some (context, name, args) := LoopSynthesis.context expression | throw (IO.userError "context")
  let some f := Pinned.source.function name | throw (IO.userError "context-function")
  let some parameters := Synthesis.inlineParameters Pinned.source facts map f.params args | throw (IO.userError "context-params")
  let some formal := checkInlineParameters Pinned.source map facts f.params args parameters | throw (IO.userError "context-formal")
  let some specialized := map.specialize Pinned.source f.params args f.body | throw (IO.userError "context-specialize")
  let some (callee, [.scalar actual], remaining) := Synthesis.body Pinned.source facts 10000 formal specialized hints | throw (IO.userError "context-callee")
  let hint :: remaining := remaining | throw (IO.userError "context-hint")
  IO.println s!"context line={line} hint={hint.line}"
  let [target] := hint.bindings | throw (IO.userError "context-target")
  let some scalar := context.encode Pinned.source map actual expression | throw (IO.userError "context-encode")
  let .scalar targetTerm := target.location.term | throw (IO.userError "context-targetterm")
  IO.println s!"source={prettyTerm scalar} target={prettyTerm targetTerm}"
  let some proof := Synthesis.binding facts (.scalar scalar) target.location.term | throw (IO.userError "context-binding")
  let some next := checkContextInline Pinned.source facts map context parameters callee target proof stmt | throw (IO.userError "context-check")
  IO.println "context accepted"
  return (next, remaining)

def traceDependencies (state : ContractRegistry.State) : SourceTrace.Certificate → List Nat
  | .done | .finish _ | .edge .. => []
  | .consume _ rest | .demand _ rest | .observe _ rest | .closure rest | .imageClosure rest | .fixedRead _ rest | .step _ rest | .exponentRange _ rest
  | .counterHash _ _ rest | .paths _ _ rest | .childDigest _ rest | .duplex _ _ rest | .fullDuplex _ _ rest | .wholeSponge _ _ rest | .hash64 _ _ _ rest | .hashShort _ _ _ rest | .hashTail _ _ _ rest | .emptySponge _ _ _ rest
  | .membership _ rest | .branch rest | .unroll rest | .baseTransport _ rest => traceDependencies state rest
  | .openingBounds _ leading rest => traceDependencies state leading ++ traceDependencies state rest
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

public def main (args : List String) : IO Unit := do
  if args == ["main"] then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let state := availableState raw
    let some main := Pinned.source.function "main" | throw (IO.userError "main")
    let .return_ _ [] :: reversed := main.body.reverse | throw (IO.userError "return")
    let statements := reversed.reverse
    let some home := CompilerData.functions[0]? | throw (IO.userError "home")
    let some hints := FlowHints.candidates.lookup 0 | throw (IO.userError "hints")
    IO.println "MAIN constructing"
    (← IO.getStdout).flush
    let some (certificate, result) := SourceTraceSynthesis.body Pinned.source raw state.functions state.loops home.entry
      (home.entry + home.size - 1) (SourceTraceSynthesis.workBudget home.size) 0 [] ProgramValidation.initialFacts [] statements hints
      | IO.println "MAIN failed"; return
    IO.println s!"MAIN constructed stop={result.stop} finalMap={result.finalMap.isSome}"
    (← IO.getStdout).flush
    IO.println s!"MAIN checked={(SourceTrace.check Pinned.source raw state.functions state.loops 0 [] ProgramValidation.initialFacts [] statements certificate).isSome}"
    if let some map := result.finalMap then
      for name in ["meta", "fs_seed", "lx_table", "lean_sphincs_table", "cover", "da_digests",
          "child_pi", "child_fresh", "child_carried", "defer_stmt"] do
        IO.println s!"MAIN binding {name}={reprStr (map.lookup name)}"
    return
  if args == ["retrospective"] then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let state := availableState raw
    let some helper := CompilerData.functions[11]? | throw (IO.userError "helper")
    let some (_,name,constants) := ContractHints.candidates.find? (fun hint => hint.1 == 11) | throw (IO.userError "hint")
    let some home := ContractConstruction.contract Pinned.source helper name constants | throw (IO.userError "home")
    let some hints := FlowHints.candidates.lookup 11 | throw (IO.userError "hints")
    let some (.node _ begin _ _ _) := hints.find? (fun (.node line _ _ _ _) => line == 2214) | throw (IO.userError "stop")
    let statements := (home.home.source.body.takeWhile (fun statement => match statement with | .match_ 2214 .. => false | _ => true)).map (RegistryPinned.rankObservation 16)
    let observations := hints.takeWhile (fun (.node line _ _ _ _) => line != 2214)
    IO.println s!"OBSERVING stop={home.home.entry+begin} statements={statements.length}"
    (← IO.getStdout).flush
    let some (observation,observed) := SourceTraceSynthesis.body Pinned.source raw state.functions state.loops home.home.entry
      (home.home.entry+begin) (home.home.size+10000) home.home.entry home.map home.equations [] statements observations | throw (IO.userError "observation")
    IO.println s!"OBSERVED facts={observed.equations.length} checked={(SourceTrace.check Pinned.source raw state.functions state.loops home.home.entry home.map home.equations [] statements observation).isSome}"
    (← IO.getStdout).flush
    for (equation,i) in home.postconditions.zipIdx do
      IO.println s!"EXPORT {i} {(PreconditionSynthesis.established observed.equations equation).isSome}"
      (← IO.getStdout).flush
    let original := ContractConstruction.sourceCertificate Pinned.source raw state.functions state.loops home (home.equations ++ home.postconditions) hints
    IO.println s!"ORIGINAL {original.isSome}"
    return
  if args.head? == some "query-symbolic" then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let some index := args[1]?.bind String.toNat? | throw (IO.userError "index")
    let counter := (args[2]?.bind String.toNat?).getD 0
    let functions := ContractHints.candidates.filterMap fun (i, name, constants) => do
      ContractConstruction.contract Pinned.source (← CompilerData.functions[i]?) name constants
    let some helper := CompilerData.functions[index]? | throw (IO.userError "helper")
    let some occurrence := LoopHints.candidates.lookup index | throw (IO.userError "occurrence")
    let some selected := LoopPinned.obligation occurrence.outer helper occurrence.statement | throw (IO.userError "obligation")
    let some hints := LoopFlowHints.candidates.lookup index | throw (IO.userError "hints")
    let counts := QueryWindows.counts Pinned.source occurrence.outer
    IO.println s!"counts={counts} counter={counter}"
    (← IO.getStdout).flush
    let some count := counts.head? | throw (IO.userError "count")
    let some extra := QueryWindows.equations Pinned.source occurrence.outer count | throw (IO.userError "extra")
    let contract : LoopContract.Contract := ⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop,
      selected.equations ++ extra.map (Postconditions.inFrame (.local g)), [], selected.postconditions, .finite count, []⟩
    let before ← IO.monoNanosNow
    if args[3]? == some "stages" then
      let premises := SourceLoopCases.premisesAt (contract.equations ++ contract.cutpoint counter) counter
      let some (source, result) := SourceTraceSynthesis.body Pinned.source raw functions.toArray #[] helper.entry
        (helper.entry + helper.size - 2) (helper.size + 10000) helper.entry
        (LoopState.sourceMap contract.outer contract.counter) premises [] contract.body hints | throw (IO.userError "body")
      IO.println s!"body ns={(← IO.monoNanosNow) - before} facts={result.equations.length}"
      (← IO.getStdout).flush
      let some edge := SourceLoopSynthesis.tail raw helper result.stop contract.stop contract.equations [] result.equations result.bases |
        throw (IO.userError "tail")
      IO.println s!"tail ns={(← IO.monoNanosNow) - before}"
      (← IO.getStdout).flush
      let certificate : SourceLoopValidation.Certificate := ⟨edge, source, []⟩
      IO.println s!"check={(SourceLoopCases.checkCase Pinned.source raw functions.toArray #[] contract counter certificate).isSome} ns={(← IO.monoNanosNow) - before}"
      return
    let result := SourceLoopDomainSynthesis.candidate Pinned.source raw functions.toArray #[] contract count hints
    IO.println s!"accepted={result.isSome} ns={(← IO.monoNanosNow) - before}"
    return
  if args.head? == some "query-case" then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let some index := args[1]?.bind String.toNat? | throw (IO.userError "index")
    let counter := (args[2]?.bind String.toNat?).getD 0
    let functions := ContractHints.candidates.filterMap fun (i, name, constants) => do
      ContractConstruction.contract Pinned.source (← CompilerData.functions[i]?) name constants
    let some helper := CompilerData.functions[index]? | throw (IO.userError "helper")
    let some occurrence := LoopHints.candidates.lookup index | throw (IO.userError "occurrence")
    let some selected := LoopPinned.obligation occurrence.outer helper occurrence.statement | throw (IO.userError "obligation")
    let some hints := LoopFlowHints.candidates.lookup index | throw (IO.userError "hints")
    let counts := QueryWindows.counts Pinned.source occurrence.outer
    IO.println s!"counts={counts} counter={counter}"
    (← IO.getStdout).flush
    let some count := counts.head? | throw (IO.userError "count")
    let some extra := QueryWindows.equations Pinned.source occurrence.outer count | throw (IO.userError "extra")
    let contract : LoopContract.Contract := ⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop,
      selected.equations ++ extra.map (Postconditions.inFrame (.local g)), [], selected.postconditions, .finite count, []⟩
    let before ← IO.monoNanosNow
    if args[3]? == some "stages" then
      let premises := SourceLoopCases.premisesAt (contract.equations ++ contract.cutpoint counter) counter
      let some (source, result) := SourceTraceSynthesis.body Pinned.source raw functions.toArray #[] helper.entry
        (helper.entry + helper.size - 2) (helper.size + 10000) helper.entry
        (LoopState.sourceMap contract.outer contract.counter) premises [] contract.body hints | throw (IO.userError "body")
      IO.println s!"body ns={(← IO.monoNanosNow) - before} facts={result.equations.length}"
      (← IO.getStdout).flush
      let some edge := SourceLoopSynthesis.tail raw helper result.stop contract.stop contract.equations [] result.equations result.bases |
        throw (IO.userError "tail")
      IO.println s!"tail ns={(← IO.monoNanosNow) - before}"
      (← IO.getStdout).flush
      let certificate : SourceLoopValidation.Certificate := ⟨edge, source, []⟩
      IO.println s!"check={(SourceLoopCases.checkCase Pinned.source raw functions.toArray #[] contract counter certificate).isSome} ns={(← IO.monoNanosNow) - before}"
      return
    let result := SourceLoopCasesSynthesis.caseCandidate Pinned.source raw functions.toArray #[] contract counter hints
    IO.println s!"accepted={result.isSome} ns={(← IO.monoNanosNow) - before}"
    return
  if args.head? == some "decoder-posts" then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    for arg in args.tail do
      let some index := arg.toNat? | continue
      let some helper := CompilerData.functions[index]? | continue
      let some (_, name, constants) := ContractHints.candidates.find? (fun hint => hint.1 == index) | continue
      let some home := ContractConstruction.contract Pinned.source helper name constants | continue
      let some hints := FlowHints.candidates.lookup index | continue
      let some (_, result) := SourceSynthesis.body Pinned.source raw #[] #[] helper.entry (helper.entry+helper.size-1)
        (helper.size+10000) helper.entry home.map home.equations [] helper.source.body hints | IO.println "source failed"; continue
      IO.println s!"source passed posts={home.postconditions.length}"
      for (post,i) in home.postconditions.zipIdx do
        let accepted := PreconditionSynthesis.established result.equations post
        IO.println s!"post={i} accepted={accepted.isSome}"
        (← IO.getStdout).flush
        if accepted.isNone then
          let some (value, bound) := FiniteRoots.decode post.left | continue
          IO.println s!"value={prettyTerm value} bound={bound}"
          let normalized := Derive.normalize result.equations (Derive.defined result.equations) [] 32 [] value
          IO.println s!"normalized={normalized.map (fun x => prettyTerm x.1)}"
          if let some (target, _) := normalized then
            let search := Derive.searchIndex result.equations (Derive.defined result.equations)
            for (form, _) in search.originalPaths.getD target [] do
              IO.println s!"form={prettyTerm form} bound={(ExponentBoundSynthesis.candidate result.equations form bound).isSome}"
              if let .mul a b := form then
                IO.println s!"factors={(ExponentBoundSynthesis.candidate result.equations a bound).isSome},{(ExponentBoundSynthesis.candidate result.equations b bound).isSome}"
          let accessed := Term.load value 1
          IO.println s!"demanded read={(Derive.equality result.equations accessed accessed).isSome}"
          for (eq, n) in result.equations.zipIdx do
            if 285 ≤ n && n ≤ 305 then
              IO.println s!"near {n}: {prettyTerm eq.left} = {prettyTerm eq.right}"
          if let some (target, _) := normalized then
            let search := Derive.searchIndex result.equations (Derive.defined result.equations)
            IO.println s!"demand64={(ExponentBoundSynthesis.demanded result.equations search [64] target).isSome}"
            let related := Derive.subterms target
            for (eq, n) in result.equations.zipIdx do
              if related.any (fun t => (Derive.subterms eq.left ++ Derive.subterms eq.right).contains t) then
                IO.println s!"equation {n}: {prettyTerm eq.left} = {prettyTerm eq.right}"
          if i > 3 then break
    return
  if args.head? == some "decode-cases" then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let functions := ContractHints.candidates.filterMap fun (index, name, constants) => do
      ContractConstruction.contract Pinned.source (← CompilerData.functions[index]?) name constants
    for arg in args.tail do
      let some index := arg.toNat? | continue
      let some helper := CompilerData.functions[index]? | continue
      let some occurrence := LoopHints.candidates.lookup index | continue
      let some selected := LoopPinned.obligation occurrence.outer helper occurrence.statement | continue
      let some hints := LoopFlowHints.candidates.lookup index | continue
      let .for_ _ _ _ (.runtime (.genPow exponent)) _ := occurrence.statement | continue
      let some count := occurrence.outer.integer Pinned.source exponent | IO.println "count failed"; continue
      IO.println s!"count={count}"
      let some prefixes := (List.range (count + 1)).mapM (QueryWindows.decodedPrefix Pinned.source occurrence.outer) | IO.println "prefix failed"; continue
      let contract : LoopContract.Contract := ⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop,
        selected.equations, [], prefixes[count]!, .finite count,
        prefixes.map (List.map (Postconditions.inFrame (.local g)))⟩
      for i in (List.range count).take 2 do
        IO.println s!"case={i} prefix={(contract.cutpoint i).length}"
        (← IO.getStdout).flush
        let facts := SourceLoopCases.premisesAt (contract.equations ++ contract.cutpoint i) i
        let some (_, result) := SourceTraceSynthesis.body Pinned.source raw functions.toArray #[] helper.entry
          (helper.entry + helper.size - 2) (helper.size + 10000) helper.entry
          (LoopState.sourceMap contract.outer contract.counter) facts [] contract.body hints | IO.println "body failed"; continue
        IO.println "body constructed"
        let invariants := contract.equations ++ contract.cutpoint (i+1)
        let edge := SourceLoopSynthesis.tail raw helper result.stop contract.stop invariants [] result.equations result.bases
        IO.println s!"edge={edge.isSome}"
        if edge.isNone then
          let some (.jump c d f) := raw[helper.entry + helper.size - 2]? | continue
          let pointer := Term.local (gpow f)
          let established := (extendFacts result.stop ((raw.extract result.stop (helper.entry+helper.size-2)).toList.map (·.instruction)) result.equations result.bases).1 ++ instructionReadEquations (.jump (gpow c) (gpow d) (gpow f))
          for (equation,j) in invariants.zipIdx do
            if (Derive.equality established (equation.left.inFrame pointer) (equation.right.inFrame pointer)).isNone then
              let left := (FiniteRoots.decode equation.left).map (·.1) |>.getD equation.left
              IO.println s!"invariant failed {j} {prettyTerm left}"
        IO.println s!"complete={(SourceLoopCasesSynthesis.caseCandidate Pinned.source raw functions.toArray #[] contract i hints).isSome}"
    return
  if args == ["checked-registry"] then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let mut state : ContractRegistry.State := ⟨#[], #[]⟩
    for index in RegistryPinned.checkedIndices do
      IO.println s!"CHECKED checking {index}"
      (← IO.getStdout).flush
      let some next := RegistryPinned.step raw state index | throw (IO.userError s!"CHECKED failed {index}")
      state := next
    IO.println "CHECKED all accepted"
    return
  if args.head? == some "extend-registry" then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let some initial := RegistryPinned.check raw ⟨#[], #[]⟩ RegistryPinned.checkedIndices | throw (IO.userError "checked")
    let mut state := initial
    let mut remaining := (List.range CompilerData.functions.size).filter (fun i => !RegistryPinned.checkedIndices.contains i)
    let mut accepted : List Nat := []
    for pass in List.range 4 do
      let mut failed : List Nat := []
      for i in remaining do
        let some helper := CompilerData.functions[i]? | continue
        IO.println s!"EXTEND checking {pass} {i} {helper.source.name}"
        (← IO.getStdout).flush
        if let some next := RegistryPinned.step raw state i then
          state := next
          accepted := accepted ++ [i]
          IO.println s!"EXTEND accepted {i} ({accepted.length})"
          (← IO.getStdout).flush
        else failed := failed ++ [i]
      if remaining.length == failed.length then break
      remaining := failed
    IO.println s!"EXTEND accepted indices {accepted}"
    IO.println s!"EXTEND failed indices {remaining}"
    return
  if args.head? == some "dependencies" then
    let stdout ← IO.getStdout
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let state := availableState raw
    for index in List.range CompilerData.functions.size do
      if !args.tail.isEmpty && !args.tail.contains (toString index) then continue
      let some helper := CompilerData.functions[index]? | continue
      if args.tail.isEmpty && RegistryPinned.checkedIndices.contains index then continue
      if args.tail.isEmpty && helper.size > 4000 then continue
      IO.println s!"DEPEND checking {index} {helper.source.name}"
      stdout.flush
      let some entry := RegistryPinned.candidate raw state index | IO.println s!"DEPEND failed {index}"; continue
      if (ContractRegistry.checkEntry Pinned.source raw state entry).isNone then
        IO.println s!"DEPEND rejected {index}"
        if let .function item := entry then
          IO.println s!"META {item.contract.home.check item.contract.home.entry}"
          if let .source certificate := item.evidence then
            let home := item.contract
            let diagnostic := GuestCheckDiagnostics.check Pinned.source raw state.functions state.loops home.home.entry
              home.map home.equations [] home.home.source.body certificate.source
            IO.println s!"SOURCE {diagnostic.isSome}"
            if let some result := diagnostic then
              IO.println s!"RESULT {result.stop} expected={home.home.entry + home.home.size - 1} finalMap={result.finalMap.isSome}"
              IO.println s!"RETURN {Range.checkReturn raw home.home certificate.condition} ONE={checkTermEq result.equations (.local (gpow certificate.condition)) (.constant 1) certificate.conditionProof}"
              IO.println s!"TRANSFERS {checkTransfers result.equations home.home.source.returns result.terms (Range.results (2 + home.home.argumentCells) home.home.source.returns) certificate.transfers}"
              IO.println s!"POSTS {Postconditions.check result.equations home.postconditions certificate.postconditions}"
        continue
      let dependencies := match entry with
        | .bounded entries => entries.flatMap fun (item : LoopContract.Contract × SourceLoopDomain.Certificate) => traceDependencies state item.2.iteration.body
        | .loop _ certificate => traceDependencies state certificate.body
        | .loopCases _ certificate => (List.range certificate.bound).flatMap fun i => traceDependencies state (certificate.cases i).body
        | .cases entries => entries.flatMap fun (item : LoopContract.Contract × SourceLoopCases.Certificate) =>
            let certificate := item.2

            (List.range certificate.bound).flatMap fun i => traceDependencies state (certificate.cases i).body
        | .functions entries => entries.flatMap fun (item : ContractTable.Entry) => match item.evidence with
          | .source certificate => traceDependencies state certificate.source
          | .retrospective certificate => traceDependencies state certificate.observation ++ traceDependencies state certificate.original.source
          | _ => []
        | .function entry => match entry.evidence with
          | .source certificate => traceDependencies state certificate.source
          | .retrospective certificate => traceDependencies state certificate.observation ++ traceDependencies state certificate.original.source
          | _ => []
      IO.println s!"DEPEND accepted {index} {dependencies.eraseDups}"
      stdout.flush
    return
  if args.head? == some "available" then
    let stdout ← IO.getStdout
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let functions := ContractHints.candidates.filterMap fun (index, name, constants) => do
      ContractConstruction.contract Pinned.source (← CompilerData.functions[index]?) name constants
    let loops := LoopHints.candidates.entries.filterMap fun record => do
      let occurrence ← LoopHints.candidates.lookup record.index
      let helper ← CompilerData.functions[record.index]?
      let selected ← LoopPinned.obligation occurrence.outer helper occurrence.statement
      pure (⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop, selected.equations, [], selected.postconditions, .all, []⟩ : LoopContract.Contract)
    let state : ContractRegistry.State := ⟨functions.toArray, loops.toArray⟩
    for index in List.range CompilerData.functions.size do
      if !args.tail.isEmpty && !args.tail.contains (toString index) then continue
      let some helper := CompilerData.functions[index]? | continue
      IO.println s!"AVAILABLE checking {index} {helper.source.name}"
      stdout.flush
      IO.println s!"AVAILABLE {index} {(RegistryPinned.step raw state index).isSome}"
      stdout.flush
    return
  if args.head? == some "registry-single" then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    for value in args.tail do
      let some index := value.toNat? | continue
      let some helper := CompilerData.functions[index]? | continue
      IO.println s!"SINGLE checking {index} {helper.source.name}"
      (← IO.getStdout).flush
      IO.println s!"SINGLE accepted {index}: {(RegistryPinned.step raw ⟨#[], #[]⟩ index).isSome}"
    return
  if args.head? == some "registry" then
    let stdout ← IO.getStdout
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let mut state : ContractRegistry.State := ⟨#[], #[]⟩
    let ordered := if args.tail.isEmpty then List.range CompilerData.functions.size else args.tail.filterMap String.toNat?
    let mut remaining := ordered.filter fun index =>
      ContractHints.candidates.any (fun hint => hint.1 == index) || LoopHints.candidates.entries.any (fun hint => hint.index == index)
    let mut accepted : List Nat := []
    for pass in List.range 12 do
      let mut failed : List Nat := []
      for index in remaining do
        let some helper := CompilerData.functions[index]? | continue
        IO.println s!"REGISTRY checking {pass} {index} {helper.source.name}"
        stdout.flush
        if let some next := RegistryPinned.step raw state index then
          state := next
          accepted := accepted ++ [index]
          IO.println s!"REGISTRY accepted {index} ({accepted.length})"
          stdout.flush
        else failed := failed ++ [index]
      if failed.length == remaining.length then break
      remaining := failed
    IO.println s!"REGISTRY accepted indices {accepted}"
    IO.println s!"REGISTRY failed indices {remaining}"
    return
  if args.head? == some "trace-loops" then
    let stdout ← IO.getStdout
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    for record in LoopHints.candidates.entries do
      let index := record.index
      let some occurrence := LoopHints.candidates.lookup index | continue
      if !args.tail.isEmpty && !args.tail.contains (toString index) then continue
      if LoopPinned.checkedIndices.contains index then continue
      let some helper := CompilerData.functions[index]? | continue
      if args.tail.isEmpty && helper.size > 500 then continue
      let some hints := LoopFlowHints.candidates.lookup index | continue
      let some ob := LoopPinned.obligation occurrence.outer helper occurrence.statement | continue
      IO.println s!"TRACELOOP checking {index} {helper.source.name}"
      stdout.flush
      let constructed := SourceTraceSynthesis.body Pinned.source raw #[] #[] helper.entry (helper.entry + helper.size - 2)
        (helper.size + 10000) helper.entry (LoopState.sourceMap occurrence.outer ob.counter) ob.equations [] ob.body hints
      let some (source, result) := constructed | IO.println s!"TRACELOOP {index} body failed"; continue
      IO.println s!"TRACELOOP {index} constructed"
      stdout.flush
      let checked := SourceTrace.check Pinned.source raw #[] #[] helper.entry (LoopState.sourceMap occurrence.outer ob.counter)
        ob.equations [] ob.body source
      IO.println s!"TRACELOOP {index} source {checked.isSome}"
      stdout.flush
      let edge := SourceLoopSynthesis.tail raw helper result.stop ob.stop ob.equations [] result.equations result.bases
      let some edge := edge | IO.println s!"TRACELOOP {index} edge failed"; continue
      IO.println s!"TRACELOOP {index} {(SourceLoopValidation.check Pinned.source raw #[] #[] helper occurrence.outer ob.counter ob.body
        ob.stop ob.equations [] ob.postconditions ⟨edge, source, []⟩).isSome}"
      stdout.flush
    return
  if args.head? == some "contracts" then
    let stdout ← IO.getStdout
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let mut contracts : Array ContractCalls.Contract := #[]
    for (index, name, constants) in ContractHints.candidates do
      if !([1, 2, 3, 4, 39].contains index) then continue
      let some f := CompilerData.functions[index]? | continue
      let some home := ContractConstruction.contract Pinned.source f name constants | continue
      let entry := if index == 1 then do
        let occurrences ← FlowHints.candidates.lookup index
        ContractConstruction.sourceEntry Pinned.source raw contracts #[] home occurrences
      else do
        let hints ← SynthesisHints.candidates.lookup index
        if index == 4 then ContractConstruction.memoryEntry Pinned.source raw home hints
        else ContractConstruction.staticEntry Pinned.source raw home hints
      let some entry := entry | IO.println s!"SEED {index} generation failed"; continue
      if !ContractTable.checkEntry Pinned.source raw contracts #[] entry then
        IO.println s!"SEED {index} rejected"
        continue
      contracts := contracts.push entry.contract
      IO.println s!"SEED {index} accepted ({contracts.size})"
      stdout.flush
    for (index, _) in FlowHints.candidates.entries do
      let some occurrences := FlowHints.candidates.lookup index | continue
      if !args.tail.isEmpty && !args.tail.contains (toString index) then continue
      if SynthesisPinned.checkedIndices.contains index || FlowPinned.checkedIndices.contains index then continue
      let some f := CompilerData.functions[index]? | continue
      if args.tail.isEmpty && f.size > 500 then continue
      IO.println s!"CALL checking {index} {f.source.name}"
      stdout.flush
      let entry := do
        let (_, name, constants) ← ContractHints.candidates.find? (fun hint => hint.1 == index)
        let home ← ContractConstruction.contract Pinned.source f name constants
        ContractConstruction.sourceEntry Pinned.source raw contracts #[] home occurrences
      let some entry := entry | IO.println s!"CALL {index} generation failed"; continue
      let accepted := ContractTable.checkEntry Pinned.source raw contracts #[] entry
      IO.println s!"CALL {index} {accepted}"
      if accepted then contracts := contracts.push entry.contract
      stdout.flush
    return
  if args.head? == some "source-flow" then
    let stdout ← IO.getStdout
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    for (i, _) in FlowHints.candidates.entries do
      let some occurrences := FlowHints.candidates.lookup i | continue
      if !args.tail.isEmpty && !args.tail.contains (toString i) then continue
      IO.println s!"FLOW checking {i}"
      stdout.flush
      let some f := CompilerData.functions[i]? | continue
      IO.println s!"FLOW {i} {(SourceSynthesis.candidate Pinned.source raw f #[] #[] occurrences).isSome}"
      stdout.flush
    return
  if args == ["summary"] then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    for (name, check) in [("compiler", fun _ : Unit => CompilerPinned.diagnostics raw),
        ("range", fun _ : Unit => RangePinned.accepted raw),
        ("synthesis", fun _ : Unit => SynthesisPinned.accepted raw),
        ("loops", fun _ : Unit => LoopPinned.accepted raw),
        ("memory", fun _ : Unit => MemoryPinned.accepted raw),
        ("flow", fun _ : Unit => FlowPinned.accepted raw),
        ("source-loops", fun _ : Unit => SourceLoopPinned.accepted raw)] do
      IO.println s!"checking {name}"
      (← IO.getStdout).flush
      let before ← IO.monoMsNow
      IO.println s!"{name} {check ()}"
      let after ← IO.monoMsNow
      IO.println s!"{name} ms={after-before}"
      (← IO.getStdout).flush
    return
  if args == ["canonical"] then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    IO.println (FlowPinned.candidate raw 1).isSome
    return
  if args == ["ring-map"] then
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let helper := CompilerData.function269
    let some occurrence := LoopHints.candidates.lookup 269 | throw (IO.userError "occurrence")
    let some ob := LoopPinned.obligation occurrence.outer helper occurrence.statement | throw (IO.userError "ob")
    let some edge := LoopSynthesis.tail raw helper ob.stop ob.equations [] | throw (IO.userError "tail")
    let facts := addressClosure (edge.facts helper.entry ob.equations []).1
    let some stmt := ob.body.head? | throw (IO.userError "body")
    let some hint := occurrence.hints.head? | throw (IO.userError "hint")
    let map := LoopState.sourceMap occurrence.outer ob.counter
    let some clause := Synthesis.clause Pinned.source facts map stmt hint | throw (IO.userError "rows")
    let some map := checkFrameStep Pinned.source map facts stmt clause | throw (IO.userError "map")
    let some (Stmt.let_ _ _ (Expr.call name arguments)) := ob.body[1]? | throw (IO.userError "call")
    let some f := Pinned.source.function name | throw (IO.userError "source")
    IO.println "parameters"
    (← IO.getStdout).flush
    let some parameters := Synthesis.inlineParameters Pinned.source facts map f.params arguments | throw (IO.userError "parameters")
    IO.println "formal"
    (← IO.getStdout).flush
    let some formal := checkInlineParameters Pinned.source map facts f.params arguments parameters | throw (IO.userError "formal")
    let some specialized := map.specialize Pinned.source f.params arguments f.body | throw (IO.userError "specialize")
    IO.println "inspect"
    (← IO.getStdout).flush
    IO.println (inspectBody facts 1000 formal specialized occurrence.hints.tail)
    IO.println "synthesize"
    (← IO.getStdout).flush
    let some (callee, actual, remaining) := Synthesis.body Pinned.source facts 1000 formal specialized occurrence.hints.tail | throw (IO.userError "callee")
    IO.println s!"remaining line {remaining.head?.map (·.line)}, returned count {actual.length}"
    for a in actual do
      if let .scalar t := a then IO.println s!"returned {prettyTerm t}"
    for b in remaining.head?.toList.flatMap (·.bindings) do
      if let .scalar t := b.location.term then IO.println s!"target {prettyTerm t}"
    IO.println s!"invocation {(checkInlineInvocation Pinned.source facts map name arguments parameters callee).isSome}"
    let some hint := remaining.head? | throw (IO.userError "hint")
    let some proofs := (actual.zip hint.bindings).mapM (fun (a,b) => Synthesis.binding facts a b.location.term) | throw (IO.userError "binding")
    let some next := checkInlineResults facts map ["chunk"] actual hint.bindings proofs | throw (IO.userError "results")
    IO.println s!"rest {(LoopSynthesis.body Pinned.source facts 1000 next (ob.body.drop 2) remaining.tail).isSome}"
    IO.println (inspectBody facts 1000 next (ob.body.drop 2) remaining.tail)
    let some (Stmt.unroll _ counter lo hi inner) := ob.body[2]? | throw (IO.userError "unroll")
    let some l := next.integer Pinned.source lo | throw (IO.userError "lo")
    let some h := next.integer Pinned.source hi | throw (IO.userError "hi")
    let mut current := next
    let mut hints := remaining.tail
    for stmt in unrollBody counter inner l (h-l) do
      let (next, remaining) ← inspectContext facts current stmt hints
      current := next
      hints := remaining
    IO.println s!"final rest {(LoopSynthesis.body Pinned.source facts 1000 current (ob.body.drop 3) hints).isSome}"
    return
  if args == ["audit"] then
    let stdout ← IO.getStdout
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    for i in SynthesisPinned.checkedIndices do
      IO.println s!"STATIC checking {i}"
      stdout.flush
      IO.println s!"STATIC {i} {SynthesisPinned.check raw i}"
      stdout.flush
    for i in LoopPinned.checkedIndices do
      IO.println s!"LOOP checking {i}"
      stdout.flush
      IO.println s!"LOOP {i} {LoopPinned.check raw i}"
      stdout.flush
    return
  if args.head? == some "memory-detail" then
    let some index := args[1]?.bind String.toNat? | throw (IO.userError "index")
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    let some f := CompilerData.functions[index]? | throw (IO.userError "function")
    let some hints := SynthesisHints.candidates.lookup index | throw (IO.userError "hints")
    let some map := Range.parameters 2 f.source.params | throw (IO.userError "params")
    let facts := addressClosure ((Range.linearCode raw f).filterMap instructionEquation)
    IO.println (inspectBody facts (hints.length+f.size+1) map f.source.body hints)
    let result := Synthesis.body Pinned.source facts (hints.length+f.size+1) map f.source.body hints
    IO.println s!"body {result.isSome}"
    if let some (certificate, actual, _) := result then
      IO.println s!"checked-body {(checkStaticBody Pinned.source facts map f.source.body certificate).isSome}"
      IO.println s!"transfers {(Synthesis.transfers facts f.source.returns actual (Range.results (2+f.argumentCells) f.source.returns)).isSome}"
      for term in actual do
        if let .scalar scalar := term then IO.println s!"returned {prettyTerm scalar}"
    if let some (.jump condition 0 1) := raw[f.entry+f.size-1]? then
      IO.println s!"condition {(Derive.equality facts (.local (gpow condition)) (.constant 1)).isSome}"
    IO.println s!"candidate {(Synthesis.candidate Pinned.source raw f hints).isSome}"
    return
  if args.head? == some "memory" then
    let stdout ← IO.getStdout
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    for (i,hints) in SynthesisHints.candidates do
      if !args.tail.isEmpty && !args.tail.contains (toString i) then continue
      IO.println s!"MEMORY checking {i}"
      stdout.flush
      let some helper := CompilerData.functions[i]? | continue
      IO.println s!"MEMORY {i} {(MemorySynthesis.range Pinned.source raw helper hints).isSome}"
    return
  if args == ["loops"] then return ← inspectLoop 34
  if args.head? == some "loop-detail" then
    let some index := args[1]?.bind String.toNat? | throw (IO.userError "index")
    return ← inspectLoop index
  if args.head? == some "finite-loops" then
    let stdout ← IO.getStdout
    let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
    for record in LoopHints.candidates.entries do
      let some occurrence := LoopHints.candidates.lookup record.index | continue
      if !args.tail.isEmpty && !args.tail.contains (toString occurrence.index) then continue
      IO.println s!"LOOP checking {occurrence.index}"
      stdout.flush
      IO.println s!"LOOP {occurrence.index} {(LoopPinned.candidate raw occurrence).isSome}"
    return
  let stdout ← IO.getStdout
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
  for (i,hints) in SynthesisHints.candidates do
    if !args.isEmpty && !args.contains (toString i) then continue
    if SynthesisPinned.checkedIndices.contains i then continue
    IO.println s!"checking {i}"
    stdout.flush
    let some f := CompilerData.functions[i]? | continue
    let some map := Range.parameters 2 f.source.params | continue
    let code := Range.linearCode raw f
    let facts := addressClosure (code.filterMap instructionEquation)
    if (Synthesis.range Pinned.source raw f hints).isSome then
      IO.println s!"ACCEPTED {i}"
    IO.println s!"{i} {f.source.name}: {inspectBody facts (hints.length+f.size+1) map f.source.body hints}"

