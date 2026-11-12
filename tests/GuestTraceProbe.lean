/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservationSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BoundedReadSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramValidation

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTrace
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowOccurrence
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemorySynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangeArgumentSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopEntrySynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FullDuplexSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Hash64Synthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.HashShortSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.HashTailSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EmptySpongeSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterHashSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.WholeSpongeSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MatchDispatchSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineDispatchSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RegistryPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Program
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ChainedDispatchSynthesis

/-! Untrusted nested occurrence search constructs independently checked complete source traces. -/

set_option autoImplicit false
@[expose] public section
namespace GuestTraceDebug
open LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Recursion
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The scalar prefix ends at the next control instruction, precompile or enclosing bound. -/
def nonjumpCode (raw : Array Translation.Pinned.RawInstruction) (start stop : Nat) : List Instr := Id.run do
  let mut code := #[]
  for cursor in [start:stop] do
    let some instruction := raw[cursor]? | break
    if instruction.instruction.opcode == .jump || instruction.instruction.opcode == .keccak then break
    code := code.push instruction.instruction
  return code.toList

/-- Select advisory body locations after nested scalar arguments have their own complete certificates. -/
def bodyHints (statements : List Stmt) (hints : List FlowOccurrence) : List FlowOccurrence :=
  let line := statements.head?.map fun statement => match statement with
    | .let_ n .. | .letTuple n .. | .letHintWitness n .. | .assertEq n .. | .assertNe n ..
    | .assertLt n .. | .call n .. | .hintWitness n .. | .print n .. | .if_ n .. | .match_ n ..
    | .store n .. | .for_ n .. | .unroll n .. | .callIfNe n .. | .return_ n .. => n
  hints.dropWhile fun (.node actual _ _ _ _) => line != some actual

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

def leanTerm : Term → String
  | .constant value => s!"(.constant (E.ofLimbs (K.ofBits {value.limb 0 |>.toBitVec.toNat}) (K.ofBits {value.limb 1 |>.toBitVec.toNat}) (K.ofBits {value.limb 2 |>.toBitVec.toNat})))"
  | .local offset => s!"(.local (K.ofBits {offset.toBitVec.toNat}))"
  | .frame offset => s!"(.frame (K.ofBits {offset.toBitVec.toNat}))"
  | .load pointer offset => s!"(.load {leanTerm pointer} (K.ofBits {offset.toBitVec.toNat}))"
  | .add a b => s!"(.add {leanTerm a} {leanTerm b})"
  | .mul a b => s!"(.mul {leanTerm a} {leanTerm b})"
  | .pow a n => s!"(.pow {leanTerm a} {n})"
  | .limb a i => s!"(.limb {leanTerm a} {i.val})"
  | .roots a start count => s!"(.roots {leanTerm a} {start} {count})"

def leanEquation (eq : Equation) : String := s!"⟨{leanTerm eq.left}, {leanTerm eq.right}⟩"

def wholeCandidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start finish : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) : Option (List Instr × WholeSponge.Certificate × List Equation) := do
  let .call _ "keccak_cells" args := stmt | none
  let (message, out, state, finalize) ← SpongeCall.decode args
  let code := ((raw.extract start finish).toList).map (·.instruction)
  let bindings := WholeSpongeStep.bindings code
  let facts := WholeSpongeStep.facts start code premises
  let index := Derive.searchIndex facts (Derive.defined facts)
  dbg_trace "SPONGE words facts={facts.length} blocks={bindings.size}"
  let source ← WholeSpongeSynthesis.words ast map facts index message
  dbg_trace "SPONGE words accepted {source.count}"
  let previous ← WholeSpongeSynthesis.initial ast map facts index state
  dbg_trace "SPONGE initial accepted"
  guard (bindings.size = SpongeStream.blocks finalize source.count)
  let lanes ← (List.finRange bindings.size).mapM fun b => (List.finRange 25).mapM fun i => do
    let actual := bindings[b]
    if i.val == 0 then
      dbg_trace "SPONGE lane block={b.val}"
      pure ()
    let left := SpongeLanes.physical actual.inputOdd
      (Duplex.inputTerms actual.message actual.tail actual.boundary actual.capacity) i
    let right := WholeSponge.expected finalize previous bindings source b i
    (Derive.equalityIndexed facts index left right).orElse fun _ => do
      dbg_trace "SPONGE FAILED block={b.val} lane={i.val} left={prettyTerm left} right={prettyTerm right}"
      none
  dbg_trace "SPONGE lanes accepted"
  let last ← bindings[bindings.size - 1]?
  let outputSize ← SourceWords.size ast map out
  let outputs ← DuplexSynthesis.suffix ast map facts index out outputSize (fun i => .local (last.output * gpow i.val))
  dbg_trace "SPONGE outputs accepted"
  let certificate : WholeSponge.Certificate := ⟨source, previous,
    (fun b i => (lanes[b]?.getD [])[i.val]?.getD (.constant 0)), outputs⟩
  dbg_trace "SPONGE CHECK interval={checkInterval (Range.program raw) start code} outputOdd={last.outputOdd} size={outputSize}"
  let checked ← (WholeSpongeStep.check ast raw start map premises stmt code certificate).orElse fun _ => do
    dbg_trace "SPONGE CHECK FAILED"
    none
  dbg_trace "SPONGE CHECK ACCEPTED"
  pure (code, certificate, checked)

namespace Indexed

/-- Consecutive source clauses share the index for their exact original instruction premises. -/
abbrev SearchCache := Option (List Equation × DerivationIndex)

/-- Pure failed candidates lift into finite memoized search without supplying additional premises. -/
instance : MonadLift Option (OptionT (StateM SearchCache)) := ⟨fun action => OptionT.mk (pure action)⟩

/-- Exact premise-list comparison reuses only an index built for the same instruction equations. -/
def getIndex (premises : List Equation) : StateM SearchCache DerivationIndex := do
  if let some (previous, index) := ← get then
    if SourceTraceSynthesis.Indexed.samePremises previous premises then return index
  let index := match ← get with
    | some (previous, index) =>
      let count := previous.length
      if SourceTraceSynthesis.Indexed.samePremises previous (premises.take count) then
        Derive.extendPremises index count (premises.drop count) premises
      else Derive.searchIndex premises (Derive.defined premises)
    | none => Derive.searchIndex premises (Derive.defined premises)
  set (some (premises, index))
  return index

/-- Construct a complete source trace from exact nested occurrence hints and independently checked scalar operations. -/
def body (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (entry stop : Nat) :
    Nat → Nat → FrameMap → List Equation → List Term → List Stmt → List FlowOccurrence →
      OptionT (StateM SearchCache) (SourceTrace.Certificate × SourceTrace.Result)
  | 0, start, _, _, _, _, _ => dbg_trace "SOURCE FUEL {start}"; failure
  | fuel + 1, start, map, premises, bases, statements, occurrences => do
    let code := nonjumpCode raw start stop
    if !code.isEmpty then
      let facts := extendFacts start code premises bases
      let equations := AddressPowers.facts (addressClosure facts.1)
      let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + code.length) map
        equations facts.2 statements occurrences
      return (.consume code (.closure (.imageClosure certificate)), result)
    if let some actual := raw[start]? then
      if actual.instruction.opcode == .keccak then
        let observed := ((raw.extract start stop).toList.takeWhile fun ins => ins.instruction.opcode != .jump).map (·.instruction)
        let facts := Lookahead.facts start observed premises
        if facts.length > premises.length then
          let (certificate, result) ← body ast raw contracts loops entry stop fuel start map facts bases statements occurrences
          return (.observe observed certificate, result)
      let facts := Demand.facts actual.instruction premises bases
      if facts.1.length > premises.length || facts.2.length > bases.length then
        let (certificate, result) ← body ast raw contracts loops entry stop fuel start map facts.1 facts.2 statements occurrences
        return (.demand actual.instruction certificate, result)
    let index ← getIndex premises
    if statements.isEmpty then
      if start == stop then
        return (.done, ⟨start, [], premises, bases, some map⟩)
      let .jump condition destination frame ← raw[start]? | failure
      let edge : JoinCertificate := ⟨[], condition, destination, frame,
        ← Derive.equalityIndexed premises index (.local (gpow condition)) (.constant 1),
        ← Derive.equalityIndexed premises index (.local (gpow destination)) (.constant (ofK (gpow stop))),
        ← Derive.equalityIndexed premises index (.local (gpow frame)) (.frame 1)⟩
      guard (checkJoin raw start stop premises bases edge)
      return (.edge stop edge, ⟨stop, [], premises, bases, some map⟩)
    let .node line _ finish bindings children :: remaining := occurrences | failure
    let stmt :: rest := statements | failure
    let invocation := (inlineBinding stmt).map (fun (name, args, _) => (name, args)) |>.orElse fun _ => match stmt with
      | .call _ name args => some (name, args)
      | _ => do
        let (_, name, args) ← (ContextStatement.expression stmt).bind LoopSynthesis.context
        pure (name, args)
    if let some (name, args) := invocation then
      if let some source := ast.function name then
        if !source.inline && name ∈ ["child_claim_list_digest", "check_opening_terminal"] then
          if let some goals := ContractSynthesis.requirements ast raw contracts start map premises name args then
            if !(goals.all fun equation => (PreconditionSynthesis.establishedIndexed premises index equation).isSome) then
              dbg_trace ("PATH-FACTS-BEGIN\nmodule\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservationSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BoundedReadSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramValidation\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n@[expose] public section\nopen LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl\nnamespace TailFacts\ndef facts : List Equation := [" ++ String.intercalate ",\n" (premises.map leanEquation) ++ "]\ndef invariants : List Equation := [" ++ String.intercalate ",\n" (goals.map leanEquation) ++ "]\nend TailFacts\nPATH-FACTS-END")
              if let some goal := goals.find? (fun equation => (PreconditionSynthesis.establishedIndexed premises index equation).isNone) then
                if let some observation := PathObservationSynthesis.candidate (PathObservationSynthesis.context raw contracts) [goal] start premises then
                  let (certificate, result) ← body ast raw contracts loops entry stop fuel start map
                    (premises ++ [goal]) bases statements occurrences
                  return (.paths [goal] observation certificate, result)
    dbg_trace "TRACE {line} at {start}: {reprStr stmt |>.take 240}"
    match stmt with
    | .assertLt actual expression _ =>
      guard (actual = line)
      if actual == 3169 || actual == 2165 then
        if let .mul (.fieldDiv a b) _ := expression then
          if let some (.scalar numerator) := map.encode ast a then
            if let some (.scalar denominator) := map.encode ast b then
              dbg_trace ("module\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ArgumentSynthesis\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n@[expose] public section\nopen LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl\nnamespace TailFacts\ndef facts : List Equation := [" ++ String.intercalate ",\n" (premises.map leanEquation) ++ "]\ndef invariants : List Equation := [" ++ leanEquation ⟨numerator, denominator⟩ ++ "]\nend TailFacts\n")
      let evidence ← RangeArgumentSynthesis.candidate ast premises map stmt
      let facts := RangeArgument.facts ast map premises stmt evidence
      let (certificate, result) ← body ast raw contracts loops entry stop fuel start map facts bases rest remaining
      pure (.exponentRange evidence certificate, result)
    | .return_ actual expressions =>
      guard (actual = line)
      let terms ← (expressions.mapM (map.encode ast) : Option (List ValueTerm))
      let evidence ← (terms.mapM (Synthesis.Indexed.value premises index) : Option (List ValueEvidence))
      pure (.finish (.returned evidence), ⟨start, terms, premises, bases, none⟩)
    | .if_ actual eq a b yes no _ =>
      guard (actual = line)
      if let some x := map.integer ast a then
        if let some y := map.integer ast b then
          let (certificate, result) ← body ast raw contracts loops entry stop fuel start map premises bases
            ((if (x == y) == eq then yes else no) ++ rest) (children ++ remaining)
          return (.branch certificate, result)
      let .jump condition destination frame ← raw[start]? | failure
      let options := (entry + finish) :: children.map (fun (.node _ begin _ _ _) => entry + begin)
      let target ← options.find? fun pc => (Derive.equalityIndexed premises index (.local (gpow destination))
        (.constant (ofK (gpow pc)))).isSome
      let provisional : BranchCertificate := ⟨[], condition, destination, frame, target,
        .xor (.premise 0), .premise 0, .premise 0⟩
      let facts := provisional.facts start premises bases
      let .scalar left ← map.encode ast a | failure
      let .scalar right ← map.encode ast b | failure
      let comparison : ComparisonEvidence ← if right == .constant 0 then do
        pure (.rightZero (← Derive.equality facts.1 (.local (gpow condition)) left))
      else if left == .constant 0 then do
        pure (.leftZero (← Derive.equality facts.1 (.local (gpow condition)) right))
      else do pure (.xor (← Derive.equality facts.1 (.local (gpow condition)) (.add left right)))
      let setup := { provisional with
        comparison := comparison
        destinationProof := ← Derive.equality facts.1 (.local (gpow destination)) (.constant (ofK (gpow target)))
        frameProof := ← Derive.equality facts.1 (.local (gpow frame)) (.frame 1) }
      let zeroNodes := children.takeWhile (fun (.node _ begin _ _ _) => entry + begin < target)
      let nonzeroNodes := children.drop zeroNodes.length
      let join := entry + finish
      let (zero, zeroResult) ← body ast raw contracts loops entry join fuel (start + 1) map
        (facts.1 ++ [BranchFacts.equation condition true]) facts.2 (if eq then yes else no) zeroNodes
      let (nonzero, nonzeroResult) ← body ast raw contracts loops entry join fuel target map
        (facts.1 ++ [BranchFacts.equation condition false]) facts.2 (if eq then no else yes) nonzeroNodes
      let mut exported := []
      if actual == 1819 then
        let layer := Expr.mul (.var "layers") (.pow (.index (.var "depth_shift") (.var "g_bus_mu")) (.lit 17))
        let .scalar parity ← map.encode ast (.index layer (.gpow 12)) | failure
        exported := [⟨FiniteRoots.term parity 0 4, .constant 0⟩]
      let zeroIndex := Derive.searchIndex zeroResult.equations (Derive.defined zeroResult.equations)
      let nonzeroIndex := Derive.searchIndex nonzeroResult.equations (Derive.defined nonzeroResult.equations)
      let exports : BranchFacts.Exports := ⟨exported,
        ← (exported.mapM (EquationCasesSynthesis.candidate zeroResult.equations zeroIndex) : Option (List EquationCases.Evidence)),
        ← (exported.mapM (EquationCasesSynthesis.candidate nonzeroResult.equations nonzeroIndex) : Option (List EquationCases.Evidence))⟩
      let (certificate, result) ← body ast raw contracts loops entry stop fuel join map
        (facts.1 ++ exported) facts.2 rest remaining
      pure (.runtimeBranch setup join exports zero nonzero certificate, result)
    | .match_ actual selected expression arms =>
      guard (actual = line)
      let .call firstName _ ← arms.head? | failure
      let firstFunction ← ast.function firstName
      if firstFunction.inline then
        let names ← InlineDispatch.names selected
        let setup ← InlineDispatchSynthesis.candidate ast raw start map premises expression arms.length
        let switches := statements.takeWhile (ChainedDispatchSynthesis.inlineMatch ast)
        if switches.length > 1 then
          let makeBody := fun cursor armStop formal equations memberships specialized hints => do
            let (certificate, returned) ← ((body ast raw contracts loops entry armStop fuel cursor formal equations memberships specialized hints).run).run' (some (premises, index))
            let actual ← returned.returned
            pure (certificate, actual)
          let chain ← ChainedDispatchSynthesis.build ast raw entry makeBody setup.target map premises bases switches
            (occurrences.take switches.length)
          let stages := chain.stages.map (·.1)
          let branches := fun i j => ((chain.stages[i]?).map fun item => item.2 j).getD .done
          let (certificate, result) ← body ast raw contracts loops entry stop fuel chain.join chain.map chain.equations bases
            (statements.drop switches.length) (occurrences.drop switches.length)
          return (.chainedDispatch setup stages chain.join branches certificate, result)
        let join := entry + finish
        let results ← arms.zipIdx.mapM fun (expression, i) => do
          let .call name args := expression | failure
          let f ← ast.function name
          guard f.inline
          let parameters ← Synthesis.Indexed.inlineParameters ast premises index map f.params args
          let formal ← checkInlineParameters ast map premises f.params args parameters
          let specialized ← map.specialize ast f.params args f.body
          let target := setup.target i
          let armStop := if i + 1 < arms.length then setup.target (i + 1) else join
          let hints := children.filter (fun (.node _ begin _ _ _) => target ≤ entry + begin && entry + begin < armStop)
          set (some (premises, index))
          let (callee, actual) ← body ast raw contracts loops entry armStop fuel target formal premises bases specialized hints
          guard (actual.finalMap = none ∧ actual.terms.length = f.returns.length)
          let code := nonjumpCode raw actual.stop armStop
          let facts := extendFacts actual.stop code actual.equations actual.bases
          let edge : InlineDispatch.Edge ← if actual.stop + code.length == join then pure (.fallthrough code) else do
            let .jump condition destination frame ← raw[actual.stop + code.length]? | failure
            pure (.jump ⟨code, condition, destination, frame,
              ← Derive.equality facts.1 (.local (gpow condition)) (.constant 1),
              ← Derive.equality facts.1 (.local (gpow destination)) (.constant (ofK (gpow join))),
              ← Derive.equality facts.1 (.local (gpow frame)) (.frame 1)⟩)
          guard (edge.check raw actual.stop join actual.equations actual.bases)
          guard (actual.terms.length = bindings.length)
          let proofs ← (actual.terms.zip bindings).mapM fun (term, target) => Synthesis.binding facts.1 term target.location.term
          let next ← checkInlineResults facts.1 map names actual.terms bindings proofs
          pure ((⟨parameters, edge, proofs⟩ : InlineDispatch.ArmEvidence), callee, next)
        let (_, _, next) :: _ := results | failure
        guard (results.all fun (_, _, selected) => decide (selected = next))
        let armEvidence := fun i => (results[i]?.map (·.1)).getD ⟨[], (.fallthrough []), []⟩
        let branches := fun i => (results[i]?.map (·.2.1)).getD .done
        let (certificate, result) ← body ast raw contracts loops entry stop fuel join next
          (premises ++ inlineResultFacts bindings) bases rest remaining
        return (.inlineDispatch setup join bindings next armEvidence branches certificate, result)
      let copies := nonjumpCode raw (start + 1) stop
      let evidence ← (MatchDispatchSynthesis.candidate ast raw contracts start copies map premises bases stmt bindings).orElse fun _ => do
        dbg_trace "MATCH FAILED at {start}"
        let .jump _ destination _ ← raw[start]? | none
        let tableOffset ← ((raw.extract (start - 64) start).toList.reverse).findSome? fun instruction =>
          match instruction with | .deref _ offset result .cell => if result == destination then some offset else none | _ => none
        dbg_trace "TABLE {tableOffset}"
        let (_, .scalar value) ← ArgumentSynthesis.expression ast map premises expression | none
        dbg_trace "RANGE {(ExponentBoundSynthesis.candidate premises value arms.length).isSome} LIMIT={arms.length} VALUE {prettyTerm value}"
        for (equation,k) in premises.zipIdx do
          if let some (term,capacity) := FiniteRoots.decode equation.left then
            dbg_trace "ROOT {k} {capacity} {prettyTerm term} EQUAL={(Derive.equality premises value term).isSome}"
        dbg_trace "INITIAL REQUIREMENTS {premises.length}"
        dbg_trace "DISPATCH {(Derive.equality premises (.local (gpow destination)) (.load value (gpow tableOffset))).isSome}"
        let globals := GlobalInitialization.equations raw
        let results := (arms.zipIdx.take 1).map fun (expression,i) =>
          (i, (MatchDispatchSynthesis.arm ast raw contracts globals start tableOffset destination i map premises bases
            selected bindings copies expression).isSome)
        dbg_trace "MATCH ARMS {results}"
        let .call firstName firstArgs ← arms.head? | none
        let firstSource ← ast.function firstName
        let specialized ← map.specialize ast firstSource.params firstArgs firstSource.body
        dbg_trace "FIRST NAME {firstName} contracts={contracts.size} specialized={specialized.length}"
        let summaries := contracts.toList.zipIdx.filterMap fun (home,j) => do
          guard (SyntaxEquality.statements specialized home.home.source.body)
          let location := Term.local (gpow tableOffset)
          let expected := Term.constant (ofK (gpow home.home.entry))
          guard (globals.any fun equation => equation.left == location && equation.right == expected)
          let .jump c d f ← raw[start]? | none
          let pointer := Term.local (gpow f)
          let armFacts := premises ++ [MatchDispatch.destinationEquation d home.home.entry] ++ instructionReadEquations (.jump (gpow c) (gpow d) (gpow f))
          let armBases := bases ++ instructionBaseFacts (.jump (gpow c) (gpow d) (gpow f))
          let search := Derive.searchIndex armFacts (Derive.defined armFacts)
          for (parameter, expression) in firstSource.params.zip firstArgs do
            if let .runtime shape := parameter.kind then
              if let some binding := home.map.lookup parameter.name then
                if let some expected := binding.location.term.inFrame pointer then
                  if let some (_, actual) := ArgumentSynthesis.expression ast map armFacts expression then
                    if let some value := actual.abi then
                      let accepted := (ContractSynthesis.transfer armFacts search armBases shape value expected).isSome
                      dbg_trace "CALL ARG {parameter.name} {accepted}"
                      if let .scalar actual := value then dbg_trace "ACTUAL {prettyTerm actual}"
                      if let .scalar expected := expected then dbg_trace "EXPECTED {prettyTerm expected}"
                      if !accepted then
                        if let .scalar left := value then
                          if let .scalar right := expected then
                            dbg_trace ("module\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis\n@[expose] public section\nopen LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl\nnamespace TailFacts\ndef facts : List Equation := [" ++ String.intercalate ",\n" (armFacts.map leanEquation) ++ "]\ndef invariants : List Equation := [" ++ leanEquation ⟨left,right⟩ ++ "]\nend TailFacts\n")
          let parameters := (ContractSynthesis.parameters ast map home.map pointer armFacts search armBases firstSource.params firstArgs).isSome
          let requirements := home.equations.zipIdx.map fun (eq,k) =>
            let moved := (⟨eq.left.inFrame pointer, eq.right.inFrame pointer⟩ : Equation)
            (k, (PreconditionSynthesis.establishedIndexed armFacts search moved).isSome, prettyTerm moved.left)
          pure (j, parameters, requirements)
        dbg_trace "ARM OBLIGATIONS {summaries}"
        none
      let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1 + copies.length) evidence.next
        ((premises ++ (prefixFacts (start + 1) evidence.copies).1) ++ resultFacts evidence.terms) bases rest remaining
      pure (.matchDispatch evidence certificate, result)
    | .for_ actual _ _ _ _ =>
      guard (actual = line ∧ start + 1 = entry + finish)
      let .for_ _ _ lo bound _ := stmt | failure
      let upper ← LoopEntry.upper ast map bound
      if (ContractSynthesis.base bases upper).isNone then
        let .jump condition _ _ ← raw[start]? | failure
        let c := ofK (gpow lo)
        let comparison ← Derive.equalityIndexed premises index (.local (gpow condition)) (.add (.constant c) upper)
        let defined := EqualityProof.operand 1 (.right comparison)
        let equality := EqualityProof.trans (.add comparison (.constant c))
          (.trans (.addSwap (.constant c) defined (.constant c))
            (.trans (.add (.constantAdd c c) defined) (.zeroAdd defined)))
        let source := Term.add (.local (gpow condition)) (.constant c)
        let evidence : BaseTransport.Certificate := ⟨source, upper, ← ContractSynthesis.base bases source, equality⟩
        guard (BaseTransport.check premises bases evidence)
        let (certificate, result) ← body ast raw contracts loops entry stop fuel start map premises (bases ++ [upper]) statements occurrences
        return (.baseTransport evidence certificate, result)
      let loop ← (LoopEntrySynthesis.candidate ast raw loops start map premises bases stmt).orElse fun _ => Id.run do
        dbg_trace "LOOP ENTRY FAILED target={reprStr (ContractSynthesis.target raw start premises)} bases={bases.length}"
        let some destination := ContractSynthesis.target raw start premises | return none
        let summaries := CompilerData.functions.toList.zipIdx.filterMap fun (helper, i) =>
          if destination != ofK (gpow helper.entry) then none else some (i, helper.source.name,
            (LoopHints.candidates.lookup i).isSome, (LoopHints.candidates.lookup i).any fun occurrence =>
              (LoopPinned.obligation occurrence.outer helper occurrence.statement).isSome)
        dbg_trace "TARGETS {summaries}"
        let checks := loops.toList.zipIdx.filterMap fun (contract,i) => do
          guard (destination == ofK (gpow contract.helper.entry))
          let .jump c d f ← raw[start]? | none
          let pointer := Term.local (gpow f)
          let facts := (premises ++ instructionReadEquations (.jump (gpow c) (gpow d) (gpow f)), bases ++ instructionBaseFacts (.jump (gpow c) (gpow d) (gpow f)))
          let search := Derive.searchIndex facts.1 (Derive.defined facts.1)
          let obligations := [("comparison", Term.local (gpow c), Term.add (.constant (ofK (gpow lo))) upper),
            ("destination", .local (gpow d), .constant destination),
            ("pc", .load pointer 1, .constant (ofK (gpow (start+1)))),
            ("fp", .load pointer g, .frame 1),
            ("counter", .load pointer (gpow 2), .constant (ofK (gpow lo))),
            ("stop", contract.stop.inFrame pointer, upper)]
          let checked := obligations.map fun (name,a,b) => (name, (Derive.equalityIndexed facts.1 search a b).isSome)
          let failed := contract.equations.zipIdx.filterMap fun (eq,j) =>
            if (Derive.equalityIndexed facts.1 search (eq.left.inFrame pointer) (eq.right.inFrame pointer)).isSome then none
            else some (j, reprStr eq.left, reprStr eq.right)
          let mismatched := ((map ++ contract.outer).map Prod.fst).eraseDups.filterMap fun name =>
            if map.lookup name == contract.outer.lookup name then none else
              some (name,reprStr (map.lookup name),reprStr (contract.outer.lookup name))
          if actual == 4531 then
            for name in ["lx_slots_g", "lean_sphincs_slots_g", "n_lx_g", "n_xdup_g", "n_lean_sphincs_g", "n_sdup_g"] do
              if let some (.scalar term) := map.encode ast (.var name) then
                let normal := Derive.normalizeClosed {search with aliases := false} 32 4 term
                dbg_trace "GROUP {name} {prettyTerm term} normal={normal.map (prettyTerm ∘ Prod.fst)} direct={(Derive.groupPower search 16 term).isSome}"
            for equation in facts.1 do
              if let .pow source 18446744073709551615 := equation.left then
                if equation.right == .constant 1 then
                  dbg_trace "GROUP PREMISE {prettyTerm source}"
          dbg_trace "ENTRY BASE stop={(ContractSynthesis.base facts.2 upper).isSome} frame={(ContractSynthesis.base facts.2 pointer).isSome}"
          let emptyFacts := facts.1 ++ [⟨.constant (ofK (gpow lo)), upper⟩]
          let posts := contract.postconditions.zipIdx.map fun (eq,j) =>
            (j, (PreconditionSynthesis.established emptyFacts eq).isSome, prettyTerm eq.left)
          dbg_trace "EMPTY POSTS {posts}"
          pure (i,map.agrees contract.outer,checked,failed,mismatched)
        dbg_trace "LOOP CHECKS {checks}"
        return none
      let (contract, _) ← LoopEntry.check ast raw loops start map premises bases stmt loop
      let facts := loop.established contract premises bases
      let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1) map facts.1 facts.2 rest remaining
      pure (.runtimeLoop loop certificate, result)
    | .unroll actual name lo hi inner =>
      guard (actual = line)
      let l ← map.integer ast lo
      let h ← map.integer ast hi
      guard (l ≤ h)
      let (certificate, result) ← body ast raw contracts loops entry stop fuel start map premises bases
        (unrollBody name inner l (h - l) ++ rest) (children ++ remaining)
      pure (.unroll certificate, result)
    | .call actual "assert_in_k" _ =>
      guard (actual = line ∧ start + 1 = entry + finish)
      let .jump condition destination frame ← raw[start]? | failure
      let provisional : MembershipCertificate := ⟨[], condition, destination, frame, .premise 0, .premise 0, .premise 0⟩
      let facts := provisional.facts start premises bases
      let .call _ _ [a, b] := stmt | failure
      let .scalar left ← map.encode ast a | failure
      let .scalar right ← map.encode ast b | failure
      let membership := { provisional with
        zero := ← Derive.equality facts.1 (.local (gpow condition)) (.constant 0)
        left := ← Derive.equality facts.1 left (.local (gpow destination))
        right := ← Derive.equality facts.1 right (.local (gpow frame)) }
      guard (checkMembership ast raw start map premises bases stmt membership)
      let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1) map facts.1 facts.2 rest remaining
      pure (.membership membership certificate, result)
    | .call actual "keccak_cells" _ =>
      guard (actual = line)
      if let some (code, evidence, facts) := CounterHashSynthesis.candidate ast raw start (entry + finish) map premises stmt then
        let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + code.length) map facts bases rest remaining
        return (.counterHash code evidence certificate, result)
      if !(match stmt with | .call _ _ [_, _, _, .call "__kw_len" [.lit 0]] => true | _ => false) then
        let (code, evidence, facts) ← wholeCandidate ast raw start (entry + finish) map premises stmt
        let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + code.length) map facts bases rest remaining
        return (.wholeSponge code evidence certificate, result)
      let (instruction, copies, evidence, facts) ← EmptySpongeSynthesis.candidate ast raw start (entry + finish) map premises stmt
      let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1 + copies.length) map facts bases rest remaining
      pure (.emptySponge instruction copies evidence certificate, result)
    | .call actual "keccak" _ =>
      guard (actual = line)
      if let some (code, evidence, facts) := CounterHashSynthesis.candidate ast raw start (entry + finish) map premises stmt then
        let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + code.length) map facts bases rest remaining
        return (.counterHash code evidence certificate, result)
      if let .call _ "keccak" [_, _, _] := stmt then
        let (instruction, copies, evidence, facts) ← Hash64Synthesis.candidate ast raw start (entry + finish) map premises stmt
        let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1 + copies.length) map facts bases rest remaining
        return (.hash64 instruction copies evidence certificate, result)
      if let .call _ "keccak" [_, _, _, .call "__kw_len" [_]] := stmt then
        let (instruction, copies, evidence, facts) ← HashShortSynthesis.candidate ast raw start (entry + finish) map premises stmt
        let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1 + copies.length) map facts bases rest remaining
        return (.hashShort instruction copies evidence certificate, result)
      if let .call _ "keccak" [_, _, _, .call "__kw_tail" [_], .call "__kw_len" [_]] := stmt then
        let (instruction, copies, evidence, facts) ← HashTailSynthesis.candidate ast raw start (entry + finish) map premises stmt
        let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1 + copies.length) map facts bases rest remaining
        return (.hashTail instruction copies evidence certificate, result)
      if let .call _ "keccak" [_, _, _, .call "__kw_tail" [_], .call "__kw_cap" [_]] := stmt then
        let (instruction, evidence, facts) ← FullDuplexSynthesis.candidate ast raw start map premises stmt
        let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1) map facts bases rest remaining
        return (.fullDuplex instruction evidence certificate, result)
      let (instruction, evidence, facts) ← DuplexSynthesis.candidate ast raw start map premises stmt
      let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1) map facts bases rest remaining
      pure (.duplex instruction evidence certificate, result)
    | .call actual name args =>
      if name ∈ "assert_gpow" :: adviceNames then
        let clause ← Synthesis.Indexed.clause ast premises index map stmt ⟨line, bindings⟩
        let next ← checkFrameStep ast map premises stmt clause
        let (certificate, result) ← body ast raw contracts loops entry stop fuel start next premises bases rest remaining
        pure (.step clause certificate, result)
      else
        guard (actual = line)
        let f ← ast.function name
        if !f.inline then
          let call ← (ContractSynthesis.candidate ast raw contracts start map premises bases name args).orElse fun _ => do
            dbg_trace "FAILED CALL {name}"
            if let some (.fieldDiv a b) := args.head? then
              if let some (.scalar num) := map.encode ast a then
                if let some (.scalar den) := map.encode ast b then
                  dbg_trace ("module\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NonzeroCasesSynthesis\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n@[expose] public section\nopen LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl\nnamespace TailFacts\ndef facts : List Equation := [" ++ String.intercalate ",\n" (premises.map leanEquation) ++ "]\ndef invariants : List Equation := [" ++ leanEquation ⟨num, den⟩ ++ "]\nend TailFacts\n")
            none
          let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
          let facts := call.established contract start premises bases
          let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + call.code.length + 1) map
            facts.1 facts.2 rest remaining
          return (.runtimeCall call certificate, result)
        let parameters ← Synthesis.Indexed.inlineParameters ast premises index map f.params args
        let formal ← checkInlineParameters ast map premises f.params args parameters
        let specialized ← map.specialize ast f.params args f.body
        let (callee, returned) ← body ast raw contracts loops entry stop fuel start formal premises bases specialized (bodyHints specialized children)
        guard (returned.terms.length = f.returns.length)
        let (certificate, result) ← body ast raw contracts loops entry stop fuel returned.stop map returned.equations returned.bases rest remaining
        pure (.inlineCall parameters callee certificate, result)
    | _ =>
      if let some e := ContextStatement.expression stmt then
        if let some (context, name, args) := LoopSynthesis.context e then
          let nested := match context, stmt with | .hole, .let_ .. => false | _, _ => true
          if nested then
            let f ← ast.function name
            if !f.inline then
              let selectedCall := ContractSynthesis.candidate ast raw contracts start map premises bases name args
              if line == 3368 then
                dbg_trace "NESTED CALL start={start} name={name} accepted={selectedCall.isSome}"
              let call ← selectedCall
              let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
              let afterCall := start + call.code.length + 1
              let copies := nonjumpCode raw afterCall stop
              let callFacts := call.established contract start premises bases
              let facts := extendFacts afterCall copies callFacts.1 callFacts.2
              let [.scalar value] := ContractCalls.results (.local (gpow call.frame))
                (2 + contract.home.argumentCells) contract.home.source.returns | failure
              let actual ← context.encode ast map value e
              if line == 3368 then
                dbg_trace "NESTED VALUE={prettyTerm value} ACTUAL={prettyTerm actual} bindings={reprStr bindings}"
                dbg_trace ("QUOTIENT-FACTS-BEGIN\nmodule\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive\nmeta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n@[expose] public section\nopen LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl\nnamespace QuotientFacts\ndef facts : List Equation := [" ++ String.intercalate ",\n" (facts.1.map leanEquation) ++ "]\ndef actual : Term := " ++ leanTerm actual ++ "\ndef target : Term := " ++ (((bindings.head?.bind fun b => match b.location.term with | .scalar t => some t | _ => none).map leanTerm).getD "(.constant 0)") ++ "\nend QuotientFacts\nQUOTIENT-FACTS-END")
              let evidence ← match stmt with
                | .let_ .. => do
                  let [target] := bindings | failure
                  pure (ContextStatement.Evidence.binding target (← Synthesis.binding facts.1 (.scalar actual) target.location.term))
                | .store _ base offset _ => do
                  let target ← encodeStore ast map base offset
                  pure (ContextStatement.Evidence.store (← Derive.equality facts.1 target actual))
                | .assertEq .. => pure (.assertion (← Derive.equality facts.1 actual (.constant 0)))
                | _ => failure
              if line == 3368 then dbg_trace "NESTED EVIDENCE accepted"
              let next ← ContextStatement.check ast map facts.1 context value stmt evidence
              let (certificate, result) ← body ast raw contracts loops entry stop fuel (afterCall + copies.length)
                next facts.1 facts.2 rest remaining
              return (.runtimeExpression context call copies evidence certificate, result)
            let parameters ← Synthesis.Indexed.inlineParameters ast premises index map f.params args
            let formal ← checkInlineParameters ast map premises f.params args parameters
            let specialized ← map.specialize ast f.params args f.body
            let (callee, returned) ← body ast raw contracts loops entry stop fuel start formal premises bases specialized (bodyHints specialized children)
            let [.scalar value] := returned.terms | failure
            let actual ← context.encode ast map value e
            let evidence ← match stmt with
              | .let_ .. => do
                let [target] := bindings | failure
                pure (ContextStatement.Evidence.binding target (← Synthesis.binding returned.equations (.scalar actual) target.location.term))
              | .store _ base index _ => do
                let target ← encodeStore ast map base index
                pure (ContextStatement.Evidence.store (← Derive.equality returned.equations target actual))
              | .assertEq .. => pure (.assertion (← Derive.equality returned.equations actual (.constant 0)))
              | _ => failure
            let next ← ContextStatement.check ast map returned.equations context value stmt evidence
            let (certificate, result) ← body ast raw contracts loops entry stop fuel returned.stop next returned.equations returned.bases rest remaining
            return (.inlineExpression context parameters callee evidence certificate, result)
      if let some (name, args, names) := inlineBinding stmt then
        if name ∉ ["const", "len", "addr", "f192", "hint_log2_ceil"] then
          let f ← ast.function name
          if !f.inline then
            let call ← (ContractSynthesis.candidate ast raw contracts start map premises bases name args).orElse fun _ => do
              dbg_trace "BIND CALL FAILED {name} start={start} contracts={contracts.size}"
              dbg_trace "NAMES {(contracts.toList.take 30).map (fun c => c.home.source.name)}"
              dbg_trace "CALL DIAGNOSTICS {Id.run do
                let some instruction@(.jump _ _ frame) := raw[start]? | return "not a jump"
                let pointer := Term.local (gpow frame)
                let facts := premises ++ instructionReadEquations instruction.instruction
                let search := Derive.searchIndex facts (Derive.defined facts)
                let matching := contracts.toList.filter (fun c => c.home.source.name == name)
                return String.intercalate "\n" (matching.map fun contract =>
                  "parameters=" ++ toString (ContractSynthesis.parameters ast map contract.map pointer facts search bases contract.home.source.params args).isSome ++ "\n" ++
                  String.intercalate "\n" (contract.equations.zipIdx.filterMap fun (equation,i) => Id.run do
                    let actual : Equation := ⟨equation.left.inFrame pointer,equation.right.inFrame pointer⟩
                    if (PreconditionSynthesis.establishedIndexed facts search actual).isSome then return none
                    return some s!"requirement {i}: {prettyTerm actual.left} = {prettyTerm actual.right} normalized={(Derive.normalizeClosed {search with aliases := false} 32 8 actual.left).map (prettyTerm ∘ Prod.fst)}"))}"
              none
            let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
            let afterCall := start + call.code.length + 1
            let copies := nonjumpCode raw afterCall stop
            let callFacts := call.established contract start premises bases
            let facts := extendFacts afterCall copies callFacts.1 callFacts.2
            let actual := ContractCalls.results (.local (gpow call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns
            guard (actual.length = bindings.length)
            let equations := facts.1 ++ resultFacts actual
            let proofs ← (actual.zip bindings).mapM fun (source, target) => Synthesis.binding equations source target.location.term
            let next ← checkInlineResults equations map names actual bindings proofs
            let (certificate, result) ← body ast raw contracts loops entry stop fuel (afterCall + copies.length) next
              equations facts.2 rest remaining
            return (.runtimeBind call copies bindings proofs certificate, result)
          let parameters ← Synthesis.Indexed.inlineParameters ast premises index map f.params args
          let formal ← checkInlineParameters ast map premises f.params args parameters
          let specialized ← map.specialize ast f.params args f.body
          let (callee, returned) ← body ast raw contracts loops entry stop fuel start formal premises bases specialized (bodyHints specialized children)
          guard (returned.terms.length = f.returns.length ∧ returned.terms.length = bindings.length)
          let proofs ← (returned.terms.zip bindings).mapM fun (source, target) => Synthesis.binding returned.equations source target.location.term
          let next ← checkInlineResults returned.equations map names returned.terms bindings proofs
          let (certificate, result) ← body ast raw contracts loops entry stop fuel returned.stop next returned.equations returned.bases rest remaining
          return (.inlineBind parameters callee bindings proofs certificate, result)
      if let .store 1718 base offset (.fieldDiv a b) := stmt then
        dbg_trace "DIVISION facts={premises.length}"
        if let some (.scalar numerator) := map.encode ast a then
          dbg_trace "NUMERATOR {reprStr numerator}"
          dbg_trace "NUMERATOR NORMAL {reprStr ((Derive.normalizeIndexed {index with aliases := false} [] 8 [] numerator).map (·.1))}"
          if let some (.scalar denominator) := map.encode ast b then
            dbg_trace "DENOMINATOR {reprStr denominator}"
            dbg_trace "DENOMINATOR NORMAL {reprStr ((Derive.normalizeIndexed {index with aliases := false} [] 8 [] denominator).map (·.1))}"
            if let some quotient := encodeStore ast map base offset then
              dbg_trace "QUOTIENT {reprStr quotient}"
              dbg_trace "MULTIPLICATION START"
              let multiplication := Derive.equalityIndexed premises index (.mul quotient denominator) numerator
              dbg_trace "MULTIPLICATION {multiplication.isSome} NONZERO START"
              let proof := Derive.divisionNonzero premises index numerator denominator quotient
              dbg_trace "NONZERO {proof.isSome}"
      if (Synthesis.Indexed.clause ast premises index map stmt ⟨line, bindings⟩).isNone then
        dbg_trace "SCALAR FAILED {reprStr stmt} bindings={reprStr bindings}"
        if let some expression := ContextStatement.expression stmt then
          dbg_trace "ENCODE available={(map.encode ast expression).isSome}"
          let argument := ArgumentSynthesis.expression ast map premises expression
          dbg_trace "ARGUMENT available={argument.isSome}"
          if let some (_, .scalar value) := argument then
            dbg_trace "ARGUMENT TERM {prettyTerm value}"
            if let [binding] := bindings then
              if let .scalar target := binding.location.term then
                dbg_trace "ARGUMENT EQUALITY {(Derive.equalityIndexed premises index value target).isSome}"
                dbg_trace ("module\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n@[expose] public section\nopen LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl\nnamespace TailFacts\ndef facts : List Equation := [" ++ String.intercalate ",\n" (premises.map leanEquation) ++ "]\ndef invariants : List Equation := [" ++ leanEquation ⟨target, value⟩ ++ "]\nend TailFacts\n")

          if let some (.scalar numerator) := map.encode ast (.var "g_zc_n") then dbg_trace "ZC NUM {prettyTerm numerator}"
          if let some (.scalar denominator) := map.encode ast (.var "tau_g") then dbg_trace "ZC DEN {prettyTerm denominator}"
          if let some (.scalar source) := map.encode ast expression then
            dbg_trace "SOURCE NORMAL {reprStr ((Derive.normalizeIndexed index [] 16 [] source).map (·.1))}"
        if let .store _ base offset value := stmt then
          if let some target := encodeStore ast map base offset then
            if let some (.scalar source) := map.encode ast value then
              dbg_trace "STORE TARGET {prettyTerm target} SOURCE {prettyTerm source}"
              dbg_trace "STORE FULL LEFT {(Derive.normalizeIndexed {index with aliases := false} [] 24 [] target).map (prettyTerm ∘ Prod.fst)}"
              dbg_trace "STORE FULL RIGHT {(Derive.normalizeIndexed {index with aliases := false} [] 24 [] source).map (prettyTerm ∘ Prod.fst)}"
              dbg_trace ("module\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n@[expose] public section\nopen LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl\nnamespace TailFacts\ndef facts : List Equation := [" ++ String.intercalate ",\n" (premises.map leanEquation) ++ "]\ndef invariants : List Equation := [" ++ leanEquation ⟨target, source⟩ ++ "]\nend TailFacts\n")
        for binding in bindings do
          if let .scalar target := binding.location.term then
            dbg_trace "TARGET NORMAL {reprStr ((Derive.normalizeIndexed index [] 16 [] target).map (·.1))}"
            if let some expression := ContextStatement.expression stmt then
              if let some (.scalar source) := map.encode ast expression then
                dbg_trace ("module\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n@[expose] public section\nopen LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl\nnamespace TailFacts\ndef facts : List Equation := [" ++ String.intercalate ",\n" (premises.map leanEquation) ++ "]\ndef invariants : List Equation := [" ++ leanEquation ⟨target, source⟩ ++ "]\nend TailFacts\n")
      if let .let_ _ _ expression := stmt then
        if let some (.scalar source) := map.encode ast expression then
          if let [binding] := bindings then
            if let .scalar target := binding.location then
              if source == .local (gpow target) && (index.reflexive source).isNone then
                if let some evidence := BoundedReadSynthesis.candidate raw premises index target then
                  let (certificate, result) ← body ast raw contracts loops entry stop fuel start map
                    (premises ++ [BoundedRead.equation target]) bases statements occurrences
                  return (.fixedRead evidence certificate, result)
      let clause ← Synthesis.Indexed.clause ast premises index map stmt ⟨line, bindings⟩
      let next ← checkFrameStep ast map premises stmt clause
      let (certificate, result) ← body ast raw contracts loops entry stop fuel start next premises bases rest remaining
      pure (.step clause certificate, result)

end Indexed

/-- Complete source-trace construction shares finite search state while the independent checker retains every obligation. -/
def body (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (loops : Array LoopContract.Contract) (entry stop fuel start : Nat) (map : FrameMap) (premises : List Equation)
    (bases : List Term) (statements : List Stmt) (occurrences : List FlowOccurrence) :
    Option (SourceTrace.Certificate × SourceTrace.Result) :=
  ((Indexed.body ast raw contracts loops entry stop fuel start map premises bases statements occurrences).run).run' none



def availableState (raw : Array Translation.Pinned.RawInstruction) : ContractRegistry.State := Id.run do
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
  let some index := args.head?.bind String.toNat? | throw (IO.userError "index")
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
  let functions := (availableState raw).functions.toList
  let loops := (availableState raw).loops.toList
  let some helper := CompilerData.functions[index]? | throw (IO.userError "helper")
  let (map, premises, statements, stop, hints) ← if helper.source.name.startsWith "__loop" then do
    let some occurrence := LoopHints.candidates.lookup index | throw (IO.userError "occurrence")
    let some ob := LoopPinned.obligation occurrence.outer helper occurrence.statement | throw (IO.userError "obligation")
    let some hints := LoopFlowHints.candidates.lookup index | throw (IO.userError "hints")
    let counts := QueryWindows.counts Pinned.source occurrence.outer
    let extra := (counts.head?.bind (QueryWindows.equations Pinned.source occurrence.outer)).getD []
    let counter := (args[1]?.bind String.toNat?).getD 0
    let decoded := if let .for_ 1566 _ _ _ _ := occurrence.statement then
      (QueryWindows.decodedPrefix Pinned.source occurrence.outer counter).getD [] else []
    let premises := if !decoded.isEmpty then
      SourceLoopCases.premisesAt (ob.equations ++ decoded.map (Postconditions.inFrame (.local g))) counter
    else if extra.isEmpty then ob.equations else
      SourceLoopCases.premisesAt (ob.equations ++ extra.map (Postconditions.inFrame (.local g))) counter
    pure (LoopState.sourceMap occurrence.outer ob.counter, premises, ob.body, helper.entry + helper.size - 2, hints)
  else if index == 0 then do
    let some main := Pinned.source.function "main" | throw (IO.userError "main")
    let .return_ _ [] :: reversed := main.body.reverse | throw (IO.userError "return")
    let some hints := FlowHints.candidates.lookup 0 | throw (IO.userError "hints")
    pure ([], ProgramValidation.initialFacts, reversed.reverse, helper.entry + helper.size - 1, hints)
  else do
    let some (_, name, constants) := ContractHints.candidates.find? (fun hint => hint.1 == index) | throw (IO.userError "contract")
    let some contract := ContractConstruction.contract Pinned.source helper name constants | throw (IO.userError "contract-map")
    let some hints := FlowHints.candidates.lookup index | throw (IO.userError "hints")
    pure (contract.map, contract.equations, helper.source.body, helper.entry + helper.size - 1, hints)
  let premises ← if args.contains "retrospective" then do
    let some hints := FlowHints.candidates.lookup index | throw (IO.userError "hints")
    let some (.node _ begin _ _ _) := hints.find? (fun (.node line _ _ _ _) => line == 2214) | throw (IO.userError "prefix")
    let statements := (statements.takeWhile (fun statement => match statement with | .match_ 2214 .. => false | _ => true)).map (RegistryPinned.rankObservation 16)
    let observations := hints.takeWhile (fun (.node line _ _ _ _) => line != 2214)
    let some (_,observed) := SourceTraceSynthesis.body Pinned.source raw functions.toArray loops.toArray helper.entry
      (helper.entry+begin) (helper.size+10000) helper.entry map premises [] statements observations | throw (IO.userError "observation")
    let exports := (PreconditionSynthesis.exported Pinned.source map "verify_tables")
    if !(exports.all fun eq => (PreconditionSynthesis.established observed.equations eq).isSome) then throw (IO.userError "exports")
    pure (premises ++ exports)
  else pure premises
  let statements := if args.contains "observe" then statements.map (RegistryPinned.rankObservation 16) else statements
  let premises := if args.contains "wide" then premises.map (fun equation => match equation.left with
    | .roots value 0 29 => {equation with left := .roots value 0 34}
    | _ => equation) else premises
  let initial := if index == 0 then 0 else helper.entry
  let some (source, result) := body Pinned.source raw functions.toArray loops.toArray helper.entry stop (SourceTraceSynthesis.workBudget helper.size) initial map premises [] statements hints | IO.println "body false"; return
  IO.println "body true"
  IO.println s!"source checked={(SourceTrace.check Pinned.source raw functions.toArray loops.toArray initial map premises [] statements source).isSome}"
  if helper.source.name.startsWith "__loop" then
    let some occurrence := LoopHints.candidates.lookup index | return
    let some ob := LoopPinned.obligation occurrence.outer helper occurrence.statement | return
    let some edge := SourceLoopSynthesis.tail raw helper result.stop ob.stop ob.equations [] result.equations result.bases | do
      IO.println "tail false"
      let some rawTail := raw[helper.entry + helper.size - 2]? | return
      let .jump c d f := rawTail.instruction | return
      let pointer := Term.local f
      let facts := (extendFacts result.stop ((raw.extract result.stop (helper.entry + helper.size - 2)).toList.map (·.instruction)) result.equations result.bases).1 ++ instructionReadEquations (.jump c d f)
      let search := Derive.searchIndex facts (Derive.defined facts)
      IO.FS.writeFile s!"/tmp/guest-tail-{index}.lean" ("module\npublic import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis\n@[expose] public section\nopen LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl\nnamespace TailFacts\ndef facts : List Equation := [" ++ String.intercalate ",\n" (facts.map leanEquation) ++ "]\ndef invariants : List Equation := [" ++ String.intercalate ",\n" (ob.equations.map (fun eq => leanEquation ⟨eq.left.inFrame pointer, eq.right.inFrame pointer⟩)) ++ "]\nend TailFacts\n")
      for (eq,i) in ob.equations.zipIdx do
        if (Derive.equalityIndexed facts search (eq.left.inFrame pointer) (eq.right.inFrame pointer)).isNone then
          IO.println s!"failed invariant {i}: {prettyTerm (eq.left.inFrame pointer)} = {prettyTerm (eq.right.inFrame pointer)}"
          let normal := Derive.normalizeIndexed search [] 16 [] (eq.left.inFrame pointer)
          IO.println s!"normalized={normal.map (prettyTerm ∘ Prod.fst)}"
      return
    IO.println "tail true"
    let facts := (edge.facts result.stop result.equations result.bases).1 ++ [⟨LoopTail.advanced, ob.stop⟩]
    for (eq,i) in ob.postconditions.zipIdx do
      let rebased := Postconditions.inFrame (.local g) eq
      IO.println s!"post {i}: {(PreconditionSynthesis.established facts rebased).isSome} {prettyTerm rebased.left}"

end GuestTraceDebug
public def main (args : List String) : IO Unit := GuestTraceDebug.main args
