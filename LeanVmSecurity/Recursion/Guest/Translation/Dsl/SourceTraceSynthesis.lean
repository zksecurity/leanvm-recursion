/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservationSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BoundedReadSynthesis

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
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ChainedDispatchSynthesis

/-! Untrusted nested occurrence search constructs independently checked complete source traces. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceTraceSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Const expansion reserves search work for source clauses that emit no bytecode. -/
def workBudget (instructions : Nat) : Nat := 10000 * (instructions + 1)

/-- The scalar prefix ends at the next control instruction, precompile or enclosing bound. -/
def nonjumpCode (raw : Array Translation.Pinned.RawInstruction) (start stop : Nat) : List Instr := Id.run do
  let mut code := #[]
  for cursor in [start:stop] do
    let some instruction := raw[cursor]? | break
    if instruction.instruction.opcode == .jump || instruction.instruction.opcode == .keccak then break
    code := code.push instruction.instruction
  return code.toList

/-- A child-call observation selects only direct literal edges and already indexed argument definitions. -/
def childDigestEvidence (raw : Array Translation.Pinned.RawInstruction) (start : Nat)
    (premises : List Equation) (index : DerivationIndex) : Option ChildDigestObservation.Evidence := do
  let .jump condition destination frame ← raw[start]? | none
  let literal (offset : Nat) (value : E) : Option EqualityProof :=
    (index.originalPaths.getD (.local (gpow offset)) []).findSome? fun (term, proof) =>
      if term == .constant value then some proof else none
  let evidence : ChildDigestObservation.Evidence := ⟨condition, destination, frame,
    ← literal condition 1, ← literal destination (ofK (gpow 58481)),
    ← index.reflexive (.load (.local (gpow frame)) (gpow 3)),
    ← index.reflexive (.load (.local (gpow frame)) (gpow 6))⟩
  guard ((ChildDigestObservation.check raw start premises evidence).isSome)
  pure evidence

/-- The original opening prefix uses existing demanded pointers and shared-table equations. -/
def openingEvidence (ast : Ast) (map : FrameMap) (premises : List Equation)
    (index : DerivationIndex) : Option OpeningFacts.Evidence := do
  let pointer ← OpeningFacts.scalarBinding map "kappa_base"
  let squares ← OpeningFacts.scalarBinding map "g_squares"
  let evidence : OpeningFacts.Evidence := ⟨← index.reflexive pointer, ← index.reflexive squares,
    ← (RankTable.equations squares).mapM (PreconditionSynthesis.establishedIndexed premises index)⟩
  guard ((OpeningFacts.check ast map premises evidence).isSome)
  pure evidence

/-- Select advisory body locations after nested scalar arguments have their own complete certificates. -/
def bodyHints (statements : List Stmt) (hints : List FlowOccurrence) : List FlowOccurrence :=
  let line := statements.head?.map fun statement => match statement with
    | .let_ n .. | .letTuple n .. | .letHintWitness n .. | .assertEq n .. | .assertNe n ..
    | .assertLt n .. | .call n .. | .hintWitness n .. | .print n .. | .if_ n .. | .match_ n ..
    | .store n .. | .for_ n .. | .unroll n .. | .callIfNe n .. | .return_ n .. => n
  hints.dropWhile fun (.node actual _ _ _ _) => line != some actual

namespace Indexed

/-- Consecutive source clauses share the index for their exact original instruction premises. -/
abbrev SearchCache := Option (List Equation × DerivationIndex)

/-- Pure failed candidates lift into finite memoized search without supplying additional premises. -/
instance : MonadLift Option (OptionT (StateM SearchCache)) := ⟨fun action => OptionT.mk (pure action)⟩

/-- Premise comparison checks exact ordered endpoints without allocating a zipped copy. -/
def equationsEqual : List Equation → List Equation → Bool
  | [], [] => true
  | a :: rest, b :: remaining => a.left == b.left && a.right == b.right && equationsEqual rest remaining
  | _, _ => false

/-- The exact premise comparator accepts every identical list. -/
theorem equationsEqual_refl (equations : List Equation) : equationsEqual equations equations = true := by
  induction equations with
  | nil => rfl
  | cons equation rest ih => simp only [equationsEqual, beq_self_eq_true, Bool.true_and, ih]

/-- Lean's proved pointer-equality shortcut preserves the exact structural comparison of shared premise lists. -/
def samePremises (a b : List Equation) : Bool :=
  withPtrEq a b (fun _ => equationsEqual a b) (by intro same; subst b; exact equationsEqual_refl a)

/-- Exact premise-list comparison reuses only an index built for the same instruction equations. -/
def getIndex (premises : List Equation) : StateM SearchCache DerivationIndex := do
  if let some (previous, index) := ← get then
    if samePremises previous premises then return index
  let index := match ← get with
    | some (previous, index) =>
      let count := previous.length
      if samePremises previous (premises.take count) then
        Derive.extendPremises index count (premises.drop count) premises
      else Derive.searchIndex premises (Derive.defined premises)
    | none => Derive.searchIndex premises (Derive.defined premises)
  set (some (premises, index))
  return index

/-- Construct a complete source trace from exact nested occurrence hints and independently checked scalar operations. -/
def body (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (entry stop : Nat) :
    Nat → Nat → FrameMap → List Equation → List Term → List Stmt → List FlowOccurrence →
      OptionT (StateM SearchCache) (SourceTrace.Certificate × SourceTrace.Result)
  | 0, _, _, _, _, _, _ => failure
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
    if line == 3491 && !(statements.drop 4).isEmpty &&
        SyntaxEquality.statements (statements.take 4) GuestReader.OpeningBounds.fragment then
      let evidence ← openingEvidence ast map premises index
      let pointer ← OpeningFacts.scalarBinding map "kappa_base"
      let .node _ _ prefixFinish _ _ ← occurrences[3]?
      let prefixStop := entry + prefixFinish
      guard (start ≤ prefixStop ∧ prefixStop ≤ stop)
      let (leading, observed) ← body ast raw contracts loops entry prefixStop fuel start map premises bases
        (statements.take 4) (occurrences.take 4)
      let next ← observed.finalMap
      let (certificate, result) ← body ast raw contracts loops entry stop fuel observed.stop next
        (observed.equations ++ OpeningFacts.equations pointer) observed.bases
        (statements.drop 4) (occurrences.drop 4)
      return (.openingBounds evidence leading certificate, result)
    let invocation := (inlineBinding stmt).map (fun (name, args, _) => (name, args)) |>.orElse fun _ => match stmt with
      | .call _ name args => some (name, args)
      | _ => do
        let (_, name, args) ← (ContextStatement.expression stmt).bind LoopSynthesis.context
        pure (name, args)
    if let some (name, args) := invocation then
      if let some source := ast.function name then
        if !source.inline && name == "child_claim_list_digest" then
          if let some evidence := childDigestEvidence raw start premises index then
            let extra := ChildDigestObservation.equation evidence
            if !premises.any (fun old => old.left == extra.left && old.right == extra.right) then
              let (certificate, result) ← body ast raw contracts loops entry stop fuel start map
                (premises ++ [extra]) bases statements occurrences
              return (.childDigest evidence certificate, result)
        if !source.inline && name == "check_opening_terminal" then
          if let some goals := ContractSynthesis.requirements ast raw contracts start map premises name args then
            if !(goals.all fun equation => (PreconditionSynthesis.establishedIndexed premises index equation).isSome) then
              if let some goal := goals.find? (fun equation => (PreconditionSynthesis.establishedIndexed premises index equation).isNone) then
                if let some observation := PathObservationSynthesis.candidate (PathObservationSynthesis.context raw contracts) [goal] start premises then
                  let (certificate, result) ← body ast raw contracts loops entry stop fuel start map
                    (premises ++ [goal]) bases statements occurrences
                  return (.paths [goal] observation certificate, result)
    match stmt with
    | .assertLt actual _ _ =>
      guard (actual = line)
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
      let branchIndex ← getIndex facts.1
      let (zero, zeroResult) ← body ast raw contracts loops entry join fuel (start + 1) map
        (facts.1 ++ [BranchFacts.equation condition true]) facts.2 (if eq then yes else no) zeroNodes
      set (some (facts.1, branchIndex))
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
            let (certificate, returned) ← ((body ast raw contracts loops entry armStop fuel cursor formal equations memberships specialized hints).run).run'
              (some (premises, index))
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
      let evidence ← MatchDispatchSynthesis.candidate ast raw contracts start copies map premises bases stmt bindings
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
      let loop ← LoopEntrySynthesis.candidate ast raw loops start map premises bases stmt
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
        let (code, evidence, facts) ← WholeSpongeSynthesis.candidate ast raw start (entry + finish) map premises stmt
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
          let call ← ContractSynthesis.candidate ast raw contracts start map premises bases name args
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
              let call ← ContractSynthesis.candidate ast raw contracts start map premises bases name args
              let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
              let afterCall := start + call.code.length + 1
              let copies := nonjumpCode raw afterCall stop
              let callFacts := call.established contract start premises bases
              let facts := extendFacts afterCall copies callFacts.1 callFacts.2
              let [.scalar value] := ContractCalls.results (.local (gpow call.frame))
                (2 + contract.home.argumentCells) contract.home.source.returns | failure
              let actual ← context.encode ast map value e
              let callIndex ← getIndex facts.1
              let evidence ← match stmt with
                | .let_ .. => do
                  let [target] := bindings | failure
                  pure (ContextStatement.Evidence.binding target (← Synthesis.Indexed.binding facts.1 callIndex (.scalar actual) target.location.term))
                | .store _ base offset _ => do
                  let target ← encodeStore ast map base offset
                  pure (ContextStatement.Evidence.store (← Derive.equalityIndexed facts.1 callIndex target actual))
                | .assertEq .. => pure (.assertion (← Derive.equalityIndexed facts.1 callIndex actual (.constant 0)))
                | _ => failure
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
            let returnedIndex ← getIndex returned.equations
            let evidence ← match stmt with
              | .let_ .. => do
                let [target] := bindings | failure
                pure (ContextStatement.Evidence.binding target (← Synthesis.Indexed.binding returned.equations returnedIndex (.scalar actual) target.location.term))
              | .store _ base index _ => do
                let target ← encodeStore ast map base index
                pure (ContextStatement.Evidence.store (← Derive.equalityIndexed returned.equations returnedIndex target actual))
              | .assertEq .. => pure (.assertion (← Derive.equalityIndexed returned.equations returnedIndex actual (.constant 0)))
              | _ => failure
            let next ← ContextStatement.check ast map returned.equations context value stmt evidence
            let (certificate, result) ← body ast raw contracts loops entry stop fuel returned.stop next returned.equations returned.bases rest remaining
            return (.inlineExpression context parameters callee evidence certificate, result)
      if let some (name, args, names) := inlineBinding stmt then
        if name ∉ ["const", "len", "addr", "f192", "hint_log2_ceil"] then
          let f ← ast.function name
          if !f.inline then
            let call ← ContractSynthesis.candidate ast raw contracts start map premises bases name args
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
          let returnedIndex ← getIndex returned.equations
          let proofs ← (returned.terms.zip bindings).mapM fun (source, target) => Synthesis.Indexed.binding returned.equations returnedIndex source target.location.term
          let next ← checkInlineResults returned.equations map names returned.terms bindings proofs
          let (certificate, result) ← body ast raw contracts loops entry stop fuel returned.stop next returned.equations returned.bases rest remaining
          return (.inlineBind parameters callee bindings proofs certificate, result)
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

end LeanVmSecurity.Recursion.Translation.Dsl.SourceTraceSynthesis
