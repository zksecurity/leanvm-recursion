/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTrace
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowOccurrence
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemorySynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangeArgumentSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopEntrySynthesis

/-! Untrusted nested occurrence search constructs independently checked complete source traces. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceTraceSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The maximal nonjump prefix ends at the next actual control instruction or the stated enclosing bound. -/
def nonjumpCode (raw : Array Translation.Pinned.RawInstruction) (start stop : Nat) : List Instr :=
  ((raw.extract start stop).toList.takeWhile fun ins => ins.instruction.opcode != .jump).map (·.instruction)

/-- Construct a complete source trace from exact nested occurrence hints and independently checked scalar operations. -/
def body (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (entry stop : Nat) :
    Nat → Nat → FrameMap → List Equation → List Term → List Stmt → List FlowOccurrence →
      Option (SourceTrace.Certificate × SourceTrace.Result)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, start, map, premises, bases, statements, occurrences => do
    let code := nonjumpCode raw start stop
    if !code.isEmpty then
      let facts := extendFacts start code premises bases
      let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + code.length) map
        (addressClosure facts.1) facts.2 statements occurrences
      return (.consume code (.closure certificate), result)
    if statements.isEmpty then
      if start == stop then
        return (.done, ⟨start, [], premises, bases, some map⟩)
      let .jump condition destination frame ← raw[start]? | none
      let edge : JoinCertificate := ⟨[], condition, destination, frame,
        ← Derive.equality premises (.local (gpow condition)) (.constant 1),
        ← Derive.equality premises (.local (gpow destination)) (.constant (ofK (gpow stop))),
        ← Derive.equality premises (.local (gpow frame)) (.frame 1)⟩
      guard (checkJoin raw start stop premises bases edge)
      return (.edge stop edge, ⟨stop, [], premises, bases, some map⟩)
    let .node line _ finish bindings children :: remaining := occurrences | none
    let stmt :: rest := statements | none
    match stmt with
    | .assertLt actual _ _ =>
      guard (actual = line)
      let evidence ← RangeArgumentSynthesis.candidate ast premises map stmt
      let (certificate, result) ← body ast raw contracts loops entry stop fuel start map premises bases rest remaining
      pure (.exponentRange evidence certificate, result)
    | .return_ actual expressions =>
      guard (actual = line)
      let terms ← expressions.mapM (map.encode ast)
      let evidence ← terms.mapM (Synthesis.value premises)
      pure (.finish (.returned evidence), ⟨start, terms, premises, bases, none⟩)
    | .if_ actual eq a b yes no _ =>
      guard (actual = line)
      if let some x := map.integer ast a then
        if let some y := map.integer ast b then
          let (certificate, result) ← body ast raw contracts loops entry stop fuel start map premises bases
            ((if (x == y) == eq then yes else no) ++ rest) (children ++ remaining)
          return (.branch certificate, result)
      let .jump condition destination frame ← raw[start]? | none
      let options := (entry + finish) :: children.map (fun (.node _ begin _ _ _) => entry + begin)
      let target ← options.find? fun pc => (Derive.equality premises (.local (gpow destination))
        (.constant (ofK (gpow pc)))).isSome
      let provisional : BranchCertificate := ⟨[], condition, destination, frame, target,
        .xor (.premise 0), .premise 0, .premise 0⟩
      let facts := provisional.facts start premises bases
      let .scalar left ← map.encode ast a | none
      let .scalar right ← map.encode ast b | none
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
      let (zero, _) ← body ast raw contracts loops entry join fuel (start + 1) map facts.1 facts.2
        (if eq then yes else no) zeroNodes
      let (nonzero, _) ← body ast raw contracts loops entry join fuel target map facts.1 facts.2
        (if eq then no else yes) nonzeroNodes
      let (certificate, result) ← body ast raw contracts loops entry stop fuel join map facts.1 facts.2 rest remaining
      pure (.runtimeBranch setup join zero nonzero certificate, result)
    | .for_ actual _ _ _ _ =>
      guard (actual = line ∧ start + 1 = entry + finish)
      let loop ← LoopEntrySynthesis.candidate ast raw loops start map premises bases stmt
      let facts := loop.facts premises bases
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
      let .jump condition destination frame ← raw[start]? | none
      let provisional : MembershipCertificate := ⟨[], condition, destination, frame, .premise 0, .premise 0, .premise 0⟩
      let facts := provisional.facts start premises bases
      let .call _ _ [a, b] := stmt | none
      let .scalar left ← map.encode ast a | none
      let .scalar right ← map.encode ast b | none
      let membership := { provisional with
        zero := ← Derive.equality facts.1 (.local (gpow condition)) (.constant 0)
        left := ← Derive.equality facts.1 left (.local (gpow destination))
        right := ← Derive.equality facts.1 right (.local (gpow frame)) }
      guard (checkMembership ast raw start map premises bases stmt membership)
      let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + 1) map facts.1 facts.2 rest remaining
      pure (.membership membership certificate, result)
    | .call actual name args =>
      if name ∈ adviceNames then
        let clause ← Synthesis.clause ast premises map stmt ⟨line, bindings⟩
        let next ← checkFrameStep ast map premises stmt clause
        let (certificate, result) ← body ast raw contracts loops entry stop fuel start next premises bases rest remaining
        pure (.step clause certificate, result)
      else
        guard (actual = line)
        let f ← ast.function name
        if !f.inline then
          let call ← ContractSynthesis.candidate ast raw contracts start map premises bases name args
          let facts := call.facts start premises bases
          let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + call.code.length + 1) map
            facts.1 facts.2 rest remaining
          return (.runtimeCall call certificate, result)
        let parameters ← Synthesis.inlineParameters ast premises map f.params args
        let formal ← checkInlineParameters ast map premises f.params args parameters
        let specialized ← map.specialize ast f.params args f.body
        let (callee, returned) ← body ast raw contracts loops entry stop fuel start formal premises bases specialized children
        guard (returned.terms.length = f.returns.length)
        let (certificate, result) ← body ast raw contracts loops entry stop fuel returned.stop map returned.equations returned.bases rest remaining
        pure (.inlineCall parameters callee certificate, result)
    | _ =>
      if let some e := ContextStatement.expression stmt then
        if let some (context, name, args) := LoopSynthesis.context e then
          let nested := match context, stmt with | .hole, .let_ .. => false | _, _ => true
          if nested then
            let f ← ast.function name
            guard f.inline
            let parameters ← Synthesis.inlineParameters ast premises map f.params args
            let formal ← checkInlineParameters ast map premises f.params args parameters
            let specialized ← map.specialize ast f.params args f.body
            let (callee, returned) ← body ast raw contracts loops entry stop fuel start formal premises bases specialized children
            let [.scalar value] := returned.terms | none
            let actual ← context.encode ast map value e
            let evidence ← match stmt with
              | .let_ .. => do
                let [target] := bindings | none
                pure (ContextStatement.Evidence.binding target (← Synthesis.binding returned.equations (.scalar actual) target.location.term))
              | .store _ base index _ => do
                let target ← encodeStore ast map base index
                pure (ContextStatement.Evidence.store (← Derive.equality returned.equations target actual))
              | _ => none
            let next ← ContextStatement.check ast map returned.equations context value stmt evidence
            let (certificate, result) ← body ast raw contracts loops entry stop fuel returned.stop next returned.equations returned.bases rest remaining
            return (.inlineExpression context parameters callee evidence certificate, result)
      if let some (name, args, names) := inlineBinding stmt then
        if name ∉ ["const", "len", "addr", "f192", "hint_log2_ceil"] then
          let f ← ast.function name
          if !f.inline then
            let call ← ContractSynthesis.candidate ast raw contracts start map premises bases name args
            let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
            let facts := call.facts start premises bases
            let actual := ContractCalls.results (.local (gpow call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns
            guard (actual.length = bindings.length)
            let equations := facts.1 ++ resultFacts actual
            let proofs ← (actual.zip bindings).mapM fun (source, target) => Synthesis.binding equations source target.location.term
            let next ← checkInlineResults equations map names actual bindings proofs
            let (certificate, result) ← body ast raw contracts loops entry stop fuel (start + call.code.length + 1) next
              equations facts.2 rest remaining
            return (.runtimeBind call bindings proofs certificate, result)
          let parameters ← Synthesis.inlineParameters ast premises map f.params args
          let formal ← checkInlineParameters ast map premises f.params args parameters
          let specialized ← map.specialize ast f.params args f.body
          let (callee, returned) ← body ast raw contracts loops entry stop fuel start formal premises bases specialized children
          guard (returned.terms.length = f.returns.length ∧ returned.terms.length = bindings.length)
          let proofs ← (returned.terms.zip bindings).mapM fun (source, target) => Synthesis.binding returned.equations source target.location.term
          let next ← checkInlineResults returned.equations map names returned.terms bindings proofs
          let (certificate, result) ← body ast raw contracts loops entry stop fuel returned.stop next returned.equations returned.bases rest remaining
          return (.inlineBind parameters callee bindings proofs certificate, result)
      let clause ← Synthesis.clause ast premises map stmt ⟨line, bindings⟩
      let next ← checkFrameStep ast map premises stmt clause
      let (certificate, result) ← body ast raw contracts loops entry stop fuel start next premises bases rest remaining
      pure (.step clause certificate, result)

end LeanVmSecurity.Recursion.Translation.Dsl.SourceTraceSynthesis
