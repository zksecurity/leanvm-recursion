module
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTrace
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl LeanVmSecurity.Recursion.Translation.Dsl.SourceTrace
@[expose] public section
namespace GuestCheckDiagnostics
def check (ast : Ast) (raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (start : Nat)
    (map : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt) :
    SourceTrace.Certificate → Option Result
  | .done =>
    (show Option Result from do
      guard body.isEmpty
      pure ⟨start, [], premises, bases, some map⟩
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED done at {start} body={reprStr (body.head?)}"
      none
  | .finish certificate =>
    (show Option Result from do
      let terms ← checkStaticBody ast premises map body certificate
      pure ⟨start, terms, premises, bases, none⟩
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED finish at {start} body={reprStr (body.head?)}"
      none
  | .consume code certificate =>
    (show Option Result from do
      guard (checkInterval (Range.program raw) start code)
      let facts := extendFacts start code premises bases
      check ast raw contracts loops (start + code.length) map facts.1 facts.2 body certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED consume at {start} body={reprStr (body.head?)}"
      none
  | .demand instruction certificate =>
    (show Option Result from do
      guard (Demand.check raw start instruction)
      let facts := Demand.facts instruction premises bases
      check ast raw contracts loops start map facts.1 facts.2 body certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED demand at {start} body={reprStr (body.head?)}"
      none
  | .observe code certificate =>
    (show Option Result from do
      guard (checkInterval (Range.program raw) start code)
      check ast raw contracts loops start map (Lookahead.facts start code premises) bases body certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED observe at {start} body={reprStr (body.head?)}"
      none
  | .closure certificate =>
    (show Option Result from check ast raw contracts loops start map (addressClosure premises) bases body certificate

    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED closure at {start} body={reprStr (body.head?)}"
      none
  | .imageClosure certificate =>
    (show Option Result from check ast raw contracts loops start map (AddressPowers.facts premises) bases body certificate

    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED imageClosure at {start} body={reprStr (body.head?)}"
      none
  | .fixedRead evidence certificate => do
    guard (BoundedRead.check premises evidence)
    check ast raw contracts loops start map (premises ++ [BoundedRead.equation evidence.target]) bases body certificate
  | .paths equations proof certificate => do
    guard (PathObservation.check raw contracts equations start (.frame 1) premises proof)
    check ast raw contracts loops start map (premises ++ equations) bases body certificate
  | .childDigest evidence certificate => do
    let extra ← ChildDigestObservation.check raw start premises evidence
    check ast raw contracts loops start map (premises ++ [extra]) bases body certificate
  | .openingBounds evidence leading certificate => do
    let (pointer, _) ← OpeningFacts.check ast map premises evidence
    guard (SyntaxEquality.statements (body.take 4) GuestReader.OpeningBounds.fragment)
    let observed ← check ast raw contracts loops start map premises bases (body.take 4) leading
    let next ← observed.finalMap
    check ast raw contracts loops observed.stop next (observed.equations ++ OpeningFacts.equations pointer)
      observed.bases (body.drop 4) certificate
  | .baseTransport evidence certificate =>
    (show Option Result from do
      guard (BaseTransport.check premises bases evidence)
      check ast raw contracts loops start map premises (bases ++ [evidence.target]) body certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED baseTransport at {start} body={reprStr (body.head?)}"
      none
  | .step clause certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let next ← checkFrameStep ast map premises stmt clause
      check ast raw contracts loops start next premises bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED step at {start} body={reprStr (body.head?)}"
      none
  | .exponentRange evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      guard (RangeArgument.check ast map premises stmt evidence)
      check ast raw contracts loops start map (RangeArgument.facts ast map premises stmt evidence) bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED exponentRange at {start} body={reprStr (body.head?)}"
      none
  | .duplex instruction evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let facts ← DuplexStep.check ast raw start map premises stmt instruction evidence
      check ast raw contracts loops (start + 1) map facts bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED duplex at {start} body={reprStr (body.head?)}"
      none
  | .fullDuplex instruction evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let facts ← FullDuplexStep.check ast raw start map premises stmt instruction evidence
      check ast raw contracts loops (start + 1) map facts bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED fullDuplex at {start} body={reprStr (body.head?)}"
      none
  | .hash64 instruction copies evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let facts ← Hash64Step.check ast raw start map premises stmt instruction copies evidence
      check ast raw contracts loops (start + 1 + copies.length) map facts bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED hash64 at {start} body={reprStr (body.head?)}"
      none
  | .hashShort instruction copies evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let facts ← HashShortStep.check ast raw start map premises stmt instruction copies evidence
      check ast raw contracts loops (start + 1 + copies.length) map facts bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED hashShort at {start} body={reprStr (body.head?)}"
      none
  | .hashTail instruction copies evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let facts ← HashTailStep.check ast raw start map premises stmt instruction copies evidence
      check ast raw contracts loops (start + 1 + copies.length) map facts bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED hashTail at {start} body={reprStr (body.head?)}"
      none
  | .emptySponge instruction copies evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let facts ← EmptySpongeStep.check ast raw start map premises stmt instruction copies evidence
      check ast raw contracts loops (start + 1 + copies.length) map facts bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED emptySponge at {start} body={reprStr (body.head?)}"
      none
  | .wholeSponge code evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let facts ← WholeSpongeStep.check ast raw start map premises stmt code evidence
      check ast raw contracts loops (start + code.length) map facts bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED wholeSponge at {start} body={reprStr (body.head?)}"
      none
  | .counterHash code evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let facts ← CounterHashStep.check ast raw start map premises stmt code evidence
      check ast raw contracts loops (start + code.length) map facts bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED counterHash at {start} body={reprStr (body.head?)}"
      none
  | .inlineDispatch setup join targets next evidence branches certificate =>
    (show Option Result from do
      let .match_ _ selected expression arms :: rest := body | none
      let names ← InlineDispatch.names selected
      guard (InlineDispatch.check ast raw start map premises expression arms.length setup)
      guard ((arms.zipIdx).all fun (expression, i) => (do
        let .call name args := expression | none
        let f ← ast.function name
        guard f.inline
        let formal ← checkInlineParameters ast map premises f.params args (evidence i).parameters
        let specialized ← map.specialize ast f.params args f.body
        let actual ← check ast raw contracts loops (setup.target i) formal premises bases specialized (branches i)
        guard (actual.finalMap = none ∧ actual.terms.length = f.returns.length)
        guard ((evidence i).join.check raw actual.stop join actual.equations actual.bases)
        let facts := extendFacts actual.stop (evidence i).join.code actual.equations actual.bases
        let found ← checkInlineResults facts.1 map names actual.terms targets (evidence i).results
        guard (found = next)
        pure () : Option Unit).isSome)
      check ast raw contracts loops join next (premises ++ inlineResultFacts targets) bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED inlineDispatch at {start} body={reprStr (body.head?)}"
      none
  | .chainedDispatch setup stages join branches certificate =>
    (show Option Result from do
      let first :: _ := stages | none
      let .match_ _ _ expression arms :: _ := body | none
      guard (InlineDispatch.check ast raw start map premises expression arms.length setup)
      guard ((List.range arms.length).all fun i => setup.target i == first.target i)
      let checkedBody : ChainedDispatch.BodyChecker := fun index arm cursor formal equations memberships statements =>
        (check ast raw contracts loops cursor formal equations memberships statements (branches index arm)).bind Result.returned
      let result ← ChainedDispatch.check ast raw checkedBody join 0 map premises bases stages (body.take stages.length)
      check ast raw contracts loops join result.map result.equations bases (body.drop stages.length) certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED chainedDispatch at {start} body={reprStr (body.head?)}"
      none
  | .membership membership certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      guard (checkMembership ast raw start map premises bases stmt membership)
      let facts := membership.facts start premises bases
      check ast raw contracts loops (start + membership.code.length + 1) map facts.1 facts.2 rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED membership at {start} body={reprStr (body.head?)}"
      none
  | .runtimeCall call certificate =>
    (show Option Result from do
      let .call _ name args :: rest := body | none
      let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
      let facts := call.established contract start premises bases
      check ast raw contracts loops (start + call.code.length + 1) map facts.1 facts.2 rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED runtimeCall at {start} body={reprStr (body.head?)}"
      none
  | .runtimeBind call copies targets proofs certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let (name, args, names) ← inlineBinding stmt
      guard (map.integer ast (.call name args) = none)
      let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
      let afterCall := start + call.code.length + 1
      guard (checkInterval (Range.program raw) afterCall copies)
      let callFacts := call.established contract start premises bases
      let facts := extendFacts afterCall copies callFacts.1 callFacts.2
      let actual := ContractCalls.results (.local (gpow call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns
      let equations := facts.1 ++ resultFacts actual
      let next ← checkInlineResults equations map names actual targets proofs
      check ast raw contracts loops (afterCall + copies.length) next equations facts.2 rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED runtimeBind at {start} body={reprStr (body.head?)}"
      none
  | .runtimeExpression context call copies evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let e ← ContextStatement.expression stmt
      let (name, args) ← context.select e
      let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
      let afterCall := start + call.code.length + 1
      guard (checkInterval (Range.program raw) afterCall copies)
      let callFacts := call.established contract start premises bases
      let facts := extendFacts afterCall copies callFacts.1 callFacts.2
      let [.scalar returned] := ContractCalls.results (.local (gpow call.frame))
        (2 + contract.home.argumentCells) contract.home.source.returns | none
      let next ← ContextStatement.check ast map facts.1 context returned stmt evidence
      check ast raw contracts loops (afterCall + copies.length) next facts.1 facts.2 rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED runtimeExpression at {start} body={reprStr (body.head?)}"
      none
  | .matchDispatch evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      guard (MatchDispatch.check ast raw contracts start map premises bases stmt evidence)
      check ast raw contracts loops (start + 1 + evidence.copies.length) evidence.next ((premises ++ (prefixFacts (start + 1) evidence.copies).1) ++ resultFacts evidence.terms) bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED matchDispatch at {start} body={reprStr (body.head?)}"
      none
  | .runtimeLoop entry certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let (contract, _) ← LoopEntry.check ast raw loops start map premises bases stmt entry
      let facts := entry.established contract premises bases
      check ast raw contracts loops (start + 1) map facts.1 facts.2 rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED runtimeLoop at {start} body={reprStr (body.head?)}"
      none
  | .edge target certificate =>
    (show Option Result from do
      guard body.isEmpty
      guard (checkJoin raw start target premises bases certificate)
      let facts := extendFacts start certificate.code premises bases
      pure ⟨target, [], facts.1, facts.2, some map⟩
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED edge at {start} body={reprStr (body.head?)}"
      none
  | .runtimeBranch setup join exports zeroCertificate nonzeroCertificate certificate =>
    (show Option Result from do
      let .if_ _ eq a b yes no false :: rest := body | none
      let _ ← checkBranch ast raw start map premises bases a b setup
      let facts := setup.facts start premises bases
      let zero ← check ast raw contracts loops (start + setup.code.length + 1) map (facts.1 ++ [BranchFacts.equation setup.condition true]) facts.2
        (if eq then yes else no) zeroCertificate
      guard (zero.stop = join ∧ zero.finalMap.isSome)
      let nonzero ← check ast raw contracts loops setup.target map (facts.1 ++ [BranchFacts.equation setup.condition false]) facts.2
        (if eq then no else yes) nonzeroCertificate
      guard (nonzero.stop = join ∧ nonzero.finalMap.isSome)
      guard (BranchFacts.check zero.equations exports.equations exports.zero)
      guard (BranchFacts.check nonzero.equations exports.equations exports.nonzero)
      check ast raw contracts loops join map (facts.1 ++ exports.equations) facts.2 rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED runtimeBranch at {start} body={reprStr (body.head?)}"
      none
  | .branch certificate =>
    (show Option Result from do
      let .if_ _ eq a b yes no _ :: rest := body | none
      let x ← map.integer ast a
      let y ← map.integer ast b
      check ast raw contracts loops start map premises bases ((if (x == y) == eq then yes else no) ++ rest) certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED branch at {start} body={reprStr (body.head?)}"
      none
  | .unroll certificate =>
    (show Option Result from do
      let .unroll _ name lo hi inner :: rest := body | none
      let l ← map.integer ast lo
      let h ← map.integer ast hi
      guard (l ≤ h)
      check ast raw contracts loops start map premises bases (unrollBody name inner l (h - l) ++ rest) certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED unroll at {start} body={reprStr (body.head?)}"
      none
  | .inlineCall parameters callee certificate =>
    (show Option Result from do
      let .call _ name args :: rest := body | none
      let f ← ast.function name
      guard f.inline
      let formal ← checkInlineParameters ast map premises f.params args parameters
      let specialized ← map.specialize ast f.params args f.body
      let actual ← check ast raw contracts loops start formal premises bases specialized callee
      guard (actual.finalMap = none ∧ actual.terms.length = f.returns.length)
      check ast raw contracts loops actual.stop map actual.equations actual.bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED inlineCall at {start} body={reprStr (body.head?)}"
      none
  | .inlineExpression context parameters callee evidence certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let e ← ContextStatement.expression stmt
      let (name, args) ← context.select e
      let f ← ast.function name
      guard (f.inline ∧ f.returns = [.scalar])
      let formal ← checkInlineParameters ast map premises f.params args parameters
      let specialized ← map.specialize ast f.params args f.body
      let actual ← check ast raw contracts loops start formal premises bases specialized callee
      guard (actual.finalMap = none)
      let [.scalar returned] := actual.terms | none
      let next ← ContextStatement.check ast map actual.equations context returned stmt evidence
      check ast raw contracts loops actual.stop next actual.equations actual.bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED inlineExpression at {start} body={reprStr (body.head?)}"
      none
  | .inlineBind parameters callee targets proofs certificate =>
    (show Option Result from do
      let stmt :: rest := body | none
      let (name, args, names) ← inlineBinding stmt
      guard (map.integer ast (.call name args) = none)
      let f ← ast.function name
      guard f.inline
      let formal ← checkInlineParameters ast map premises f.params args parameters
      let specialized ← map.specialize ast f.params args f.body
      let actual ← check ast raw contracts loops start formal premises bases specialized callee
      guard (actual.finalMap = none ∧ actual.terms.length = f.returns.length)
      let next ← checkInlineResults actual.equations map names actual.terms targets proofs
      check ast raw contracts loops actual.stop next actual.equations actual.bases rest certificate
    ).orElse fun _ => do
      dbg_trace "SOURCE CHECK FAILED inlineBind at {start} body={reprStr (body.head?)}"
      none

end GuestCheckDiagnostics
