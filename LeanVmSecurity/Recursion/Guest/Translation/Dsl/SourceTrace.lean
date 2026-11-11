/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ResultFacts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContextStatement
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopEntry
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangeArgument
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FullDuplexStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Hash64Step
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.HashShortStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.HashTailStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EmptySpongeStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterHashStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.WholeSpongeStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Lookahead
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MatchDispatch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.InlineDispatch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ChainedDispatch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Demand
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BaseTransport
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressPowers
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BoundedRead
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.BranchFacts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PathObservation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ChildDigestObservation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.OpeningFacts

/-! Compositional source bodies retain exact instruction cursors through inline scopes and membership jumps. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceTrace
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A source-body result retains its exact VM cursor, symbolic returns and established instruction facts. -/
structure Result where
  /-- The first instruction after the checked source body. -/
  stop : Nat
  /-- Every returned source value in order. -/
  terms : List ValueTerm
  /-- Equalities established along the executed path. -/
  equations : List Equation
  /-- Base-field facts established along the executed path. -/
  bases : List Term
  /-- Fallthrough retains the complete final environment; returns retain the result tuple. -/
  finalMap : Option FrameMap := none

/-- The exact source outcome retains either its returned tuple or its complete fallthrough environment. -/
def Result.Holds (result : Result) (read : K → Option E) (fp : K) (outcome : Outcome) : Prop :=
  match result.finalMap with
  | none => ∃ values, outcome = .returned values ∧ valueTuple read fp result.terms = some values
  | some map => ∃ env, outcome = .next env ∧ map.Represents env read fp

/-- Returned arm conversion rejects fallthrough scopes before exporting the exact original result. -/
def Result.returned (result : Result) : Option ChainedDispatch.Returned := do
  guard (result.finalMap = none)
  pure ⟨result.stop, result.terms, result.equations, result.bases⟩

/-- A finite source-body certificate checks real instruction prefixes and nested inline scopes. -/
inductive Certificate where
  /-- Finish an empty fallthrough source block at its exact VM cursor. -/
  | done
  /-- Finish with a complete static source derivation under the established facts. -/
  | finish (certificate : StaticCertificate)
  /-- Consume the exact nonjump prefix before continuing at its successor cursor. -/
  | consume (code : List Instr) (rest : Certificate)
  /-- Anticipate only the demanded reads of the exact next unavoidable instruction. -/
  | demand (instruction : Instr) (rest : Certificate)
  /-- Observe exact unavoidable nonjump instruction and permutation facts without advancing the cursor. -/
  | observe (code : List Instr) (rest : Certificate)
  /-- Append only proved address and zero-sum consequences of established instruction facts. -/
  | closure (rest : Certificate)
  /-- Derive pointer-group facts only from actual accesses in the bounded committed image. -/
  | imageClosure (rest : Certificate)
  /-- Establish an exact fixed-cell read from a checked frame origin and an actual upper access. -/
  | fixedRead (evidence : BoundedRead.Certificate) (rest : Certificate)
  /-- Observe exact raw execution paths before using their independently established equations. -/
  | paths (equations : List Equation) (proof : PathObservation.Certificate) (rest : Certificate)
  /-- The actual pinned child call proves its conditional region requirement without a source premise. -/
  | childDigest (evidence : ChildDigestObservation.Evidence) (rest : Certificate)
  /-- Execute the exact original placement and size prefix, then retain its proved column bounds. -/
  | openingBounds (evidence : OpeningFacts.Evidence) (leading rest : Certificate)
  /-- Transport base-field membership along an independently checked defined equality. -/
  | baseTransport (evidence : BaseTransport.Certificate) (rest : Certificate)
  /-- Check one source statement without consuming additional instructions. -/
  | step (clause : FrameClause) (rest : Certificate)
  /-- Check an exact exponent assertion through the actual bounded memory image. -/
  | exponentRange (evidence : RangeArgument.Evidence) (rest : Certificate)
  /-- Execute the exact short overwrite-duplex precompile with all omitted zeros checked. -/
  | duplex (instruction : Instr) (evidence : Duplex.Certificate) (rest : Certificate)
  /-- Execute an overwrite duplex with all eight rate words explicitly supplied by the source. -/
  | fullDuplex (instruction : Instr) (evidence : FullDuplex.Certificate) (rest : Certificate)
  /-- Execute a complete four-word byte hash with every fixed padding cell checked. -/
  | hash64 (instruction : Instr) (copies : List Instr) (evidence : Hash64.Certificate) (rest : Certificate)
  /-- Execute a byte-counted hash with every source zero and fixed padding cell checked. -/
  | hashShort (instruction : Instr) (copies : List Instr) (evidence : HashShort.Certificate) (rest : Certificate)
  /-- Byte-counted tail hashes retain every source word and exact fixed zero suffix. -/
  | hashTail (instruction : Instr) (copies : List Instr) (evidence : HashTail.Certificate) (rest : Certificate)
  /-- Finalize an empty source message with its exact prior state and padding. -/
  | emptySponge (instruction : Instr) (copies : List Instr) (evidence : EmptySponge.Certificate) (rest : Certificate)
  /-- Execute every block of a complete source sponge with exact source words and lane bindings. -/
  | wholeSponge (code : List Instr) (evidence : WholeSponge.Certificate) (rest : Certificate)
  /-- A byte-counted counter hash retains every original source word and physical block. -/
  | counterHash (code : List Instr) (evidence : CounterHash.Certificate) (rest : Certificate)
  /-- Consume an actual untaken membership jump. -/
  | membership (certificate : MembershipCertificate) (rest : Certificate)
  /-- Execute a statement call through a previously checked complete callee contract. -/
  | runtimeCall (call : ContractCalls.Certificate) (rest : Certificate)
  /-- Bind every ABI result of a previously checked complete callee contract. -/
  | runtimeBind (call : ContractCalls.Certificate) (copies : List Instr) (targets : List Compiler.FrameBinding)
      (proofs : List ValueEvidence) (rest : Certificate)
  /-- Reconstruct a scalar contracted call inside its exact enclosing binding or store. -/
  | runtimeExpression (context : ScalarContext) (call : ContractCalls.Certificate) (copies : List Instr)
      (evidence : ContextStatement.Evidence) (rest : Certificate)
  /-- Execute every possible initialized-table arm through its checked callee and exact target bindings. -/
  | matchDispatch (evidence : MatchDispatch.Certificate) (rest : Certificate)
  /-- Check all same-frame inline switch arms and their exact common result bindings. -/
  | inlineDispatch (setup : InlineDispatch.Certificate) (join : Nat) (targets : List Compiler.FrameBinding)
      (next : FrameMap) (evidence : Nat → InlineDispatch.ArmEvidence) (branches : Nat → Certificate) (rest : Certificate)
  /-- Check each arm of successive inline matches once, retaining every actual next-table footer. -/
  | chainedDispatch (setup : InlineDispatch.Certificate) (stages : List ChainedDispatch.Stage) (join : Nat)
      (branches : Nat → Nat → Certificate) (rest : Certificate)
  /-- Execute a complete source loop through a checked helper entry and its exact cutpoint contract. -/
  | runtimeLoop (entry : LoopEntry.Certificate) (rest : Certificate)
  /-- Finish a fallthrough arm through an exact unconditional same-frame edge. -/
  | edge (target : Nat) (certificate : JoinCertificate)
  /-- Check both runtime arms to one exact scoped join before the enclosing continuation. -/
  | runtimeBranch (setup : BranchCertificate) (join : Nat) (exports : BranchFacts.Exports) (zeroArm nonzeroArm rest : Certificate)
  /-- Expand a statically selected branch. -/
  | branch (rest : Certificate)
  /-- Expand every iteration of a static unroll. -/
  | unroll (rest : Certificate)
  /-- Check a complete inline statement call and restore its caller scope. -/
  | inlineCall (parameters : List InlineParameterEvidence) (callee rest : Certificate)
  /-- Reconstruct a scalar inline call inside the exact original binding or store expression. -/
  | inlineExpression (context : ScalarContext) (parameters : List InlineParameterEvidence) (callee : Certificate)
      (evidence : ContextStatement.Evidence) (rest : Certificate)
  /-- Bind all results of a complete inline invocation at the exact caller destinations. -/
  | inlineBind (parameters : List InlineParameterEvidence) (callee : Certificate)
      (targets : List Compiler.FrameBinding) (proofs : List ValueEvidence) (rest : Certificate)

/-- Check a complete source body while carrying its precise instruction cursor and established facts. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (start : Nat)
    (map : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt) :
    Certificate → Option Result
  | .done => do
    guard body.isEmpty
    pure ⟨start, [], premises, bases, some map⟩
  | .finish certificate => do
    let terms ← checkStaticBody ast premises map body certificate
    pure ⟨start, terms, premises, bases, none⟩
  | .consume code certificate => do
    guard (checkInterval (Range.program raw) start code)
    let facts := extendFacts start code premises bases
    check ast raw contracts loops (start + code.length) map facts.1 facts.2 body certificate
  | .demand instruction certificate => do
    guard (Demand.check raw start instruction)
    let facts := Demand.facts instruction premises bases
    check ast raw contracts loops start map facts.1 facts.2 body certificate
  | .observe code certificate => do
    guard (checkInterval (Range.program raw) start code)
    check ast raw contracts loops start map (Lookahead.facts start code premises) bases body certificate
  | .closure certificate => check ast raw contracts loops start map (addressClosure premises) bases body certificate
  | .imageClosure certificate => check ast raw contracts loops start map (AddressPowers.facts premises) bases body certificate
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
    check ast raw contracts loops observed.stop next
      (observed.equations ++ OpeningFacts.equations pointer) observed.bases (body.drop 4) certificate
  | .baseTransport evidence certificate => do
    guard (BaseTransport.check premises bases evidence)
    check ast raw contracts loops start map premises (bases ++ [evidence.target]) body certificate
  | .step clause certificate => do
    let stmt :: rest := body | none
    let next ← checkFrameStep ast map premises stmt clause
    check ast raw contracts loops start next premises bases rest certificate
  | .exponentRange evidence certificate => do
    let stmt :: rest := body | none
    guard (RangeArgument.check ast map premises stmt evidence)
    check ast raw contracts loops start map (RangeArgument.facts ast map premises stmt evidence) bases rest certificate
  | .duplex instruction evidence certificate => do
    let stmt :: rest := body | none
    let facts ← DuplexStep.check ast raw start map premises stmt instruction evidence
    check ast raw contracts loops (start + 1) map facts bases rest certificate
  | .fullDuplex instruction evidence certificate => do
    let stmt :: rest := body | none
    let facts ← FullDuplexStep.check ast raw start map premises stmt instruction evidence
    check ast raw contracts loops (start + 1) map facts bases rest certificate
  | .hash64 instruction copies evidence certificate => do
    let stmt :: rest := body | none
    let facts ← Hash64Step.check ast raw start map premises stmt instruction copies evidence
    check ast raw contracts loops (start + 1 + copies.length) map facts bases rest certificate
  | .hashShort instruction copies evidence certificate => do
    let stmt :: rest := body | none
    let facts ← HashShortStep.check ast raw start map premises stmt instruction copies evidence
    check ast raw contracts loops (start + 1 + copies.length) map facts bases rest certificate
  | .hashTail instruction copies evidence certificate => do
    let stmt :: rest := body | none
    let facts ← HashTailStep.check ast raw start map premises stmt instruction copies evidence
    check ast raw contracts loops (start + 1 + copies.length) map facts bases rest certificate
  | .emptySponge instruction copies evidence certificate => do
    let stmt :: rest := body | none
    let facts ← EmptySpongeStep.check ast raw start map premises stmt instruction copies evidence
    check ast raw contracts loops (start + 1 + copies.length) map facts bases rest certificate
  | .wholeSponge code evidence certificate => do
    let stmt :: rest := body | none
    let facts ← WholeSpongeStep.check ast raw start map premises stmt code evidence
    check ast raw contracts loops (start + code.length) map facts bases rest certificate
  | .counterHash code evidence certificate => do
    let stmt :: rest := body | none
    let facts ← CounterHashStep.check ast raw start map premises stmt code evidence
    check ast raw contracts loops (start + code.length) map facts bases rest certificate
  | .inlineDispatch setup join targets next evidence branches certificate => do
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
  | .chainedDispatch setup stages join branches certificate => do
    let first :: _ := stages | none
    let .match_ _ _ expression arms :: _ := body | none
    guard (InlineDispatch.check ast raw start map premises expression arms.length setup)
    guard ((List.range arms.length).all fun i => setup.target i == first.target i)
    let checkedBody : ChainedDispatch.BodyChecker := fun index arm cursor formal equations memberships statements =>
      (check ast raw contracts loops cursor formal equations memberships statements (branches index arm)).bind Result.returned
    let result ← ChainedDispatch.check ast raw checkedBody join 0 map premises bases stages (body.take stages.length)
    check ast raw contracts loops join result.map result.equations bases (body.drop stages.length) certificate
  | .membership membership certificate => do
    let stmt :: rest := body | none
    guard (checkMembership ast raw start map premises bases stmt membership)
    let facts := membership.facts start premises bases
    check ast raw contracts loops (start + membership.code.length + 1) map facts.1 facts.2 rest certificate
  | .runtimeCall call certificate => do
    let .call _ name args :: rest := body | none
    let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
    let facts := call.established contract start premises bases
    check ast raw contracts loops (start + call.code.length + 1) map facts.1 facts.2 rest certificate
  | .runtimeBind call copies targets proofs certificate => do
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
  | .runtimeExpression context call copies evidence certificate => do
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
  | .matchDispatch evidence certificate => do
    let stmt :: rest := body | none
    guard (MatchDispatch.check ast raw contracts start map premises bases stmt evidence)
    check ast raw contracts loops (start + 1 + evidence.copies.length) evidence.next ((premises ++ (prefixFacts (start + 1) evidence.copies).1) ++ resultFacts evidence.terms) bases rest certificate
  | .runtimeLoop entry certificate => do
    let stmt :: rest := body | none
    let (contract, _) ← LoopEntry.check ast raw loops start map premises bases stmt entry
    let facts := entry.established contract premises bases
    check ast raw contracts loops (start + 1) map facts.1 facts.2 rest certificate
  | .edge target certificate => do
    guard body.isEmpty
    guard (checkJoin raw start target premises bases certificate)
    let facts := extendFacts start certificate.code premises bases
    pure ⟨target, [], facts.1, facts.2, some map⟩
  | .runtimeBranch setup join exports zeroCertificate nonzeroCertificate certificate => do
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
  | .branch certificate => do
    let .if_ _ eq a b yes no _ :: rest := body | none
    let x ← map.integer ast a
    let y ← map.integer ast b
    check ast raw contracts loops start map premises bases ((if (x == y) == eq then yes else no) ++ rest) certificate
  | .unroll certificate => do
    let .unroll _ name lo hi inner :: rest := body | none
    let l ← map.integer ast lo
    let h ← map.integer ast hi
    guard (l ≤ h)
    check ast raw contracts loops start map premises bases (unrollBody name inner l (h - l) ++ rest) certificate
  | .inlineCall parameters callee certificate => do
    let .call _ name args :: rest := body | none
    let f ← ast.function name
    guard f.inline
    let formal ← checkInlineParameters ast map premises f.params args parameters
    let specialized ← map.specialize ast f.params args f.body
    let actual ← check ast raw contracts loops start formal premises bases specialized callee
    guard (actual.finalMap = none ∧ actual.terms.length = f.returns.length)
    check ast raw contracts loops actual.stop map actual.equations actual.bases rest certificate
  | .inlineExpression context parameters callee evidence certificate => do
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
  | .inlineBind parameters callee targets proofs certificate => do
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

/-- An accepted body returns its exact source values and a same-frame VM continuation with all exported facts valid. -/
def Correct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat)
    (map : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt) (result : Result) : Prop :=
  ∀ {κ : Nat} (image : MemImage κ), κ ≤ maxLogMem → GlobalInitialization.Facts raw image.read → ∀ (steps : Nat) (fp : K) (env : Env),
    map.Represents env image.read fp →
    (∀ eq ∈ premises, eq.Holds image.read fp) → (∀ term ∈ bases, BaseFact image.read fp term) →
    run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw)) →
    ∃ outcome remaining, Block ast image.read env body outcome ∧
      result.Holds image.read fp outcome ∧ remaining ≤ steps ∧
      (∀ eq ∈ result.equations, eq.Holds image.read fp) ∧
      (∀ term ∈ result.bases, BaseFact image.read fp term) ∧
      run (Range.program raw) image remaining ⟨gpow result.stop, fp⟩ = some (Regs.final (Range.program raw))

/-- Accepted source-body checking reconstructs every inline scope and actual membership step without changing the source semantics. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contractsSound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract) (certificate : Certificate)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term) (body : List Stmt) (result : Result)
    (checked : check ast raw contracts loops start map premises bases body certificate = some result) :
    Correct ast raw start map premises bases body result := by
  induction certificate generalizing start map premises bases body result with
  | done =>
    obtain ⟨empty, same⟩ := guard_some checked
    have nil : body = [] := List.isEmpty_iff.mp empty
    subst body
    cases same
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    exact ⟨.next env, steps, .nil, ⟨env, rfl, represented⟩, Nat.le_refl _, valid, baseValid, execution⟩
  | finish certificate =>
    obtain ⟨terms, sourceChecked, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    obtain ⟨values, source, tuple⟩ := checkStaticBody_sound ast premises image.read fp valid certificate
      map body env represented terms sourceChecked
    exact ⟨.returned values, steps, source, ⟨values, rfl, tuple⟩, Nat.le_refl _, valid, baseValid, execution⟩
  | consume code certificate ih =>
    obtain ⟨interval, restChecked⟩ := guard_some checked
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    have established := extendFacts_sound raw image start steps fp code premises bases valid baseValid interval execution
    obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code interval
    obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image code start steps fp before fetched execution
    obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
      ih _ map _ _ body result restChecked image memoryBound initialized restSteps fp env represented established.1 established.2 suffix
    exact ⟨values, remaining, source, tuple, by omega, equations, memberships, continuation⟩
  | demand instruction certificate ih =>
    obtain ⟨demandChecked, restChecked⟩ := guard_some checked
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    have established := Demand.sound raw start instruction premises bases demandChecked image steps fp valid baseValid execution
    exact ih start map _ _ body result restChecked image memoryBound initialized steps fp env represented established.1 established.2 execution
  | observe code certificate ih =>
    obtain ⟨interval, restChecked⟩ := guard_some checked
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    have established := Lookahead.sound raw start code premises interval image steps fp valid execution
    exact ih start map _ bases body result restChecked image memoryBound initialized steps fp env represented established baseValid execution
  | closure certificate ih =>
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    exact ih start map (addressClosure premises) bases body result checked image memoryBound initialized steps fp env represented
      (addressClosure_sound premises image.read fp valid) baseValid execution
  | imageClosure certificate ih =>
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    exact ih start map (AddressPowers.facts premises) bases body result checked image memoryBound initialized steps fp env represented
      (AddressPowers.sound premises image memoryBound fp valid) baseValid execution
  | fixedRead evidence certificate ih =>
    obtain ⟨accepted, restChecked⟩ := guard_some checked
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    have fresh := BoundedRead.sound premises evidence accepted image
      (Nat.lt_of_le_of_lt memoryBound (by decide)) fp valid
    have facts : ∀ equation ∈ premises ++ [BoundedRead.equation evidence.target], equation.Holds image.read fp := by
      intro equation member
      rcases List.mem_append.mp member with old | added
      · exact valid equation old
      · obtain rfl := List.mem_singleton.mp added
        exact fresh
    exact ih start map _ bases body result restChecked image memoryBound initialized steps fp env represented facts baseValid execution
  | paths equations proof certificate ih =>
    obtain ⟨accepted, restChecked⟩ := guard_some checked
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    have observed := PathObservation.check_sound ast raw contracts (by intro item member; exact contractsSound item (by simpa only [Array.mem_toList_iff] using member)) equations proof start (.frame 1) premises accepted
      image memoryBound initialized steps fp fp (by change some (ofK (fp * 1)) = _; rw [mul_one]) valid execution
    have facts : ∀ equation ∈ premises ++ equations, equation.Holds image.read fp := by
      intro equation member
      rcases List.mem_append.mp member with old | fresh
      · exact valid equation old
      · exact observed equation fresh
    exact ih start map _ bases body result restChecked image memoryBound initialized steps fp env represented facts baseValid execution
  | childDigest evidence certificate ih =>
    obtain ⟨extra, accepted, restChecked⟩ := Option.bind_eq_some_iff.mp checked
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    have fresh := ChildDigestObservation.check_sound raw start premises evidence extra accepted
      image memoryBound initialized steps fp valid execution
    have facts : ∀ equation ∈ premises ++ [extra], equation.Holds image.read fp := by
      intro equation member
      rcases List.mem_append.mp member with old | added
      · exact valid equation old
      · obtain rfl := List.mem_singleton.mp added
        exact fresh
    exact ih start map _ bases body result restChecked image memoryBound initialized steps fp env represented facts baseValid execution
  | openingBounds evidence leading certificate ihPrefix ihRest =>
    obtain ⟨inputs, inputsChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
    rcases inputs with ⟨pointer, squares⟩
    obtain ⟨sameBody, checked⟩ := guard_some checked
    have sameBody := (SyntaxEquality.statements_iff _ _).mp sameBody
    obtain ⟨observed, prefixChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨next, finalMap, restChecked⟩ := Option.bind_eq_some_iff.mp checked
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    obtain ⟨prefixOut, afterSteps, prefixSource, matched, prefixCount, prefixFacts, prefixBases, atEnd⟩ :=
      ihPrefix start map premises bases (body.take 4) observed prefixChecked
        image memoryBound initialized steps fp env represented valid baseValid execution
    obtain ⟨middle, sameOut, middleRepresented⟩ : ∃ middle, prefixOut = .next middle ∧
        next.Represents middle image.read fp := by
      simpa only [Result.Holds, finalMap] using matched
    subst prefixOut
    have originalPrefix : Block ast image.read env GuestReader.OpeningBounds.fragment (.next middle) :=
      sameBody ▸ prefixSource
    obtain ⟨_, _, roots⟩ := OpeningFacts.check_sound ast map premises evidence pointer squares inputsChecked
      image memoryBound fp env represented valid (.next middle) originalPrefix
    have facts : ∀ equation ∈ observed.equations ++ OpeningFacts.equations pointer,
        equation.Holds image.read fp := by
      intro equation member
      rcases List.mem_append.mp member with old | fresh
      · exact prefixFacts equation old
      · exact roots equation fresh
    obtain ⟨outcome, remaining, restSource, matched, count, facts, bases, suffix⟩ :=
      ihRest observed.stop next _ observed.bases (body.drop 4) result restChecked
        image memoryBound initialized afterSteps fp middle middleRepresented facts prefixBases atEnd
    refine ⟨outcome, remaining, ?_, matched, by omega, facts, bases, suffix⟩
    have combined := Block.append_next prefixSource restSource
    simpa only [List.take_append_drop] using combined
  | baseTransport evidence certificate ih =>
    obtain ⟨accepted, restChecked⟩ := guard_some checked
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    have extra := BaseTransport.sound premises bases evidence accepted image.read fp valid baseValid
    have memberships : ∀ term ∈ bases ++ [evidence.target], BaseFact image.read fp term := by
      intro term member
      rcases List.mem_append.mp member with old | fresh
      · exact baseValid term old
      · exact (List.mem_singleton.mp fresh) ▸ extra
    exact ih start map premises _ body result restChecked image memoryBound initialized steps fp env represented valid memberships execution
  | step clause certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨next, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨middle, sourceStep, nextRepresents⟩ := checkFrameStep_sound ast map premises image.read fp env
        represented valid stmt clause next stepChecked
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih start next premises bases rest result restChecked image memoryBound initialized steps fp middle nextRepresents valid baseValid execution
      exact ⟨values, remaining, .next sourceStep source, tuple, decrease, equations, memberships, continuation⟩
  | exponentRange evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨assertionChecked, restChecked⟩ := guard_some checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      have sourceStep := RangeArgument.check_sound ast map premises stmt evidence assertionChecked
        image memoryBound fp env represented valid
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih start map (RangeArgument.facts ast map premises stmt evidence) bases rest result restChecked
          image memoryBound initialized steps fp env represented
          (RangeArgument.facts_sound ast map premises stmt evidence assertionChecked image memoryBound fp valid) baseValid execution
      exact ⟨values, remaining, .next sourceStep source, tuple, decrease, equations, memberships, continuation⟩
  | duplex instruction evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨facts, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨established, sourceStep, restSteps, count, suffix⟩ := DuplexStep.sound ast raw start map premises stmt
        instruction evidence facts stepChecked image steps fp env represented valid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih (start + 1) map facts bases rest result restChecked image memoryBound initialized restSteps fp env represented
          established baseValid suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | fullDuplex instruction evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨facts, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨established, sourceStep, restSteps, count, suffix⟩ := FullDuplexStep.sound ast raw start map premises stmt
        instruction evidence facts stepChecked image steps fp env represented valid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih (start + 1) map facts bases rest result restChecked image memoryBound initialized restSteps fp env represented
          established baseValid suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | hash64 instruction copies evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨facts, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨established, sourceStep, restSteps, count, suffix⟩ := Hash64Step.sound ast raw start map premises stmt
        instruction copies evidence facts stepChecked image steps fp env represented valid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih (start + 1 + copies.length) map facts bases rest result restChecked image memoryBound initialized restSteps fp env represented
          established baseValid suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | hashShort instruction copies evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨facts, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨established, sourceStep, restSteps, count, suffix⟩ := HashShortStep.sound ast raw start map premises stmt
        instruction copies evidence facts stepChecked image steps fp env represented valid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih (start + 1 + copies.length) map facts bases rest result restChecked image memoryBound initialized restSteps fp env represented
          established baseValid suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | hashTail instruction copies evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨facts, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨established, sourceStep, restSteps, count, suffix⟩ := HashTailStep.sound ast raw start map premises stmt
        instruction copies evidence facts stepChecked image steps fp env represented valid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih (start + 1 + copies.length) map facts bases rest result restChecked image memoryBound initialized restSteps fp env represented
          established baseValid suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | emptySponge instruction copies evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨facts, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨established, sourceStep, restSteps, count, suffix⟩ := EmptySpongeStep.sound ast raw start map premises stmt
        instruction copies evidence facts stepChecked image steps fp env represented valid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih (start + 1 + copies.length) map facts bases rest result restChecked image memoryBound initialized restSteps fp env represented
          established baseValid suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | wholeSponge code evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨facts, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨established, sourceStep, restSteps, count, suffix⟩ := WholeSpongeStep.sound ast raw start map premises stmt
        code evidence facts stepChecked image steps fp env represented valid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih (start + code.length) map facts bases rest result restChecked image memoryBound initialized restSteps fp env represented
          established baseValid suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | counterHash code evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨facts, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨established, sourceStep, restSteps, count, suffix⟩ := CounterHashStep.sound ast raw start map premises stmt
        code evidence facts stepChecked image steps fp env represented valid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih (start + code.length) map facts bases rest result restChecked image memoryBound initialized restSteps fp env represented
          established baseValid suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | membership membership certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨membershipChecked, restChecked⟩ := guard_some checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨equations, memberships, sourceStep, restSteps, count, suffix⟩ := checkMembership_sound ast raw start
        map premises bases stmt membership membershipChecked image steps fp env represented valid baseValid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih _ map _ _ rest result restChecked image memoryBound initialized restSteps fp env represented equations memberships suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | runtimeCall call certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name args
      obtain ⟨contract, callChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨values, restSteps, invocation, _, equations, memberships, decrease, suffix⟩ :=
        ContractCalls.check_sound ast raw contracts contractsSound start map premises bases name args call contract callChecked
          image memoryBound initialized fp env represented valid baseValid steps execution
      obtain ⟨output, remaining, source, tuple, decrease', equations, memberships, continuation⟩ :=
        ih _ map _ _ rest result restChecked image memoryBound initialized restSteps fp env represented equations memberships suffix
      exact ⟨output, remaining, .next (.call invocation) source, tuple, by omega, equations, memberships, continuation⟩
  | runtimeBind call copies targets proofs certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨decoded, foundBinding, tail⟩ := Option.bind_eq_some_iff.mp checked
      rcases decoded with ⟨name, args, names⟩
      obtain ⟨noInteger, tail⟩ := guard_some tail
      obtain ⟨contract, callChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨copiesChecked, tail⟩ := guard_some tail
      obtain ⟨next, resultsChecked, restChecked⟩ := Option.bind_eq_some_iff.mp tail
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨values, restSteps, invocation, tuple, equations, memberships, decrease, suffix⟩ :=
        ContractCalls.check_sound ast raw contracts contractsSound start map premises bases name args call contract callChecked
          image memoryBound initialized fp env represented valid baseValid steps execution
      let afterCall := start + call.code.length + 1
      let callFacts := call.established contract start premises bases
      have copied := extendFacts_sound raw image afterCall restSteps fp copies callFacts.1 callFacts.2
        equations memberships copiesChecked suffix
      obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) afterCall copies copiesChecked
      obtain ⟨afterCopies, copyCount, _, continuation⟩ := linearPrefix_split (Range.program raw) image copies
        afterCall restSteps fp before fetched suffix
      have returnedReads := resultFacts_sound image.read fp _ values tuple
      have combined : ∀ eq ∈ (extendFacts afterCall copies callFacts.1 callFacts.2).1 ++ resultFacts
          (ContractCalls.results (.local (gpow call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns),
          eq.Holds image.read fp := by
        intro eq member
        rcases List.mem_append.mp member with old | returned
        · exact copied.1 eq old
        · exact returnedReads eq returned
      obtain ⟨count, middle, bindings, nextRepresents⟩ := checkInlineResults_sound ast _ image.read fp combined names
        (ContractCalls.results (.local (gpow call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns)
        targets proofs map next env represented values tuple resultsChecked
      have sourceStep := inlineBinding_sound ast image.read env middle stmt name args names values foundBinding invocation
        ((map.integer_sound ast (.call name args) env image.read fp represented).symm.trans noInteger) count bindings
      obtain ⟨output, remaining, source, outputTuple, decrease', equations, memberships, continuation⟩ :=
        ih _ next _ _ rest result restChecked image memoryBound initialized afterCopies fp middle nextRepresents combined copied.2 continuation
      exact ⟨output, remaining, .next sourceStep source, outputTuple, by omega, equations, memberships, continuation⟩
  | runtimeExpression context call copies evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨e, expression, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨selected, selectedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      rcases selected with ⟨name, args⟩
      obtain ⟨contract, callChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨copiesChecked, tail⟩ := guard_some tail
      generalize terms : ContractCalls.results (.local (gpow call.frame))
        (2 + contract.home.argumentCells) contract.home.source.returns = actual at tail
      cases actual with
      | nil => cases tail
      | cons first others =>
        cases others with
        | cons => cases first <;> cases tail
        | nil =>
          cases first <;> try cases tail
          rename_i scalar
          obtain ⟨next, contextChecked, restChecked⟩ := Option.bind_eq_some_iff.mp tail
          intro κ image memoryBound initialized steps fp env represented valid baseValid execution
          obtain ⟨values, restSteps, invocation, tuple, equations, memberships, decrease, suffix⟩ :=
            ContractCalls.check_sound ast raw contracts contractsSound start map premises bases name args call contract callChecked
              image memoryBound initialized fp env represented valid baseValid steps execution
          rw [terms] at tuple
          obtain ⟨value, scalarValue, tail⟩ := Option.bind_eq_some_iff.mp tuple
          obtain ⟨x, scalarRead, rfl⟩ := Option.map_eq_some_iff.mp scalarValue
          change some [Value.scalar x] = some values at tail
          cases tail
          let afterCall := start + call.code.length + 1
          let callFacts := call.established contract start premises bases
          have copied := extendFacts_sound raw image afterCall restSteps fp copies callFacts.1 callFacts.2
            equations memberships copiesChecked suffix
          obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) afterCall copies copiesChecked
          obtain ⟨afterCopies, copyCount, _, continuation⟩ := linearPrefix_split (Range.program raw) image copies
            afterCall restSteps fp before fetched suffix
          obtain ⟨middle, sourceStep, nextRepresents⟩ := ContextStatement.check_sound ast map _ context scalar stmt e
            name args evidence next expression selectedChecked contextChecked image.read fp env represented copied.1 x scalarRead invocation
          obtain ⟨outcome, remaining, restSource, matched, decrease', equations, memberships, continuation⟩ :=
            ih _ next _ _ rest result restChecked image memoryBound initialized afterCopies fp middle
              nextRepresents copied.1 copied.2 continuation
          exact ⟨outcome, remaining, .next sourceStep restSource, matched, by omega, equations, memberships, continuation⟩
  | matchDispatch evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨dispatchChecked, restChecked⟩ := guard_some checked
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨middle, restSteps, sourceStep, nextRepresents, decrease, equations, suffix⟩ :=
        MatchDispatch.check_sound ast raw contracts contractsSound start map premises bases stmt evidence dispatchChecked
          image memoryBound initialized fp env represented valid baseValid steps execution
      obtain ⟨outcome, remaining, source, matched, decrease', equations, memberships, continuation⟩ :=
        ih (start + 1 + evidence.copies.length) evidence.next _ bases rest result restChecked image memoryBound initialized restSteps fp middle
          nextRepresents equations baseValid suffix
      exact ⟨outcome, remaining, .next sourceStep source, matched, by omega, equations, memberships, continuation⟩
  | runtimeLoop entry certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨selected, entryChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      rcases selected with ⟨contract, stop⟩
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨restSteps, loop, decrease, equations, memberships, suffix⟩ :=
        LoopEntry.check_sound ast raw loops loopsSound start map premises bases stmt entry contract stop entryChecked
          image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨outcome, remaining, source, matched, decrease', equations, memberships, continuation⟩ :=
        ih (start + 1) map _ _ rest result restChecked image memoryBound initialized restSteps fp env represented equations memberships suffix
      exact ⟨outcome, remaining, .next loop source, matched, by omega, equations, memberships, continuation⟩
  | edge target certificate =>
    obtain ⟨empty, tail⟩ := guard_some checked
    obtain ⟨edgeChecked, same⟩ := guard_some tail
    have nil : body = [] := List.isEmpty_iff.mp empty
    subst body
    cases same
    intro κ image memoryBound initialized steps fp env represented valid baseValid execution
    have interval : checkInterval (Range.program raw) start certificate.code = true := by
      simp only [checkJoin, Bool.and_eq_true] at edgeChecked
      exact edgeChecked.1.1.1.1
    have established := extendFacts_sound raw image start steps fp certificate.code premises bases valid baseValid interval execution
    obtain ⟨remaining, count, suffix⟩ := checkJoin_sound raw start target premises bases certificate edgeChecked
      image fp steps valid baseValid execution
    exact ⟨.next env, remaining, .nil, ⟨env, rfl, represented⟩, by omega, established.1, established.2, suffix⟩
  | inlineDispatch setup join targets next evidence branches certificate ihBranches ihRest =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line selected expression arms
      obtain ⟨names, namesChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨setupChecked, tail⟩ := guard_some tail
      obtain ⟨armsChecked, restChecked⟩ := guard_some tail
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨i, armSteps, inside, selector, count, armRun⟩ := InlineDispatch.sound ast raw start map premises
        expression arms.length setup setupChecked image memoryBound initialized steps fp env represented valid execution
      let arm := arms[i]
      have foundArm : arms[i]? = some arm := List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
      have selectedChecked := List.all_eq_true.mp armsChecked (arm, i) (List.mem_zipIdx_iff_getElem?.mpr foundArm)
      obtain ⟨token, armChecked⟩ := Option.isSome_iff_exists.mp selectedChecked
      cases token
      dsimp only at armChecked
      cases armShape : arm <;> rw [armShape] at armChecked <;> try cases armChecked
      rename_i name args
      rw [armShape] at foundArm
      obtain ⟨f, found, tail⟩ := Option.bind_eq_some_iff.mp armChecked
      obtain ⟨inline, tail⟩ := guard_some tail
      obtain ⟨formal, parametersChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨specialized, specializedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨actual, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨returned, width⟩, tail⟩ := guard_some tail
      obtain ⟨joinChecked, tail⟩ := guard_some tail
      obtain ⟨boundMap, resultsChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨sameMap, _⟩ := guard_some tail
      subst boundMap
      obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
        image.read fp env represented valid f.params args (evidence i).parameters formal parametersChecked
      obtain ⟨outcome, returnedSteps, source, matched, decrease, equations, memberships, suffix⟩ :=
        ihBranches i (setup.target i) formal premises bases specialized actual bodyChecked image memoryBound initialized
          armSteps fp formalEnv formalRepresented valid baseValid armRun
      obtain ⟨values, rfl, tuple⟩ : ∃ values, outcome = .returned values ∧
          valueTuple image.read fp actual.terms = some values := by
        simpa only [Result.Holds, returned] using matched
      have valuesWidth : values.length = f.returns.length :=
        (valueTuple_length image.read fp actual.terms values tuple).trans width
      have invocation : Invoke ast image.read env name args values := .body found (inline ▸ parametersSource)
        ((map.specialize_sound ast f.params args f.body env image.read fp represented) ▸ specializedChecked)
        source (by simp only [inline, ↓reduceIte]) valuesWidth valuesWidth
      have interval := (evidence i).join.interval raw actual.stop join actual.equations actual.bases joinChecked
      have copied := extendFacts_sound raw image actual.stop returnedSteps fp (evidence i).join.code
        actual.equations actual.bases equations memberships interval suffix
      obtain ⟨_, middle, bindings, nextRepresents⟩ := checkInlineResults_sound ast _ image.read fp copied.1 names
        actual.terms targets (evidence i).results map next env represented values tuple resultsChecked
      obtain ⟨atJoinSteps, joinCount, atJoin⟩ := (evidence i).join.sound raw actual.stop join actual.equations actual.bases joinChecked image fp returnedSteps equations memberships suffix
      have joinedFacts : ∀ eq ∈ premises ++ inlineResultFacts targets, eq.Holds image.read fp := by
        intro eq member
        rcases List.mem_append.mp member with old | current
        · exact valid eq old
        · exact inlineResultFacts_sound _ map names actual.terms targets (evidence i).results next resultsChecked
            image.read fp copied.1 eq current
      have step : Statement ast image.read env (.match_ line selected expression arms) (.next middle) :=
        .match_ selector foundArm (.call invocation)
          (InlineDispatch.targets_sound ast image.read selected names namesChecked env middle values bindings)
      obtain ⟨output, remaining, restSource, outputTuple, decrease', equations, memberships, continuation⟩ :=
        ihRest join next _ bases rest result restChecked image memoryBound initialized atJoinSteps fp middle
          nextRepresents joinedFacts baseValid atJoin
      exact ⟨output, remaining, .next step restSource, outputTuple, by omega, equations, memberships, continuation⟩
  | chainedDispatch setup stages join branches certificate ihBranches ihRest =>
    cases stages with
    | nil => cases checked
    | cons first stages =>
      cases body with
      | nil => cases checked
      | cons statement statements =>
        cases statement <;> try cases checked
        rename_i line selected expression arms
        obtain ⟨setupChecked, tail⟩ := guard_some checked
        obtain ⟨targetsChecked, tail⟩ := guard_some tail
        obtain ⟨afterChain, chainChecked, restChecked⟩ := Option.bind_eq_some_iff.mp tail
        intro κ image memoryBound initialized steps fp env represented valid baseValid execution
        let checkedBody : ChainedDispatch.BodyChecker := fun index arm cursor formal equations memberships statements =>
          (check ast raw contracts loops cursor formal equations memberships statements (branches index arm)).bind Result.returned
        have bodySound : ChainedDispatch.BodySound ast raw checkedBody := by
          intro index arm cursor formal equations memberships statements returned accepted
          obtain ⟨actual, bodyChecked, converted⟩ := Option.bind_eq_some_iff.mp accepted
          obtain ⟨isReturned, same⟩ := guard_some converted
          cases same
          intro κ image memoryBound initialized steps fp env represented valid baseValid execution
          obtain ⟨outcome, remaining, source, matched, count, facts, bases, suffix⟩ :=
            ihBranches index arm cursor formal equations memberships statements actual bodyChecked
              image memoryBound initialized steps fp env represented valid baseValid execution
          obtain ⟨values, rfl, tuple⟩ : ∃ values, outcome = .returned values ∧
              valueTuple image.read fp actual.terms = some values := by
            simpa only [Result.Holds, isReturned] using matched
          exact ⟨values, remaining, source, tuple, count, facts, bases, suffix⟩
        obtain ⟨i, armSteps, inside, selector, initialCount, armRun⟩ := InlineDispatch.sound ast raw start map premises
          expression arms.length setup setupChecked image memoryBound initialized steps fp env represented valid execution
        have same : setup.target i = first.target i :=
          beq_iff_eq.mp (List.all_eq_true.mp targetsChecked i (List.mem_range.mpr inside))
        have entry : ChainedDispatch.Entry ast raw image fp env armSteps join (first :: stages)
            ((Stmt.match_ line selected expression arms :: statements).take (first :: stages).length) := by
          exact ⟨i, inside, selector, same ▸ armRun⟩
        obtain ⟨middle, afterSteps, chainSource, middleRepresented, chainCount, chainFacts, atJoin⟩ :=
          ChainedDispatch.sound ast raw checkedBody bodySound join 0 map premises bases (first :: stages)
            _ afterChain chainChecked image memoryBound initialized armSteps fp env represented valid baseValid entry
        obtain ⟨outcome, remaining, restSource, matched, count, facts, bases, suffix⟩ :=
          ihRest join afterChain.map afterChain.equations bases _ result restChecked image memoryBound initialized
            afterSteps fp middle middleRepresented chainFacts baseValid atJoin
        refine ⟨outcome, remaining, ?_, matched, by omega, facts, bases, suffix⟩
        have combined := Block.append_next chainSource restSource
        simpa only [List.take_append_drop] using combined
  | runtimeBranch setup join exports zeroCertificate nonzeroCertificate certificate ihZero ihNonzero ihRest =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line eq a b yes no force
      cases force with
      | true => cases checked
      | false =>
        obtain ⟨comparison, branchChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨zero, zeroChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
        obtain ⟨⟨zeroStop, zeroNext⟩, tail⟩ := guard_some tail
        obtain ⟨nonzero, nonzeroChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
        obtain ⟨⟨nonzeroStop, nonzeroNext⟩, tail⟩ := guard_some tail
        obtain ⟨zeroExports, tail⟩ := guard_some tail
        obtain ⟨nonzeroExports, restChecked⟩ := guard_some tail
        obtain ⟨zeroMap, zeroMapEq⟩ := Option.isSome_iff_exists.mp zeroNext
        obtain ⟨nonzeroMap, nonzeroMapEq⟩ := Option.isSome_iff_exists.mp nonzeroNext
        intro κ image memoryBound initialized steps fp env represented valid baseValid execution
        obtain ⟨equations, memberships, x, y, branchSteps, runtime, left, right, conditionRead, count, branchRun⟩ :=
          checkBranch_sound ast raw start map premises bases a b setup comparison.1 comparison.2 branchChecked
            image steps fp env represented valid baseValid execution
        have selected : ∃ middle armSteps,
            Block ast image.read env (if decide (x = y) == eq then yes else no) (.next middle) ∧
            armSteps ≤ branchSteps ∧
            run (Range.program raw) image armSteps ⟨gpow join, fp⟩ = some (Regs.final (Range.program raw)) ∧
            (∀ equation ∈ exports.equations, equation.Holds image.read fp) := by
          by_cases same : x = y
          · rw [ite_eq_left same] at branchRun
            have refined : ∀ equation ∈ (setup.facts start premises bases).1 ++ [BranchFacts.equation setup.condition true],
                equation.Holds image.read fp := by
              intro equation member
              rcases List.mem_append.mp member with old | extra
              · exact equations equation old
              · cases List.mem_singleton.mp extra
                exact BranchFacts.sound setup.condition image.read fp x y conditionRead true (by simp only [same, decide_true])
            obtain ⟨outcome, armSteps, source, matched, decrease, branchEquations, _, continuation⟩ :=
              ihZero (start + setup.code.length + 1) map _ _ _ zero zeroChecked
                image memoryBound initialized branchSteps fp env represented refined memberships branchRun
            obtain ⟨middle, rfl, _⟩ : ∃ middle, outcome = .next middle ∧ zeroMap.Represents middle image.read fp := by
              simpa only [Result.Holds, zeroMapEq] using matched
            rw [zeroStop] at continuation
            refine ⟨middle, armSteps, ?_, decrease, continuation,
              BranchFacts.check_sound _ _ _ zeroExports image.read fp branchEquations⟩
            cases eq <;> simpa [same] using source
          · rw [ite_eq_right same] at branchRun
            have refined : ∀ equation ∈ (setup.facts start premises bases).1 ++ [BranchFacts.equation setup.condition false],
                equation.Holds image.read fp := by
              intro equation member
              rcases List.mem_append.mp member with old | extra
              · exact equations equation old
              · cases List.mem_singleton.mp extra
                exact BranchFacts.sound setup.condition image.read fp x y conditionRead false (by simp only [same, decide_false])
            obtain ⟨outcome, armSteps, source, matched, decrease, branchEquations, _, continuation⟩ :=
              ihNonzero setup.target map _ _ _ nonzero nonzeroChecked
                image memoryBound initialized branchSteps fp env represented refined memberships branchRun
            obtain ⟨middle, rfl, _⟩ : ∃ middle, outcome = .next middle ∧ nonzeroMap.Represents middle image.read fp := by
              simpa only [Result.Holds, nonzeroMapEq] using matched
            rw [nonzeroStop] at continuation
            refine ⟨middle, armSteps, ?_, decrease, continuation,
              BranchFacts.check_sound _ _ _ nonzeroExports image.read fp branchEquations⟩
            cases eq <;> simpa [same] using source
        obtain ⟨middle, armSteps, arm, armCount, atJoin, exported⟩ := selected
        have joined : ∀ equation ∈ (setup.facts start premises bases).1 ++ exports.equations, equation.Holds image.read fp := by
          intro equation member
          rcases List.mem_append.mp member with old | extra
          · exact equations equation old
          · exact exported equation extra
        obtain ⟨outcome, remaining, source, matched, decrease, equations, memberships, continuation⟩ :=
          ihRest join map _ _ rest result restChecked image memoryBound initialized armSteps fp env represented joined memberships atJoin
        exact ⟨outcome, remaining, .next (.ifRuntime runtime left right arm) source, matched,
          by omega, equations, memberships, continuation⟩
  | branch certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line eq a b yes no scopeFlag
      obtain ⟨x, hx, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨y, hy, restChecked⟩ := Option.bind_eq_some_iff.mp tail
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih start map premises bases _ result restChecked image memoryBound initialized steps fp env represented valid baseValid execution
      have hx' := (map.integer_sound ast a env image.read fp represented).symm.trans hx
      have hy' := (map.integer_sound ast b env image.read fp represented).symm.trans hy
      refine ⟨values, remaining, ?_, tuple, decrease, equations, memberships, continuation⟩
      rcases Block.append_cases _ rest values source with ⟨middle, arm, tail⟩ | ⟨out, same, arm⟩
      · exact .next (.ifConst hx' hy' arm) tail
      · cases same
        exact .returned (.ifConst hx' hy' arm)
  | unroll certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name lo hi inner
      obtain ⟨l, hl, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨h, hh, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨ordered, restChecked⟩ := guard_some tail
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih start map premises bases _ result restChecked image memoryBound initialized steps fp env represented valid baseValid execution
      have hl' := (map.integer_sound ast lo env image.read fp represented).symm.trans hl
      have hh' := (map.integer_sound ast hi env image.read fp represented).symm.trans hh
      have width : l + (h - l) = h := Nat.add_sub_of_le ordered
      refine ⟨values, remaining, ?_, tuple, decrease, equations, memberships, continuation⟩
      rcases Block.append_cases _ rest values source with ⟨middle, iterations, tail⟩ | ⟨out, same, iterations⟩
      · have loop := unrollBody_sound ast image.read name inner l (h - l) env (.next middle) iterations
        rw [width] at loop
        exact .next (.unroll hl' hh' ordered loop) tail
      · subst values
        have loop := unrollBody_sound ast image.read name inner l (h - l) env (.returned out) iterations
        rw [width] at loop
        exact .returned (.unroll hl' hh' ordered loop)
  | inlineCall parameters callee certificate ihCallee ihRest =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name args
      obtain ⟨f, found, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨inline, tail⟩ := guard_some tail
      obtain ⟨formal, parametersChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨specialized, specializedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨actual, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨returned, width⟩, restChecked⟩ := guard_some tail
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
        image.read fp env represented valid f.params args parameters formal parametersChecked
      obtain ⟨values, restSteps, source, tuple, decrease, equations, memberships, suffix⟩ :=
        ihCallee start formal premises bases specialized actual bodyChecked image memoryBound initialized steps fp formalEnv formalRepresented
          valid baseValid execution
      obtain ⟨returnedValues, same, returnedTuple⟩ : ∃ returnedValues, values = .returned returnedValues ∧
          valueTuple image.read fp actual.terms = some returnedValues := by
        simpa only [Result.Holds, returned] using tuple
      subst values
      have widthValues : returnedValues.length = f.returns.length := (valueTuple_length image.read fp actual.terms returnedValues returnedTuple).trans width
      have invocation : Invoke ast image.read env name args returnedValues := .body found (inline ▸ parametersSource)
        ((map.specialize_sound ast f.params args f.body env image.read fp represented) ▸ specializedChecked)
        source (by simp only [inline, ↓reduceIte]) widthValues widthValues
      obtain ⟨output, remaining, callerSource, outputTuple, decrease', equations, memberships, continuation⟩ :=
        ihRest actual.stop map actual.equations actual.bases rest result restChecked image memoryBound initialized restSteps fp env represented
          equations memberships suffix
      exact ⟨output, remaining, .next (.call invocation) callerSource, outputTuple, by omega, equations, memberships, continuation⟩
  | inlineExpression context parameters callee evidence certificate ihCallee ihRest =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨e, expression, tail⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨selected, selectedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      rcases selected with ⟨name, args⟩
      obtain ⟨f, found, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨inline, shapes⟩, tail⟩ := guard_some tail
      obtain ⟨formal, parametersChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨specialized, specializedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨actual, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨returned, tail⟩ := guard_some tail
      cases terms : actual.terms with
      | nil => simp only [terms] at tail; cases tail
      | cons first others =>
        cases others with
        | cons => cases first <;> simp only [terms] at tail <;> cases tail
        | nil =>
          cases first <;> try (simp only [terms] at tail; cases tail)
          rename_i scalar
          simp only [terms] at tail
          obtain ⟨next, contextChecked, restChecked⟩ := Option.bind_eq_some_iff.mp tail
          intro κ image memoryBound initialized steps fp env represented valid baseValid execution
          obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
            image.read fp env represented valid f.params args parameters formal parametersChecked
          obtain ⟨outcome, restSteps, source, matched, decrease, equations, memberships, suffix⟩ :=
            ihCallee start formal premises bases specialized actual bodyChecked image memoryBound initialized steps fp formalEnv formalRepresented
              valid baseValid execution
          obtain ⟨values, rfl, tuple⟩ : ∃ values, outcome = .returned values ∧ valueTuple image.read fp actual.terms = some values := by
            simpa only [Result.Holds, returned] using matched
          rw [terms] at tuple
          obtain ⟨value, scalarValue, tail⟩ := Option.bind_eq_some_iff.mp tuple
          obtain ⟨x, scalarRead, rfl⟩ := Option.map_eq_some_iff.mp scalarValue
          change some [Value.scalar x] = some values at tail
          cases tail
          have invocation : Invoke ast image.read env name args [.scalar x] := .body found (inline ▸ parametersSource)
            ((map.specialize_sound ast f.params args f.body env image.read fp represented) ▸ specializedChecked)
            source (by simp only [inline, ↓reduceIte]) (by simp only [shapes, List.length_cons, List.length_nil]) (by simp only [shapes, List.length_cons, List.length_nil])
          obtain ⟨middle, sourceStep, nextRepresents⟩ := ContextStatement.check_sound ast map actual.equations context scalar stmt e
            name args evidence next expression selectedChecked contextChecked image.read fp env represented equations x scalarRead invocation
          obtain ⟨outcome, remaining, restSource, matched, decrease', equations, memberships, continuation⟩ :=
            ihRest actual.stop next actual.equations actual.bases rest result restChecked image memoryBound initialized restSteps fp middle
              nextRepresents equations memberships suffix
          exact ⟨outcome, remaining, .next sourceStep restSource, matched, by omega, equations, memberships, continuation⟩
  | inlineBind parameters callee targets proofs certificate ihCallee ihRest =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨decoded, foundBinding, tail⟩ := Option.bind_eq_some_iff.mp checked
      rcases decoded with ⟨name, args, names⟩
      obtain ⟨noInteger, tail⟩ := guard_some tail
      obtain ⟨f, found, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨inline, tail⟩ := guard_some tail
      obtain ⟨formal, parametersChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨specialized, specializedChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨actual, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨returned, width⟩, tail⟩ := guard_some tail
      obtain ⟨next, resultsChecked, restChecked⟩ := Option.bind_eq_some_iff.mp tail
      intro κ image memoryBound initialized steps fp env represented valid baseValid execution
      obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
        image.read fp env represented valid f.params args parameters formal parametersChecked
      obtain ⟨values, restSteps, source, tuple, decrease, equations, memberships, suffix⟩ :=
        ihCallee start formal premises bases specialized actual bodyChecked image memoryBound initialized steps fp formalEnv formalRepresented
          valid baseValid execution
      obtain ⟨returnedValues, same, returnedTuple⟩ : ∃ returnedValues, values = .returned returnedValues ∧
          valueTuple image.read fp actual.terms = some returnedValues := by
        simpa only [Result.Holds, returned] using tuple
      subst values
      have widthValues : returnedValues.length = f.returns.length := (valueTuple_length image.read fp actual.terms returnedValues returnedTuple).trans width
      have invocation : Invoke ast image.read env name args returnedValues := .body found (inline ▸ parametersSource)
        ((map.specialize_sound ast f.params args f.body env image.read fp represented) ▸ specializedChecked)
        source (by simp only [inline, ↓reduceIte]) widthValues widthValues
      obtain ⟨count, middle, bindings, nextRepresents⟩ := checkInlineResults_sound ast actual.equations image.read fp equations names actual.terms
        targets proofs map next env represented returnedValues returnedTuple resultsChecked
      have sourceStep := inlineBinding_sound ast image.read env middle stmt name args names returnedValues foundBinding invocation
        ((map.integer_sound ast (.call name args) env image.read fp represented).symm.trans noInteger) count bindings
      obtain ⟨output, remaining, callerSource, outputTuple, decrease', equations, memberships, continuation⟩ :=
        ihRest actual.stop next actual.equations actual.bases rest result restChecked image memoryBound initialized restSteps fp middle nextRepresents
          equations memberships suffix
      exact ⟨output, remaining, .next sourceStep callerSource, outputTuple, by omega, equations, memberships, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SourceTrace
