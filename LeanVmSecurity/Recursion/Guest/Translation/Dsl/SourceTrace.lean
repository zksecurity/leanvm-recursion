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

/-- A finite source-body certificate checks real instruction prefixes and nested inline scopes. -/
inductive Certificate where
  /-- Finish an empty fallthrough source block at its exact VM cursor. -/
  | done
  /-- Finish with a complete static source derivation under the established facts. -/
  | finish (certificate : StaticCertificate)
  /-- Consume the exact nonjump prefix before continuing at its successor cursor. -/
  | consume (code : List Instr) (rest : Certificate)
  /-- Append only proved address and zero-sum consequences of established instruction facts. -/
  | closure (rest : Certificate)
  /-- Check one source statement without consuming additional instructions. -/
  | step (clause : FrameClause) (rest : Certificate)
  /-- Check an exact exponent assertion through the actual bounded memory image. -/
  | exponentRange (evidence : RangeArgument.Evidence) (rest : Certificate)
  /-- Consume an actual untaken membership jump. -/
  | membership (certificate : MembershipCertificate) (rest : Certificate)
  /-- Execute a statement call through a previously checked complete callee contract. -/
  | runtimeCall (call : ContractCalls.Certificate) (rest : Certificate)
  /-- Bind every ABI result of a previously checked complete callee contract. -/
  | runtimeBind (call : ContractCalls.Certificate) (targets : List Compiler.FrameBinding)
      (proofs : List ValueEvidence) (rest : Certificate)
  /-- Execute a complete source loop through a checked helper entry and its exact cutpoint contract. -/
  | runtimeLoop (entry : LoopEntry.Certificate) (rest : Certificate)
  /-- Finish a fallthrough arm through an exact unconditional same-frame edge. -/
  | edge (target : Nat) (certificate : JoinCertificate)
  /-- Check both runtime arms to one exact scoped join before the enclosing continuation. -/
  | runtimeBranch (setup : BranchCertificate) (join : Nat) (zeroArm nonzeroArm rest : Certificate)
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
  | .closure certificate => check ast raw contracts loops start map (addressClosure premises) bases body certificate
  | .step clause certificate => do
    let stmt :: rest := body | none
    let next ← checkFrameStep ast map premises stmt clause
    check ast raw contracts loops start next premises bases rest certificate
  | .exponentRange evidence certificate => do
    let stmt :: rest := body | none
    guard (RangeArgument.check ast map premises stmt evidence)
    check ast raw contracts loops start map premises bases rest certificate
  | .membership membership certificate => do
    let stmt :: rest := body | none
    guard (checkMembership ast raw start map premises bases stmt membership)
    let facts := membership.facts start premises bases
    check ast raw contracts loops (start + membership.code.length + 1) map facts.1 facts.2 rest certificate
  | .runtimeCall call certificate => do
    let .call _ name args :: rest := body | none
    let _ ← ContractCalls.check ast raw contracts start map premises bases name args call
    let facts := call.facts start premises bases
    check ast raw contracts loops (start + call.code.length + 1) map facts.1 facts.2 rest certificate
  | .runtimeBind call targets proofs certificate => do
    let stmt :: rest := body | none
    let (name, args, names) ← inlineBinding stmt
    guard (map.integer ast (.call name args) = none)
    let contract ← ContractCalls.check ast raw contracts start map premises bases name args call
    let facts := call.facts start premises bases
    let actual := ContractCalls.results (.local (gpow call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns
    let equations := facts.1 ++ resultFacts actual
    let next ← checkInlineResults equations map names actual targets proofs
    check ast raw contracts loops (start + call.code.length + 1) next equations facts.2 rest certificate
  | .runtimeLoop entry certificate => do
    let stmt :: rest := body | none
    let _ ← LoopEntry.check ast raw loops start map premises bases stmt entry
    let facts := entry.facts premises bases
    check ast raw contracts loops (start + 1) map facts.1 facts.2 rest certificate
  | .edge target certificate => do
    guard body.isEmpty
    guard (checkJoin raw start target premises bases certificate)
    let facts := extendFacts start certificate.code premises bases
    pure ⟨target, [], facts.1, facts.2, some map⟩
  | .runtimeBranch setup join zeroCertificate nonzeroCertificate certificate => do
    let .if_ _ eq a b yes no false :: rest := body | none
    let _ ← checkBranch ast raw start map premises bases a b setup
    let facts := setup.facts start premises bases
    let zero ← check ast raw contracts loops (start + setup.code.length + 1) map facts.1 facts.2
      (if eq then yes else no) zeroCertificate
    guard (zero.stop = join ∧ zero.finalMap.isSome)
    let nonzero ← check ast raw contracts loops setup.target map facts.1 facts.2
      (if eq then no else yes) nonzeroCertificate
    guard (nonzero.stop = join ∧ nonzero.finalMap.isSome)
    check ast raw contracts loops join map facts.1 facts.2 rest certificate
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
  ∀ {κ : Nat} (image : MemImage κ), κ ≤ maxLogMem → ∀ (steps : Nat) (fp : K) (env : Env),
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
    intro κ image memoryBound steps fp env represented valid baseValid execution
    exact ⟨.next env, steps, .nil, ⟨env, rfl, represented⟩, Nat.le_refl _, valid, baseValid, execution⟩
  | finish certificate =>
    obtain ⟨terms, sourceChecked, same⟩ := Option.bind_eq_some_iff.mp checked
    cases same
    intro κ image memoryBound steps fp env represented valid baseValid execution
    obtain ⟨values, source, tuple⟩ := checkStaticBody_sound ast premises image.read fp valid certificate
      map body env represented terms sourceChecked
    exact ⟨.returned values, steps, source, ⟨values, rfl, tuple⟩, Nat.le_refl _, valid, baseValid, execution⟩
  | consume code certificate ih =>
    obtain ⟨interval, restChecked⟩ := guard_some checked
    intro κ image memoryBound steps fp env represented valid baseValid execution
    have established := extendFacts_sound raw image start steps fp code premises bases valid baseValid interval execution
    obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code interval
    obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image code start steps fp before fetched execution
    obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
      ih _ map _ _ body result restChecked image memoryBound restSteps fp env represented established.1 established.2 suffix
    exact ⟨values, remaining, source, tuple, by omega, equations, memberships, continuation⟩
  | closure certificate ih =>
    intro κ image memoryBound steps fp env represented valid baseValid execution
    exact ih start map (addressClosure premises) bases body result checked image memoryBound steps fp env represented
      (addressClosure_sound premises image.read fp valid) baseValid execution
  | step clause certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨next, stepChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨middle, sourceStep, nextRepresents⟩ := checkFrameStep_sound ast map premises image.read fp env
        represented valid stmt clause next stepChecked
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih start next premises bases rest result restChecked image memoryBound steps fp middle nextRepresents valid baseValid execution
      exact ⟨values, remaining, .next sourceStep source, tuple, decrease, equations, memberships, continuation⟩
  | exponentRange evidence certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨assertionChecked, restChecked⟩ := guard_some checked
      intro κ image memoryBound steps fp env represented valid baseValid execution
      have sourceStep := RangeArgument.check_sound ast map premises stmt evidence assertionChecked
        image memoryBound fp env represented valid
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih start map premises bases rest result restChecked image memoryBound steps fp env represented valid baseValid execution
      exact ⟨values, remaining, .next sourceStep source, tuple, decrease, equations, memberships, continuation⟩
  | membership membership certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨membershipChecked, restChecked⟩ := guard_some checked
      intro κ image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨equations, memberships, sourceStep, restSteps, count, suffix⟩ := checkMembership_sound ast raw start
        map premises bases stmt membership membershipChecked image steps fp env represented valid baseValid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih _ map _ _ rest result restChecked image memoryBound restSteps fp env represented equations memberships suffix
      exact ⟨values, remaining, .next sourceStep source, tuple, by omega, equations, memberships, continuation⟩
  | runtimeCall call certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      cases stmt <;> try cases checked
      rename_i line name args
      obtain ⟨contract, callChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      intro κ image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨values, restSteps, invocation, _, equations, memberships, decrease, suffix⟩ :=
        ContractCalls.check_sound ast raw contracts contractsSound start map premises bases name args call contract callChecked
          image memoryBound fp env represented valid baseValid steps execution
      obtain ⟨output, remaining, source, tuple, decrease', equations, memberships, continuation⟩ :=
        ih _ map _ _ rest result restChecked image memoryBound restSteps fp env represented equations memberships suffix
      exact ⟨output, remaining, .next (.call invocation) source, tuple, by omega, equations, memberships, continuation⟩
  | runtimeBind call targets proofs certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨decoded, foundBinding, tail⟩ := Option.bind_eq_some_iff.mp checked
      rcases decoded with ⟨name, args, names⟩
      obtain ⟨noInteger, tail⟩ := guard_some tail
      obtain ⟨contract, callChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨next, resultsChecked, restChecked⟩ := Option.bind_eq_some_iff.mp tail
      intro κ image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨values, restSteps, invocation, tuple, equations, memberships, decrease, suffix⟩ :=
        ContractCalls.check_sound ast raw contracts contractsSound start map premises bases name args call contract callChecked
          image memoryBound fp env represented valid baseValid steps execution
      have returnedReads := resultFacts_sound image.read fp _ values tuple
      have combined : ∀ eq ∈ (call.facts start premises bases).1 ++ resultFacts
          (ContractCalls.results (.local (gpow call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns),
          eq.Holds image.read fp := by
        intro eq member
        rcases List.mem_append.mp member with old | returned
        · exact equations eq old
        · exact returnedReads eq returned
      obtain ⟨count, middle, bindings, nextRepresents⟩ := checkInlineResults_sound ast _ image.read fp combined names
        (ContractCalls.results (.local (gpow call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns)
        targets proofs map next env represented values tuple resultsChecked
      have sourceStep := inlineBinding_sound ast image.read env middle stmt name args names values foundBinding invocation
        ((map.integer_sound ast (.call name args) env image.read fp represented).symm.trans noInteger) count bindings
      obtain ⟨output, remaining, source, outputTuple, decrease', equations, memberships, continuation⟩ :=
        ih _ next _ _ rest result restChecked image memoryBound restSteps fp middle nextRepresents combined memberships suffix
      exact ⟨output, remaining, .next sourceStep source, outputTuple, by omega, equations, memberships, continuation⟩
  | runtimeLoop entry certificate ih =>
    cases body with
    | nil => cases checked
    | cons stmt rest =>
      obtain ⟨selected, entryChecked, restChecked⟩ := Option.bind_eq_some_iff.mp checked
      rcases selected with ⟨contract, stop⟩
      intro κ image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨restSteps, loop, decrease, equations, memberships, suffix⟩ :=
        LoopEntry.check_sound ast raw loops loopsSound start map premises bases stmt entry contract stop entryChecked
          image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨outcome, remaining, source, matched, decrease', equations, memberships, continuation⟩ :=
        ih (start + 1) map _ _ rest result restChecked image memoryBound restSteps fp env represented equations memberships suffix
      exact ⟨outcome, remaining, .next loop source, matched, by omega, equations, memberships, continuation⟩
  | edge target certificate =>
    obtain ⟨empty, tail⟩ := guard_some checked
    obtain ⟨edgeChecked, same⟩ := guard_some tail
    have nil : body = [] := List.isEmpty_iff.mp empty
    subst body
    cases same
    intro κ image memoryBound steps fp env represented valid baseValid execution
    have interval : checkInterval (Range.program raw) start certificate.code = true := by
      simp only [checkJoin, Bool.and_eq_true] at edgeChecked
      exact edgeChecked.1.1.1.1
    have established := extendFacts_sound raw image start steps fp certificate.code premises bases valid baseValid interval execution
    obtain ⟨remaining, count, suffix⟩ := checkJoin_sound raw start target premises bases certificate edgeChecked
      image fp steps valid baseValid execution
    exact ⟨.next env, remaining, .nil, ⟨env, rfl, represented⟩, by omega, established.1, established.2, suffix⟩
  | runtimeBranch setup join zeroCertificate nonzeroCertificate certificate ihZero ihNonzero ihRest =>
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
        obtain ⟨⟨nonzeroStop, nonzeroNext⟩, restChecked⟩ := guard_some tail
        obtain ⟨zeroMap, zeroMapEq⟩ := Option.isSome_iff_exists.mp zeroNext
        obtain ⟨nonzeroMap, nonzeroMapEq⟩ := Option.isSome_iff_exists.mp nonzeroNext
        intro κ image memoryBound steps fp env represented valid baseValid execution
        obtain ⟨equations, memberships, x, y, branchSteps, runtime, left, right, count, branchRun⟩ :=
          checkBranch_sound ast raw start map premises bases a b setup comparison.1 comparison.2 branchChecked
            image steps fp env represented valid baseValid execution
        have selected : ∃ middle armSteps,
            Block ast image.read env (if decide (x = y) == eq then yes else no) (.next middle) ∧
            armSteps ≤ branchSteps ∧
            run (Range.program raw) image armSteps ⟨gpow join, fp⟩ = some (Regs.final (Range.program raw)) := by
          by_cases same : x = y
          · rw [ite_eq_left same] at branchRun
            obtain ⟨outcome, armSteps, source, matched, decrease, _, _, continuation⟩ :=
              ihZero (start + setup.code.length + 1) map _ _ _ zero zeroChecked
                image memoryBound branchSteps fp env represented equations memberships branchRun
            obtain ⟨middle, rfl, _⟩ : ∃ middle, outcome = .next middle ∧ zeroMap.Represents middle image.read fp := by
              simpa only [Result.Holds, zeroMapEq] using matched
            rw [zeroStop] at continuation
            refine ⟨middle, armSteps, ?_, decrease, continuation⟩
            cases eq <;> simpa [same] using source
          · rw [ite_eq_right same] at branchRun
            obtain ⟨outcome, armSteps, source, matched, decrease, _, _, continuation⟩ :=
              ihNonzero setup.target map _ _ _ nonzero nonzeroChecked
                image memoryBound branchSteps fp env represented equations memberships branchRun
            obtain ⟨middle, rfl, _⟩ : ∃ middle, outcome = .next middle ∧ nonzeroMap.Represents middle image.read fp := by
              simpa only [Result.Holds, nonzeroMapEq] using matched
            rw [nonzeroStop] at continuation
            refine ⟨middle, armSteps, ?_, decrease, continuation⟩
            cases eq <;> simpa [same] using source
        obtain ⟨middle, armSteps, arm, armCount, atJoin⟩ := selected
        obtain ⟨outcome, remaining, source, matched, decrease, equations, memberships, continuation⟩ :=
          ihRest join map _ _ rest result restChecked image memoryBound armSteps fp env represented equations memberships atJoin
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
      intro κ image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih start map premises bases _ result restChecked image memoryBound steps fp env represented valid baseValid execution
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
      intro κ image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨values, remaining, source, tuple, decrease, equations, memberships, continuation⟩ :=
        ih start map premises bases _ result restChecked image memoryBound steps fp env represented valid baseValid execution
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
      intro κ image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
        image.read fp env represented valid f.params args parameters formal parametersChecked
      obtain ⟨values, restSteps, source, tuple, decrease, equations, memberships, suffix⟩ :=
        ihCallee start formal premises bases specialized actual bodyChecked image memoryBound steps fp formalEnv formalRepresented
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
        ihRest actual.stop map actual.equations actual.bases rest result restChecked image memoryBound restSteps fp env represented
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
          intro κ image memoryBound steps fp env represented valid baseValid execution
          obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
            image.read fp env represented valid f.params args parameters formal parametersChecked
          obtain ⟨outcome, restSteps, source, matched, decrease, equations, memberships, suffix⟩ :=
            ihCallee start formal premises bases specialized actual bodyChecked image memoryBound steps fp formalEnv formalRepresented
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
            ihRest actual.stop next actual.equations actual.bases rest result restChecked image memoryBound restSteps fp middle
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
      intro κ image memoryBound steps fp env represented valid baseValid execution
      obtain ⟨formalEnv, parametersSource, formalRepresented⟩ := checkInlineParameters_sound ast map premises
        image.read fp env represented valid f.params args parameters formal parametersChecked
      obtain ⟨values, restSteps, source, tuple, decrease, equations, memberships, suffix⟩ :=
        ihCallee start formal premises bases specialized actual bodyChecked image memoryBound steps fp formalEnv formalRepresented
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
        ihRest actual.stop next actual.equations actual.bases rest result restChecked image memoryBound restSteps fp middle nextRepresents
          equations memberships suffix
      exact ⟨output, remaining, .next sourceStep callerSource, outputTuple, by omega, equations, memberships, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SourceTrace
