/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MatchDispatch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RangeArgumentSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentBoundSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.TargetBindingsSynthesis

/-! Dispatch search retains every original arm and emits only independently checked initialization and call evidence. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.MatchDispatchSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Construct one original arm's exact callee, initialized table target and complete tuple bindings. -/
def arm (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (globals : List Equation) (start tableOffset destination index : Nat) (map : FrameMap)
    (premises : List Equation) (bases : List Term) (selected : List Expr)
    (targets : List Compiler.FrameBinding) (copies : List Instr) (expression : Expr) :
    Option (MatchDispatch.ArmEvidence × List ValueTerm × FrameMap) := do
  let .call name args := expression | none
  let source ← ast.function name
  let specialized ← map.specialize ast source.params args source.body
  (List.range contracts.size).findSome? fun contractIndex => do
    let contract ← contracts[contractIndex]?
    guard (SyntaxEquality.statements specialized contract.home.source.body)
    let value := ofK (gpow contract.home.entry)
    let location := Term.local (gpow (tableOffset + index))
    let expected := Term.constant value
    let (_, premise) ← globals.zipIdx.find? fun (equation, _) =>
      equation.left == location && equation.right == expected
    let table := EqualityProof.premise premise
    let localPremises := premises ++ [MatchDispatch.destinationEquation destination contract.home.entry]
    let call ← ContractSynthesis.construct ast raw contracts contractIndex start map localPremises bases name args
    let terms := ContractCalls.results (.local (gpow call.frame)) (2 + contract.home.argumentCells) contract.home.source.returns
    let facts := call.facts start localPremises bases
    let equations := (extendFacts (start + 1) copies facts.1 facts.2).1 ++ resultFacts terms
    let (bindings, next) ← TargetBindingsSynthesis.candidate ast equations map selected terms targets
    pure (⟨table, call, bindings⟩, terms, next)

/-- Const arms retain common runtime transfers while checking each exact target and its own requirements. -/
def sharedArm (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (globals : List Equation) (start tableOffset destination index : Nat) (map : FrameMap)
    (premises : List Equation) (bases : List Term) (first : MatchDispatch.ArmEvidence)
    (expression : Expr) : Option MatchDispatch.ArmEvidence := do
  let .call name args := expression | none
  let source ← ast.function name
  let specialized ← map.specialize ast source.params args source.body
  (List.range contracts.size).findSome? fun contractIndex => do
    let contract ← contracts[contractIndex]?
    guard (SyntaxEquality.statements specialized contract.home.source.body)
    let location := Term.local (gpow (tableOffset + index))
    let expected := Term.constant (ofK (gpow contract.home.entry))
    let (_, premise) ← globals.zipIdx.find? fun (equation, _) =>
      equation.left == location && equation.right == expected
    let localPremises := premises ++ [MatchDispatch.destinationEquation destination contract.home.entry]
    let shared := { first.call with index := contractIndex, destinationProof := .premise premises.length }
    let facts := shared.facts start localPremises bases
    let search := Derive.searchIndex facts.1 (Derive.defined facts.1)
    let preconditions ← contract.equations.mapM fun equation =>
      PreconditionSynthesis.establishedIndexed facts.1 search (Postconditions.inFrame (.local (gpow shared.frame)) equation)
    let call := { shared with preconditions := preconditions }
    let _ ← ContractCalls.check ast raw contracts start map localPremises bases name args call
    pure ⟨.premise premise, call, first.bindings⟩

/-- Every emitted dispatch certificate independently validates its selector, all source arms and the common successor. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (start : Nat) (copies : List Instr) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (statement : Stmt) (targets : List Compiler.FrameBinding) : Option MatchDispatch.Certificate := do
  let .match_ _ sourceTargets expression arms := statement | none
  let selected := sourceTargets
  let .jump _ destination _ ← raw[start]? | none
  let tableOffset ← ((raw.extract (start - 64) start).toList.reverse).findSome? fun instruction =>
    match instruction with
    | .deref _ offset result .cell => if result == destination then some offset else none
    | _ => none
  let (argument, .scalar value) ← ArgumentSynthesis.expression ast map premises expression | none
  let range ← (do
    let evidence ← RangeArgumentSynthesis.candidate ast premises map (.assertLt 0 expression (.const arms.length))
    let certificate := ExponentBound.Evidence.range value arms.length evidence.range
    guard (ExponentBound.check premises value arms.length certificate)
    pure certificate).orElse fun _ => ExponentBoundSynthesis.candidate premises value arms.length
  let dispatch ← Derive.equality premises (.local (gpow destination)) (.load value (gpow tableOffset))
  let globals := GlobalInitialization.equations raw
  let first :: remaining := arms | none
  let (firstEvidence, terms, next) ←
    arm ast raw contracts globals start tableOffset destination 0 map premises bases selected targets copies first
  let evidence ← remaining.zipIdx.mapM fun (expression, index) =>
    sharedArm ast raw contracts globals start tableOffset destination (index + 1) map premises bases firstEvidence expression
  let certificate : MatchDispatch.Certificate :=
    ⟨argument, value, range, tableOffset, destination, dispatch, firstEvidence :: evidence, copies, terms, next⟩
  guard (MatchDispatch.check ast raw contracts start map premises bases statement certificate)
  pure certificate

end LeanVmSecurity.Recursion.Translation.Dsl.MatchDispatchSynthesis
