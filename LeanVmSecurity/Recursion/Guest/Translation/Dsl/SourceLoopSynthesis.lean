/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopValidation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopSynthesis

/-! Finite source-loop synthesis composes complete instruction traces with checked recursive-edge invariants. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Construct all tail obligations from the actual bound instructions and explicit invariant premises. -/
def tail (raw : Array Translation.Pinned.RawInstruction) (helper : Compiler.Function) (start : Nat)
    (stop : Term) (invariants : List Equation) (invariantBases : List Term)
    (premises : List Equation) (bases : List Term) : Option LoopTail.Certificate := do
  let .jump condition destination frame ← raw[helper.entry + helper.size - 2]? | none
  let .jump returnCondition 0 1 ← raw[helper.entry + helper.size - 1]? | none
  let code := ((raw.extract start (helper.entry + helper.size - 2)).toList).map (·.instruction)
  let facts := extendFacts start code premises bases
  let jump := Instr.jump (gpow condition) (gpow destination) (gpow frame)
  let facts := (facts.1 ++ instructionReadEquations jump, facts.2 ++ instructionBaseFacts jump)
  let pointer := Term.local (gpow frame)
  let index := Derive.searchIndex facts.1 (Derive.defined facts.1)
  let eq := Derive.equalityIndexed facts.1 index
  pure {
    code := code, condition := condition, destination := destination, frame := frame,
    returnCondition := returnCondition
    comparison := ← eq (.local (gpow condition)) (.add LoopTail.advanced stop)
    destinationProof := ← eq (.local (gpow destination)) (.constant (ofK (gpow helper.entry)))
    returnProof := ← eq (.local (gpow returnCondition)) (.constant 1)
    pcProof := ← eq (.load pointer 1) (.local 1)
    fpProof := ← eq (.load pointer g) (.local g)
    counterProof := ← eq (.load pointer (gpow 2)) LoopTail.advanced
    stopProof := ← eq (stop.inFrame pointer) stop
    equations := ← invariants.mapM fun invariant =>
      EquationCasesSynthesis.candidate facts.1 index ⟨invariant.left.inFrame pointer, invariant.right.inFrame pointer⟩
    bases := ← invariantBases.mapM fun term => LoopSynthesis.base facts.2 (term.inFrame pointer)
    captures := ← LoopSynthesis.captures facts.1 index facts.2 pointer 3 helper.source.params.tail }

/-- Construct and independently check one complete compositional source-loop certificate. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (helper : Compiler.Function) (outer : FrameMap) (counter : String) (statements : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (postconditions : List Equation) (hints : List FlowOccurrence) : Option SourceLoopValidation.Certificate := do
  let (source, result) ← SourceTraceSynthesis.body ast raw contracts loops helper.entry (helper.entry + helper.size - 2)
    (SourceTraceSynthesis.workBudget helper.size) helper.entry (LoopState.sourceMap outer counter) premises bases statements hints
  let edge ← tail raw helper result.stop stop premises bases result.equations result.bases
  let exitFacts := (edge.facts result.stop result.equations result.bases).1 ++ [⟨LoopTail.advanced, stop⟩]
  let posts ← postconditions.mapM fun equation =>
    PreconditionSynthesis.established exitFacts (Postconditions.inFrame (.local g) equation)
  let certificate : SourceLoopValidation.Certificate := ⟨edge, source, posts⟩
  let _ ← SourceLoopValidation.check ast raw contracts loops helper outer counter statements stop premises bases postconditions certificate
  pure certificate

/-- Successful synthesis exports independent acceptance of every source operation and recursive frame transfer. -/
theorem candidate_checked (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (helper : Compiler.Function) (outer : FrameMap) (counter : String) (statements : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (postconditions : List Equation) (hints : List FlowOccurrence) (certificate : SourceLoopValidation.Certificate)
    (generated : candidate ast raw contracts loops helper outer counter statements stop premises bases postconditions hints = some certificate) :
    ∃ result, SourceLoopValidation.check ast raw contracts loops helper outer counter statements stop premises bases postconditions certificate = some result := by
  obtain ⟨source, _, tail⟩ := Option.bind_eq_some_iff.mp generated
  obtain ⟨edge, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨posts, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨result, accepted, same⟩ := Option.bind_eq_some_iff.mp tail
  cases same
  exact ⟨result, accepted⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopSynthesis
