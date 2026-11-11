/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EquationCasesSynthesis

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopEntry
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractSynthesis

/-! Untrusted loop-entry search checks the exact helper jump and every copied first-frame invariant. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopEntrySynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Construct one loop entry from the actual jump and independently check its exact source and frame bindings. -/
def construct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array LoopContract.Contract)
    (index start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (statement : Stmt) : Option LoopEntry.Certificate := do
  let contract ← contracts[index]?
  let .for_ _ counter lo bound body := statement | none
  guard (counter = contract.counter ∧ SyntaxEquality.statements body contract.body)
  guard (map.agrees contract.outer)
  let stop ← LoopEntry.upper ast map bound
  let .jump condition destination frame ← raw[start]? | none
  let pointer := Term.local (gpow frame)
  let jump := Instr.jump (gpow condition) (gpow destination) (gpow frame)
  let facts := (premises ++ instructionReadEquations jump, bases ++ instructionBaseFacts jump)
  let search := Derive.searchIndex facts.1 (Derive.defined facts.1)
  let eq := Derive.equalityIndexed facts.1 search
  let emptyFacts := facts.1 ++ [⟨.constant (ofK (gpow lo)), stop⟩]
  let emptySearch := Derive.searchIndex emptyFacts (Derive.defined emptyFacts)
  let emptySearch := { emptySearch with equations := (emptySearch.equations.insert stop
    ((.constant (ofK (gpow lo)), .symm (.premise facts.1.length)) :: emptySearch.equations.getD stop [])) }
  let impossible : Option (E × E × EqualityProof) := do
    let normalized ← Derive.normalize facts.1 (Derive.defined facts.1) [] 16 [] stop
    let .constant actual := normalized.1 | none
    let initial := ofK (gpow lo)
    guard (initial ≠ actual)
    pure (initial, actual, .trans (.premise facts.1.length) normalized.2)
  let certificate : LoopEntry.Certificate := {
    index := index, condition := condition, destination := destination, frame := frame
    boundProof := ← ContractSynthesis.base facts.2 stop
    frameProof := ← ContractSynthesis.base facts.2 pointer
    comparison := ← (do pure (LoopComparison.Evidence.xor
      (← eq (.local (gpow condition)) (.add (.constant (ofK (gpow lo))) stop)))).orElse fun _ => do
        pure (.nonzero (← Derive.nonzero facts.1 (.local (gpow condition)))
          (← Derive.nonzero facts.1 (.add (.constant (ofK (gpow lo))) stop)))
    destinationProof := ← eq (.local (gpow destination)) (.constant (ofK (gpow contract.helper.entry)))
    pcProof := ← eq (.load pointer 1) (.constant (ofK (gpow (start + 1))))
    fpProof := ← eq (.load pointer g) (.frame 1)
    counterProof := ← eq (.load pointer (gpow 2)) (.constant (ofK (gpow lo)))
    stopProof := ← eq (contract.stop.inFrame pointer) stop
    equations := ← contract.equations.mapM fun invariant => EquationCasesSynthesis.candidate facts.1 search ⟨invariant.left.inFrame pointer, invariant.right.inFrame pointer⟩
    bases := ← contract.bases.mapM fun term => ContractSynthesis.base facts.2 (term.inFrame pointer)
    emptyPostconditions := ← contract.postconditions.mapM fun equation =>
      match impossible with
      | some (initial, actual, proof) => do
        let evidence := Preconditions.Evidence.absurd equation initial actual proof
        let _ ← evidence.check emptyFacts
        pure evidence
      | none => PreconditionSynthesis.establishedIndexed emptyFacts emptySearch equation
    domain := ← match contract.domain with
      | .all => pure []
      | .finite capacity => do
        guard (lo == 0)
        pure [← PreconditionSynthesis.establishedIndexed facts.1 search ⟨FiniteRoots.term stop 0 (capacity + 1), .constant 0⟩]
    cutpoint := ← (contract.cutpoint lo).mapM fun equation =>
      PreconditionSynthesis.establishedIndexed facts.1 search (Postconditions.inFrame pointer equation) }
  let _ ← LoopEntry.check ast raw contracts start map premises bases statement certificate
  pure certificate

/-- Search the finite accepted helper table without omitting a failed source-loop obligation. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array LoopContract.Contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (statement : Stmt) : Option LoopEntry.Certificate := do
  let destination ← ContractSynthesis.target raw start premises
  (List.range contracts.size).findSome? fun index => do
    let contract ← contracts[index]?
    guard (destination == ofK (gpow contract.helper.entry))
    construct ast raw contracts index start map premises bases statement

end LeanVmSecurity.Recursion.Translation.Dsl.LoopEntrySynthesis
