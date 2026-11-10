/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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
  let eq := Derive.equality facts.1
  let certificate : LoopEntry.Certificate := {
    index := index, condition := condition, destination := destination, frame := frame
    boundProof := ← ContractSynthesis.base facts.2 stop
    frameProof := ← ContractSynthesis.base facts.2 pointer
    comparison := ← eq (.local (gpow condition)) (.add (.constant (ofK (gpow lo))) stop)
    destinationProof := ← eq (.local (gpow destination)) (.constant (ofK (gpow contract.helper.entry)))
    pcProof := ← eq (.load pointer 1) (.constant (ofK (gpow (start + 1))))
    fpProof := ← eq (.load pointer g) (.frame 1)
    counterProof := ← eq (.load pointer (gpow 2)) (.constant (ofK (gpow lo)))
    stopProof := ← eq (contract.stop.inFrame pointer) stop
    equations := ← contract.equations.mapM fun invariant => eq (invariant.left.inFrame pointer) (invariant.right.inFrame pointer)
    bases := ← contract.bases.mapM fun term => ContractSynthesis.base facts.2 (term.inFrame pointer) }
  let _ ← LoopEntry.check ast raw contracts start map premises bases statement certificate
  pure certificate

/-- Search the finite accepted helper table without omitting a failed source-loop obligation. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array LoopContract.Contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (statement : Stmt) : Option LoopEntry.Certificate :=
  (List.range contracts.size).findSome? fun index => construct ast raw contracts index start map premises bases statement

end LeanVmSecurity.Recursion.Translation.Dsl.LoopEntrySynthesis
