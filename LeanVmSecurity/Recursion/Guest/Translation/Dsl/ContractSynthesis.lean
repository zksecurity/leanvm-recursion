/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Untrusted call search constructs exact source-parameter transfers and checked references to complete callee contracts. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ContractSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Base-field evidence uses actual instruction operands or pure frame addresses. -/
def base (bases : List Term) : Term → Option BaseProof
  | .frame offset => some (.frame offset)
  | .constant value => if IsInK value then some (.constant (value.limb 0)) else none
  | term => (bases.zipIdx.find? (fun pair => pair.1 == term)).map fun pair => .premise pair.2

/-- Every scalar or buffer transfer retains both exact advised pointers and all by-value cells. -/
def transfer (premises : List Equation) (bases : List Term) (shape : Shape)
    (actual formal : AbiValue) : Option AbiTransferEvidence := do
  match shape, actual, formal with
  | .scalar, .scalar a, .scalar b => pure (.scalar (← Derive.equality premises a b))
  | .stackBuf n, .buffer a i m, .buffer b j k =>
    guard (m = n ∧ k = n)
    let cells ← (List.range n).mapM fun offset =>
      Derive.equality premises (a.cell (i * gpow offset)) (b.cell (j * gpow offset))
    pure (.buffer (← base bases a) (← base bases b) cells)
  | _, _, _ => none

/-- Reconstruct a source argument at its exact ABI term, retaining strict division and denominator evidence. -/
def argument (ast : Ast) (caller : FrameMap) (premises : List Equation) (expression : Expr)
    (expected : AbiValue) : Option (ArgumentEvidence × ValueTerm) := do
  match expression with
  | .fieldDiv a b =>
    let .scalar quotient := expected | none
    let .scalar numerator ← caller.encode ast a | none
    let .scalar denominator ← caller.encode ast b | none
    let evidence := ArgumentEvidence.division quotient
      (← Derive.equality premises (.mul quotient denominator) numerator)
      (← Derive.nonzero premises denominator)
    pure (evidence, ← evidence.check ast caller premises expression)
  | _ => pure (.encoded, ← caller.encode ast expression)

/-- Reconstruct every template parameter using the selected complete contract's exact formal locations. -/
def parameters (ast : Ast) (caller formal : FrameMap) (frame : Term)
    (premises : List Equation) (bases : List Term) : List Param → List Expr → Option (List CallParameterEvidence)
  | [], [] => some []
  | ⟨_, .const⟩ :: ps, _ :: es => return .const :: (← parameters ast caller formal frame premises bases ps es)
  | ⟨name, .runtime shape⟩ :: ps, e :: es => do
    let binding ← formal.lookup name
    let expected ← binding.location.term.inFrame frame
    let (expression, value) ← argument ast caller premises e expected
    let actual ← value.abi
    let evidence ← transfer premises bases shape actual expected
    pure (.runtime binding.location expression evidence :: (← parameters ast caller formal frame premises bases ps es))
  | _, _ => none

/-- Construct one call candidate from the actual next jump and one exact callee-contract index. -/
def construct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (index start : Nat) (caller : FrameMap) (premises : List Equation) (bases : List Term)
    (name : String) (args : List Expr) : Option ContractCalls.Certificate := do
  let contract ← contracts[index]?
  let .jump condition destination frame ← raw[start]? | none
  let source ← ast.function name
  let pointer := Term.local (gpow frame)
  let jump := Instr.jump (gpow condition) (gpow destination) (gpow frame)
  let facts := (premises ++ instructionReadEquations jump, bases ++ instructionBaseFacts jump)
  let evidence : ContractCalls.Certificate := {
    index := index
    code := []
    condition := condition
    destination := destination
    frame := frame
    frameProof := ← base facts.2 pointer
    conditionProof := ← Derive.equality facts.1 (.local (gpow condition)) (.constant 1)
    destinationProof := ← Derive.equality facts.1 (.local (gpow destination)) (.constant (ofK (gpow contract.home.entry)))
    pcProof := ← Derive.equality facts.1 (.load pointer 1) (.constant (ofK (gpow (start + 1))))
    fpProof := ← Derive.equality facts.1 (.load pointer g) (.frame 1)
    parameters := ← parameters ast caller contract.map pointer facts.1 facts.2 source.params args }
  let _ ← ContractCalls.check ast raw contracts start caller premises bases name args evidence
  pure evidence

/-- Candidate search cannot bypass the independent call checker or silently remove a source call. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (start : Nat) (caller : FrameMap) (premises : List Equation) (bases : List Term)
    (name : String) (args : List Expr) : Option ContractCalls.Certificate :=
  (List.range contracts.size).findSome? fun index => construct ast raw contracts index start caller premises bases name args

end LeanVmSecurity.Recursion.Translation.Dsl.ContractSynthesis
