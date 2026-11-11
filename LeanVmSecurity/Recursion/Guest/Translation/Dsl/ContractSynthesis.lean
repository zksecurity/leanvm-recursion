/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ArgumentSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PreconditionSynthesis

/-! Untrusted call search constructs exact source-parameter transfers and checked references to complete callee contracts. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ContractSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Base-field evidence uses actual instruction operands or pure frame addresses. -/
def base (bases : List Term) (term : Term) : Option BaseProof :=
  if let some (_, index) := bases.zipIdx.find? (fun pair => pair.1 == term) then some (.premise index)
  else match term with
  | .frame offset => some (.frame offset)
  | .constant value => if IsInK value then some (.constant (value.limb 0)) else none
  | .add left right => do pure (.add (← base bases left) (← base bases right))
  | .mul left right => do pure (.mul (← base bases left) (← base bases right))
  | _ => none

/-- Every scalar or buffer transfer retains both exact advised pointers and all by-value cells. -/
def transfer (premises : List Equation) (index : DerivationIndex) (bases : List Term) (shape : Shape)
    (actual formal : AbiValue) : Option AbiTransferEvidence := do
  match shape, actual, formal with
  | .scalar, .scalar a, .scalar b => pure (.scalar (← Derive.equalityIndexed premises index a b))
  | .stackBuf n, .buffer a i m, .buffer b j k =>
    guard (m = n ∧ k = n)
    let cells ← (List.range n).mapM fun offset =>
      Derive.equalityIndexed premises index (a.cell (i * gpow offset)) (b.cell (j * gpow offset))
    pure (.buffer (← base bases a) (← base bases b) cells)
  | _, _, _ => none

/-- Reconstruct every template parameter using the selected complete contract's exact formal locations. -/
def parameters (ast : Ast) (caller formal : FrameMap) (frame : Term)
    (premises : List Equation) (index : DerivationIndex) (bases : List Term) : List Param → List Expr → Option (List CallParameterEvidence)
  | [], [] => some []
  | ⟨_, .const⟩ :: ps, _ :: es => return .const :: (← parameters ast caller formal frame premises index bases ps es)
  | ⟨name, .runtime shape⟩ :: ps, e :: es => do
    let binding ← formal.lookup name
    let expected ← binding.location.term.inFrame frame
    let (expression, value) ← ArgumentSynthesis.expression ast caller premises e
    let actual ← value.abi
    let evidence ← transfer premises index bases shape actual expected
    pure (.runtime binding.location expression evidence :: (← parameters ast caller formal frame premises index bases ps es))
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
  let search := Derive.searchIndex facts.1 (Derive.defined facts.1)
  let equality := Derive.equalityIndexed facts.1 search
  let evidence : ContractCalls.Certificate := {
    index := index
    code := []
    condition := condition
    destination := destination
    frame := frame
    frameProof := ← base facts.2 pointer
    conditionProof := ← equality (.local (gpow condition)) (.constant 1)
    destinationProof := ← equality (.local (gpow destination)) (.constant (ofK (gpow contract.home.entry)))
    pcProof := ← equality (.load pointer 1) (.constant (ofK (gpow (start + 1))))
    fpProof := ← equality (.load pointer g) (.frame 1)
    parameters := ← parameters ast caller contract.map pointer facts.1 search facts.2 source.params args
    preconditions := ← contract.equations.mapM (fun eq => PreconditionSynthesis.establishedIndexed facts.1 search ⟨eq.left.inFrame pointer, eq.right.inFrame pointer⟩) }
  let _ ← ContractCalls.check ast raw contracts start caller premises bases name args evidence
  pure evidence

/-- Exact literal jump targets bound candidate search before any complete contract is constructed. -/
def target (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (premises : List Equation) : Option E := do
  let .jump _ destination _ ← raw[start]? | none
  let search := Derive.searchIndex premises (Derive.defined premises)
  let (.constant target, _) ← Derive.normalizeIndexed search [] 16 [] (.local (gpow destination)) | none
  pure target

/-- Candidate search cannot bypass the independent call checker or silently remove a source call. -/
def candidate (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (start : Nat) (caller : FrameMap) (premises : List Equation) (bases : List Term)
    (name : String) (args : List Expr) : Option ContractCalls.Certificate := do
  let source ← ast.function name
  let specialized ← caller.specialize ast source.params args source.body
  let destination ← target raw start premises
  (List.range contracts.size).findSome? fun index => do
    let contract ← contracts[index]?
    guard (destination == ofK (gpow contract.home.entry))
    guard (SyntaxEquality.statements specialized contract.home.source.body)
    construct ast raw contracts index start caller premises bases name args

/-- Advisory missing requirements retain the exact callee frame and original source specialization. -/
def requirements (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract)
    (start : Nat) (caller : FrameMap) (premises : List Equation) (name : String) (args : List Expr) : Option (List Equation) := do
  let source ← ast.function name
  let specialized ← caller.specialize ast source.params args source.body
  let destination ← target raw start premises
  let .jump _ _ frame ← raw[start]? | none
  let pointer := Term.local (gpow frame)
  contracts.toList.findSome? fun contract => do
    guard (destination == ofK (gpow contract.home.entry))
    guard (SyntaxEquality.statements specialized contract.home.source.body)
    pure (contract.equations.map (Postconditions.inFrame pointer))

end LeanVmSecurity.Recursion.Translation.Dsl.ContractSynthesis
