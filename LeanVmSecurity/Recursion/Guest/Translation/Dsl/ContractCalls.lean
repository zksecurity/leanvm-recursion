/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Flow
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.GlobalInitialization
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SyntaxEquality
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Preconditions
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Postconditions

/-! Ordinary calls use already checked complete source contracts with exact specialization and ABI bindings. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ContractCalls
open LeanVmSecurity.Field LeanVmSecurity.Semantics

deriving instance DecidableEq for Shape
deriving instance DecidableEq for Compiler.Location
deriving instance DecidableEq for Compiler.FrameBinding


/-- A reusable function contract retains its complete specialized source and exact formal environment. -/
structure Contract where
  /-- The exact compiler range, return shapes and specialized source body. -/
  home : Compiler.Function
  /-- Every original formal, including its checked Const reading and exact runtime ABI location. -/
  map : FrameMap
  /-- Every source-side assumption must be discharged independently at each exact caller frame. -/
  equations : List Equation := []
  /-- Every caller-visible consequence must be proved by the complete function body. -/
  postconditions : List Equation := []

/-- A complete function body returns explicitly or falls through with no results. -/
def Completed (ast : Ast) (read : K → Option E) (env : Env) (body : List Stmt) (values : List Value) : Prop :=
  Block ast read env body (.returned values) ∨ values = [] ∧ ∃ final, Block ast read env body (.next final)

/-- Complete bodies reconstruct invocation using the source's existing explicit or implicit return constructor. -/
theorem Completed.invoke (ast : Ast) (read : K → Option E) (caller env : Env) (name : String)
    (args : List Expr) (source : Func) (specialized : List Stmt) (actual output : List Value)
    (found : ast.function name = some source) (notInline : source.inline = false)
    (parameters : Parameters ast read caller false source.params args env)
    (specialization : specializeBody ast caller source.params args source.body = some specialized)
    (body : Completed ast read env specialized actual)
    (transfers : List.Forall₂ (fun shape pair => Transfer read shape pair.1 pair.2) source.returns (actual.zip output))
    (widthX : actual.length = source.returns.length) (widthY : output.length = source.returns.length) :
    Invoke ast read caller name args output := by
  rcases body with explicit | ⟨rfl, final, fallthrough⟩
  · exact .body found (notInline ▸ parameters) specialization explicit
      (by simpa only [notInline, Bool.false_eq_true, ↓reduceIte] using transfers) widthX widthY
  · have empty : source.returns = [] := List.eq_nil_of_length_eq_zero widthX.symm
    have outputEmpty : output = [] := List.eq_nil_of_length_eq_zero (widthY.trans (congrArg List.length empty))
    rw [outputEmpty]
    exact .fallthrough found empty (notInline ▸ parameters) specialization fallthrough

/-- Contract correctness includes every source assertion, result transfer and actual shorter saved-caller continuation. -/
def Correct (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contract : Contract) : Prop :=
  ∀ {κ : Nat} (image : MemImage κ), κ ≤ maxLogMem → GlobalInitialization.Facts raw image.read → ∀ (steps : Nat) (fp pc caller : K) (env : Env),
    contract.map.Represents env image.read fp →
    (∀ eq ∈ contract.equations, eq.Holds image.read fp) →
    (∀ term ∈ ([] : List Term), BaseFact image.read fp term) →
    image.read fp = some (ofK pc) → image.read (fp * g) = some (ofK caller) →
    run (Range.program raw) image steps ⟨gpow contract.home.entry, fp⟩ = some (Regs.final (Range.program raw)) →
    ∃ actual output remaining, Completed ast image.read env contract.home.source.body actual ∧
      valueTuple image.read fp (Range.results (2 + contract.home.argumentCells) contract.home.source.returns) = some output ∧
      List.Forall₂ (fun shape pair => Transfer image.read shape pair.1 pair.2) contract.home.source.returns (actual.zip output) ∧
      actual.length = contract.home.source.returns.length ∧ output.length = contract.home.source.returns.length ∧ remaining < steps ∧
      run (Range.program raw) image remaining ⟨pc, caller⟩ = some (Regs.final (Range.program raw)) ∧
      (∀ equation ∈ contract.postconditions, equation.Holds image.read fp)

/-- Check the named source invocation against one exact previously validated specialized contract. -/
def target (ast : Ast) (caller : FrameMap) (frame : Term) (premises : List Equation) (bases : List Term)
    (contract : Contract) (name : String) (args : List Expr) (parameters : List CallParameterEvidence) : Bool :=
  match ast.function name, checkCallParameters ast caller frame premises bases
      ((ast.function name).map (·.params) |>.getD []) args parameters,
      (ast.function name).bind (fun source => caller.specialize ast source.params args source.body) with
  | some source, some formal, some specialized => !source.inline &&
      decide (formal = contract.map) && (SyntaxEquality.statements specialized contract.home.source.body) && decide (source.returns = contract.home.source.returns)
  | _, _, _ => false

/-- A call certificate binds one checked contract reference, all source arguments and the actual VM setup and operands. -/
structure Certificate where
  /-- The index of a complete previously accepted function contract. -/
  index : Nat
  /-- Exact nonjump setup instructions before the actual call. -/
  code : List Instr
  /-- The actual unconditional-call condition cell. -/
  condition : Nat
  /-- The actual callee-entry cell. -/
  destination : Nat
  /-- The actual advised callee-frame cell. -/
  frame : Nat
  /-- The actual advised frame is a defined base-field value. -/
  frameProof : BaseProof
  /-- The actual call condition is one. -/
  conditionProof : EqualityProof
  /-- The actual call destination is the selected contract entry. -/
  destinationProof : EqualityProof
  /-- The advised frame saves the exact instruction following the call. -/
  pcProof : EqualityProof
  /-- The advised frame saves the exact current caller frame. -/
  fpProof : EqualityProof
  /-- Every source parameter has its exact Const substitution or runtime transfer. -/
  parameters : List CallParameterEvidence
  /-- Every contract assumption is proved on the actual caller image before invoking the callee. -/
  preconditions : List Preconditions.Evidence := []

/-- A call exports its setup constraints and every demanded read and base operand of the actual jump. -/
def Certificate.facts (certificate : Certificate) (start : Nat) (premises : List Equation) (bases : List Term) :
    List Equation × List Term :=
  let setup := extendFacts start certificate.code premises bases
  let jump := Instr.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
  (setup.1 ++ instructionReadEquations jump, setup.2 ++ instructionBaseFacts jump)

/-- Complete calls export only the setup facts and independently proved callee postconditions at its actual frame. -/
def Certificate.established (certificate : Certificate) (contract : Contract) (start : Nat)
    (premises : List Equation) (bases : List Term) : List Equation × List Term :=
  let setup := certificate.facts start premises bases
  (setup.1 ++ contract.postconditions.map (Postconditions.inFrame (.local (gpow certificate.frame))), setup.2)

/-- Check one ordinary call through a finite previously validated contract table. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array Contract)
    (start : Nat) (caller : FrameMap) (premises : List Equation) (bases : List Term)
    (name : String) (args : List Expr) (certificate : Certificate) : Option Contract := do
  let contract ← contracts[certificate.index]?
  guard (checkInterval (Range.program raw) start certificate.code)
  let pc := start + certificate.code.length
  guard (checkCallJump raw pc certificate.condition certificate.destination certificate.frame)
  let facts := certificate.facts start premises bases
  let pointer := Term.local (gpow certificate.frame)
  guard (checkBase facts.2 pointer certificate.frameProof)
  guard (target ast caller pointer facts.1 facts.2 contract name args certificate.parameters)
  guard (Preconditions.check facts.1 pointer contract.equations certificate.preconditions)
  guard (checkTermEq facts.1 (.local (gpow certificate.condition)) (.constant 1) certificate.conditionProof)
  guard (checkTermEq facts.1 (.local (gpow certificate.destination))
    (.constant (ofK (gpow contract.home.entry))) certificate.destinationProof)
  guard (checkTermEq facts.1 (.load pointer 1) (.constant (ofK (gpow (pc + 1)))) certificate.pcProof)
  guard (checkTermEq facts.1 (.load pointer g) (.frame 1) certificate.fpProof)
  pure contract

/-- Exact target checking binds the actual source parameters and specialized body to a known complete contract. -/
theorem target_sound (ast : Ast) (caller : FrameMap) (frame : Term) (premises : List Equation) (bases : List Term)
    (contract : Contract) (name : String) (args : List Expr) (parameters : List CallParameterEvidence)
    (checked : target ast caller frame premises bases contract name args parameters = true)
    (read : K → Option E) (fp callee : K) (env : Env) (represented : caller.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (baseValid : ∀ term ∈ bases, BaseFact read fp term)
    (pointer : frame.eval read fp = some (ofK callee)) :
    ∃ source formal, ast.function name = some source ∧ source.inline = false ∧
      Parameters ast read env false source.params args formal ∧ contract.map.Represents formal read callee ∧
      specializeBody ast env source.params args source.body = some contract.home.source.body ∧
      source.returns = contract.home.source.returns := by
  unfold target at checked
  split at checked
  next source formal specialized found params specializedAt =>
    have params : checkCallParameters ast caller frame premises bases source.params args parameters = some formal := by
      simpa only [found, Option.map_some, Option.getD_some] using params
    have specializedAt : caller.specialize ast source.params args source.body = some specialized := by
      simpa only [found, Option.bind_some] using specializedAt
    obtain ⟨checks, shapes⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨checks, same⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨inline, formalSame⟩ := Bool.and_eq_true_iff.mp checks
    have inline : source.inline = false := by simpa only [Bool.not_eq_true'] using inline
    have formalSame := of_decide_eq_true formalSame
    have same := (SyntaxEquality.statements_iff _ _).mp same
    have shapes := of_decide_eq_true shapes
    rw [formalSame] at params
    obtain ⟨formalEnv, sourceParameters, formalRepresented⟩ := checkCallParameters_sound ast caller frame premises bases
      read fp callee env represented valid baseValid pointer source.params args parameters contract.map params
    refine ⟨source, formalEnv, found, inline, sourceParameters, formalRepresented, ?_, shapes⟩
    have sourceSame := caller.specialize_sound ast source.params args source.body env read fp represented
    exact sourceSame ▸ (specializedAt.trans (congrArg some same))
  next => cases checked


/-- Caller-visible results retain the actual advised callee frame and every ABI offset. -/
def results (frame : Term) : Nat → List Shape → List ValueTerm
  | _, [] => []
  | offset, .scalar :: rest => .scalar (.load frame (gpow offset)) :: results frame (offset + 1) rest
  | offset, .stackBuf size :: rest => .bufferAt frame (gpow offset) size :: results frame (offset + size) rest


/-- Rebasing all ABI results preserves scalar reads and exact physical buffer bases, including empty runs. -/
theorem results_sound (frame : Term) (offset : Nat) (shapes : List Shape)
    (read : K → Option E) (caller callee : K) (pointer : frame.eval read caller = some (ofK callee)) :
    valueTuple read caller (results frame offset shapes) = valueTuple read callee (Range.results offset shapes) := by
  induction shapes generalizing offset with
  | nil => simp only [results, Range.results, valueTuple, List.mapM_nil]
  | cons shape shapes ih =>
    have tuple (left right : ValueTerm) (same : left.eval read caller = right.eval read callee)
        (next : Nat) :
        valueTuple read caller (left :: results frame next shapes) =
          valueTuple read callee (right :: Range.results next shapes) := by
      have tail := ih next
      unfold valueTuple at tail ⊢
      rw [List.mapM_cons, List.mapM_cons, same, tail]
    cases shape with
    | scalar =>
      apply tuple (.scalar (.load frame (gpow offset))) (.scalar (.local (gpow offset))) _ (offset + 1)
      exact congrArg (Option.map Value.scalar) (Term.inFrame_sound frame (.local (gpow offset)) read caller callee pointer)
    | stackBuf size =>
      apply tuple (.bufferAt frame (gpow offset) size) (.buffer (gpow offset) size) _ (offset + size)
      exact (AbiValue.buffer_resolve read caller frame (gpow offset) size).symm.trans
        (ValueTerm.inFrame_sound frame (.buffer (gpow offset) size) (.buffer frame (gpow offset) size)
          read caller callee pointer rfl)


/-- Accepted contract calls execute the named source invocation and resume the exact caller after strictly fewer VM steps. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array Contract)
    (sound : ∀ contract ∈ contracts.toList, Correct ast raw contract)
    (start : Nat) (caller : FrameMap) (premises : List Equation) (bases : List Term) (name : String) (args : List Expr)
    (certificate : Certificate) (contract : Contract)
    (checked : check ast raw contracts start caller premises bases name args certificate = some contract)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (initialized : GlobalInitialization.Facts raw image.read) (fp : K) (env : Env) (represented : caller.Represents env image.read fp)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (steps : Nat) (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ values remaining, Invoke ast image.read env name args values ∧
      valueTuple image.read fp (results (.local (gpow certificate.frame)) (2 + contract.home.argumentCells) contract.home.source.returns) = some values ∧
      (∀ eq ∈ (certificate.established contract start premises bases).1, eq.Holds image.read fp) ∧
      (∀ term ∈ (certificate.established contract start premises bases).2, BaseFact image.read fp term) ∧
      remaining < steps ∧ run (Range.program raw) image remaining ⟨gpow (start + certificate.code.length + 1), fp⟩ =
        some (Regs.final (Range.program raw)) := by
  obtain ⟨selected, found, tail⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨interval, tail⟩ := guard_some tail
  obtain ⟨jumpChecked, tail⟩ := guard_some tail
  obtain ⟨baseChecked, tail⟩ := guard_some tail
  obtain ⟨targetChecked, tail⟩ := guard_some tail
  obtain ⟨preconditionsChecked, tail⟩ := guard_some tail
  obtain ⟨conditionChecked, tail⟩ := guard_some tail
  obtain ⟨destinationChecked, tail⟩ := guard_some tail
  obtain ⟨pcChecked, tail⟩ := guard_some tail
  obtain ⟨fpChecked, same⟩ := guard_some tail
  cases same
  have prefixValid := extendFacts_sound raw image start steps fp certificate.code premises bases valid baseValid interval execution
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start certificate.code interval
  obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image certificate.code start steps fp before fetched execution
  have actual := checkCallJump_sound raw _ _ _ _ jumpChecked
  have fetch := Range.fetch_raw raw _ _ (by change _ < 2 ^ 19 - 1 at before; omega) actual
  have notFinal := beforeSentinel (Range.program raw) (start + certificate.code.length) fp before
  have established : (∀ eq ∈ (certificate.facts start premises bases).1, eq.Holds image.read fp) ∧
      (∀ term ∈ (certificate.facts start premises bases).2, BaseFact image.read fp term) := by
    cases restSteps with
    | zero => exact False.elim (notFinal (Option.some.inj suffix))
    | succ remaining =>
      have nextRun := suffix
      rw [run_succ_of_ne notFinal] at nextRun
      obtain ⟨next, head, _⟩ := Option.bind_eq_some_iff.mp nextRun
      have executed := execute_of_step fetch head
      let jump := Instr.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
      have reads := instructionReadEquations_sound image.read ⟨gpow (start + certificate.code.length), fp⟩ next jump executed
      have memberships := instructionBaseFacts_sound image.read ⟨gpow (start + certificate.code.length), fp⟩ next jump executed
      constructor
      · intro eq member
        rcases List.mem_append.mp member with old | current
        · exact prefixValid.1 eq old
        · exact reads eq current
      · intro term member
        rcases List.mem_append.mp member with old | current
        · exact prefixValid.2 term old
        · exact memberships term current
  obtain ⟨callee, pointer⟩ := checkBase_sound _ _ certificate.frameProof image.read fp established.2 baseChecked
  obtain ⟨source, formal, sourceFound, notInline, parameters, formalRepresented, specialized, shapes⟩ :=
    target_sound ast caller _ _ _ contract name args certificate.parameters targetChecked image.read fp callee env represented
      established.1 established.2 pointer
  obtain ⟨condition, hc, hone⟩ := checkTermEq_sound _ _ _ certificate.conditionProof image.read fp established.1 conditionChecked
  cases hone
  obtain ⟨destination, hd, hentry⟩ := checkTermEq_sound _ _ _ certificate.destinationProof image.read fp established.1 destinationChecked
  cases hentry
  obtain ⟨saved, hp, hpc⟩ := checkTermEq_sound _ _ _ certificate.pcProof image.read fp established.1 pcChecked
  cases hpc
  have savedPc : image.read callee = some (ofK (gpow (start + certificate.code.length + 1))) := by
    simpa only [mul_one] using (Term.cell_sound (.local (gpow certificate.frame)) 1 image.read fp callee pointer).symm.trans hp
  obtain ⟨saved, hs, hfp⟩ := checkTermEq_sound _ _ _ certificate.fpProof image.read fp established.1 fpChecked
  have exactFrame : saved = ofK fp := by simpa only [Term.eval, mul_one] using Option.some.inj hfp.symm
  subst saved
  have savedFp : image.read (callee * g) = some (ofK fp) := by
    rw [← Term.cell_sound (.local (gpow certificate.frame)) g image.read fp callee pointer]
    exact hs
  obtain ⟨calleeSteps, callCount, calleeRun⟩ := jump_split (Range.program raw) image _ fp restSteps
    (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame) (gpow contract.home.entry) callee
    (beforeSentinel (Range.program raw) _ fp before) fetch hc hd pointer suffix
  have member : contract ∈ contracts.toList := by
    obtain ⟨bound, same⟩ := Array.getElem?_eq_some_iff.mp found
    exact List.mem_toArray.mp (Array.mem_of_getElem same)
  obtain ⟨actualValues, output, remaining, body, tuple, transfers, widthX, widthY, decrease, continuation, postconditions⟩ :=
    sound contract member image memoryBound initialized calleeSteps callee _ fp formal formalRepresented
      (Preconditions.sound _ _ contract.equations certificate.preconditions preconditionsChecked image memoryBound fp callee pointer established.1)
      (by intro eq member; cases member) savedPc savedFp calleeRun
  have invocation : Invoke ast image.read env name args output :=
    Completed.invoke ast image.read env formal name args source contract.home.source.body actualValues output
      sourceFound notInline parameters specialized body (shapes.symm ▸ transfers)
      (shapes.symm ▸ widthX) (shapes.symm ▸ widthY)
  exact ⟨output, remaining, invocation,
    (results_sound (.local (gpow certificate.frame)) _ _ image.read fp callee pointer).trans tuple,
    (by
      intro equation member
      rcases List.mem_append.mp member with old | exported
      · exact established.1 equation old
      · exact Postconditions.rebase_sound contract.postconditions (.local (gpow certificate.frame))
          image.read fp callee pointer postconditions equation exported),
    established.2, by omega, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.ContractCalls
