/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopContract
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopTail
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MapAgreement

/-! Source loop entries check the actual conditional helper jump and every first-frame invariant. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopEntry
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The source stopping term retains its static generator power or exact evaluated runtime expression. -/
def upper (ast : Ast) (map : FrameMap) : Bound → Option Term
  | .const n => some (.constant (ofK (gpow n)))
  | .runtime expression => do
    let .scalar term ← map.encode ast expression | none
    pure term

/-- An exact source loop is reconstructed from its checked stopping term and complete loop derivation. -/
theorem upper_sound (ast : Ast) (map : FrameMap) (bound : Bound) (term : Term)
    (checked : upper ast map bound = some term) (read : K → Option E) (fp stop : K)
    (env : Env) (represented : map.Represents env read fp) (evaluated : term.eval read fp = some (ofK stop))
    (line : Nat) (name : String) (lo : Nat) (body : List Stmt)
    (loop : Loop ast read env name body (gpow lo) stop (.next env)) :
    Statement ast read env (.for_ line name lo bound body) (.next env) := by
  cases bound with
  | const n =>
    cases checked
    have same : gpow n = stop := ofK_injective (Option.some.inj evaluated)
    exact .forConst (same ▸ loop)
  | runtime expression =>
    obtain ⟨value, encoded, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases value <;> try cases tail
    exact .forRuntime (map.encode_sound ast env read fp represented expression _ _ encoded
      (congrArg (Option.map Value.scalar) evaluated)) loop

/-- Every conditional helper call retains its exact callee index, jump operands and first-frame preservation evidence. -/
structure Certificate where
  /-- Index of a complete already checked source-loop contract. -/
  index : Nat
  /-- Actual conditional jump operand. -/
  condition : Nat
  /-- Actual helper-entry operand. -/
  destination : Nat
  /-- Actual advised helper-frame operand. -/
  frame : Nat
  /-- The stopping term is a defined base-field value. -/
  boundProof : BaseProof
  /-- The advised helper frame is a defined base-field value. -/
  frameProof : BaseProof
  /-- The condition is exactly the initial source counter XOR its stopping value. -/
  comparison : EqualityProof
  /-- The helper target is its complete compiled entry. -/
  destinationProof : EqualityProof
  /-- The first helper frame saves the exact caller successor. -/
  pcProof : EqualityProof
  /-- The first helper frame saves the exact caller frame. -/
  fpProof : EqualityProof
  /-- The helper receives exactly the source's initial counter. -/
  counterProof : EqualityProof
  /-- The helper's stopping term is the source's exact stopping value. -/
  stopProof : EqualityProof
  /-- Every first-frame invariant equation is established. -/
  equations : List EqualityProof
  /-- Every first-frame base-field invariant is established. -/
  bases : List BaseProof

/-- Even an untaken loop-entry jump demands its actual condition, destination and advised frame operands. -/
def Certificate.facts (certificate : Certificate) (premises : List Equation) (bases : List Term) :
    List Equation × List Term :=
  let jump := Instr.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
  (premises ++ instructionReadEquations jump, bases ++ instructionBaseFacts jump)

/-- A loop entry binds the complete original source iteration, exact enclosing environment and every first-frame fact. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array LoopContract.Contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (statement : Stmt) (certificate : Certificate) : Option (LoopContract.Contract × Term) := do
  let contract ← contracts[certificate.index]?
  let .for_ _ counter lo bound body := statement | none
  guard (counter = contract.counter ∧ SyntaxEquality.statements body contract.body)
  guard (map.agrees contract.outer)
  let stop ← upper ast map bound
  guard (start < 2 ^ 19 - 1)
  guard (checkCallJump raw start certificate.condition certificate.destination certificate.frame)
  let facts := certificate.facts premises bases
  let pointer := Term.local (gpow certificate.frame)
  guard (checkBase facts.2 stop certificate.boundProof)
  guard (checkBase facts.2 pointer certificate.frameProof)
  guard (checkTermEq facts.1 (.local (gpow certificate.condition)) (.add (.constant (ofK (gpow lo))) stop) certificate.comparison)
  guard (checkTermEq facts.1 (.local (gpow certificate.destination)) (.constant (ofK (gpow contract.helper.entry))) certificate.destinationProof)
  guard (checkTermEq facts.1 (.load pointer 1) (.constant (ofK (gpow (start + 1)))) certificate.pcProof)
  guard (checkTermEq facts.1 (.load pointer g) (.frame 1) certificate.fpProof)
  guard (checkTermEq facts.1 (.load pointer (gpow 2)) (.constant (ofK (gpow lo))) certificate.counterProof)
  guard (checkTermEq facts.1 (contract.stop.inFrame pointer) stop certificate.stopProof)
  guard (LoopState.checkEquations facts.1 pointer contract.equations certificate.equations)
  guard (LoopState.checkBases facts.2 pointer contract.bases certificate.bases)
  pure (contract, stop)

/-- Checked helper entry and complete loop contracts execute the original loop and resume the exact caller successor. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array LoopContract.Contract)
    (sound : ∀ contract ∈ contracts.toList, LoopContract.Correct ast raw contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (statement : Stmt) (certificate : Certificate) (contract : LoopContract.Contract) (stop : Term)
    (checked : check ast raw contracts start map premises bases statement certificate = some (contract, stop))
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ remaining, Statement ast image.read env statement (.next env) ∧ remaining < steps ∧
      (∀ eq ∈ (certificate.facts premises bases).1, eq.Holds image.read fp) ∧
      (∀ term ∈ (certificate.facts premises bases).2, BaseFact image.read fp term) ∧
      run (Range.program raw) image remaining ⟨gpow (start + 1), fp⟩ = some (Regs.final (Range.program raw)) := by
  obtain ⟨selected, found, tail⟩ := Option.bind_eq_some_iff.mp checked
  cases statement <;> try cases tail
  rename_i line counter lo bound body
  obtain ⟨⟨counterSame, bodyChecked⟩, tail⟩ := guard_some tail
  obtain ⟨mapChecked, tail⟩ := guard_some tail
  obtain ⟨upperTerm, upperChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨before, tail⟩ := guard_some tail
  obtain ⟨jumpChecked, tail⟩ := guard_some tail
  obtain ⟨boundChecked, tail⟩ := guard_some tail
  obtain ⟨frameChecked, tail⟩ := guard_some tail
  obtain ⟨comparisonChecked, tail⟩ := guard_some tail
  obtain ⟨destinationChecked, tail⟩ := guard_some tail
  obtain ⟨pcChecked, tail⟩ := guard_some tail
  obtain ⟨fpChecked, tail⟩ := guard_some tail
  obtain ⟨counterChecked, tail⟩ := guard_some tail
  obtain ⟨stopChecked, tail⟩ := guard_some tail
  obtain ⟨equationsChecked, tail⟩ := guard_some tail
  obtain ⟨basesChecked, same⟩ := guard_some tail
  cases same
  subst counter
  have bodySame := (SyntaxEquality.statements_iff body contract.body).mp bodyChecked
  subst body
  have member : contract ∈ contracts.toList := by
    obtain ⟨bound, same⟩ := Array.getElem?_eq_some_iff.mp found
    exact List.mem_toArray.mp (Array.mem_of_getElem same)
  have helperSound : LoopContract.Correct ast raw contract := sound contract member
  have actual := checkCallJump_sound raw start certificate.condition certificate.destination certificate.frame jumpChecked
  have fetch := Range.fetch_raw raw start _ (by omega) actual
  have notFinal := beforeSentinel (Range.program raw) start fp before
  cases steps with
  | zero => exact False.elim (notFinal (Option.some.inj execution))
  | succ restSteps =>
    rw [run_succ_of_ne notFinal] at execution
    obtain ⟨next, head, suffix⟩ := Option.bind_eq_some_iff.mp execution
    have executed := execute_of_step fetch head
    let jump := Instr.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
    have reads := instructionReadEquations_sound image.read ⟨gpow start, fp⟩ next jump executed
    have memberships := instructionBaseFacts_sound image.read ⟨gpow start, fp⟩ next jump executed
    have established : (∀ eq ∈ (certificate.facts premises bases).1, eq.Holds image.read fp) ∧
        (∀ term ∈ (certificate.facts premises bases).2, BaseFact image.read fp term) := by
      constructor
      · intro eq member
        rcases List.mem_append.mp member with old | current
        · exact valid eq old
        · exact reads eq current
      · intro term member
        rcases List.mem_append.mp member with old | current
        · exact baseValid term old
        · exact memberships term current
    let pointer := Term.local (gpow certificate.frame)
    obtain ⟨boundValue, upperRead⟩ := checkBase_sound _ _ certificate.boundProof image.read fp established.2 boundChecked
    obtain ⟨callee, frameRead⟩ := checkBase_sound _ _ certificate.frameProof image.read fp established.2 frameChecked
    obtain ⟨condition, hc, sum⟩ := checkTermEq_sound _ _ _ certificate.comparison image.read fp established.1 comparisonChecked
    have sumValue : ofK (gpow lo) + ofK boundValue = condition := by
      simpa [Term.eval, upperRead] using sum
    have conditionRead : image.read (fp * gpow certificate.condition) = some (ofK (gpow lo) + ofK boundValue) :=
      hc.trans (congrArg some sumValue.symm)
    obtain ⟨target, destinationRead, destination⟩ := checkTermEq_sound _ _ _ certificate.destinationProof image.read fp established.1 destinationChecked
    cases destination
    have successor := LoopTail.execute_compare image.read ⟨gpow start, fp⟩ next
      (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
      (gpow contract.helper.entry) callee (ofK (gpow lo)) (ofK boundValue) conditionRead destinationRead frameRead executed
    have finish : ∃ remaining, Loop ast image.read env contract.counter contract.body (gpow lo) boundValue (.next env) ∧
        remaining ≤ restSteps ∧ run (Range.program raw) image remaining ⟨gpow (start + 1), fp⟩ = some (Regs.final (Range.program raw)) := by
      by_cases stopped : gpow lo = boundValue
      · have equal := congrArg ofK stopped
        rw [ite_eq_left equal] at successor
        subst next
        exact ⟨restSteps, stopped ▸ Loop.done, Nat.le_refl _, by simpa only [Regs.next, gpow_succ] using suffix⟩
      · have different : ofK (gpow lo) ≠ ofK boundValue := fun same => stopped (ofK_injective same)
        rw [ite_eq_right different] at successor
        subst next
        have outerRepresents := map.agrees_represents contract.outer mapChecked env image.read fp represented
        obtain ⟨saved, pcRead, savedPc⟩ := checkTermEq_sound _ _ _ certificate.pcProof image.read fp established.1 pcChecked
        cases savedPc
        have actualPc : image.read callee = some (ofK (gpow (start + 1))) := by
          simpa only [mul_one] using (Term.cell_sound pointer 1 image.read fp callee frameRead).symm.trans pcRead
        obtain ⟨parent, fpRead, parentRead⟩ := checkTermEq_sound _ _ _ certificate.fpProof image.read fp established.1 fpChecked
        have sameParent : parent = ofK fp := by simpa only [Term.eval, mul_one] using Option.some.inj parentRead.symm
        subst parent
        have actualFp : image.read (callee * g) = some (ofK fp) :=
          (Term.cell_sound pointer g image.read fp callee frameRead).symm.trans fpRead
        obtain ⟨initial, counterRead, initialRead⟩ := checkTermEq_sound _ _ _ certificate.counterProof image.read fp established.1 counterChecked
        cases initialRead
        have actualCounter : image.read (callee * gpow 2) = some (ofK (gpow lo)) :=
          (Term.cell_sound pointer (gpow 2) image.read fp callee frameRead).symm.trans counterRead
        obtain ⟨last, stopRead, boundRead⟩ := checkTermEq_sound _ _ _ certificate.stopProof image.read fp established.1 stopChecked
        have sameBound : last = ofK boundValue := Option.some.inj (boundRead.symm.trans upperRead)
        subst last
        have actualStop := (Term.inFrame_sound pointer contract.stop image.read fp callee frameRead).symm.trans stopRead
        have equations := LoopState.checkEquations_sound _ _ _ _ equationsChecked image.read fp callee established.1 frameRead
        have bases := LoopState.checkBases_sound _ _ _ _ basesChecked image.read fp callee established.2 frameRead
        exact helperSound image memoryBound env restSteps callee (gpow lo) boundValue (gpow (start + 1)) fp
          outerRepresents stopped equations bases actualCounter actualStop actualPc actualFp suffix
    obtain ⟨remaining, loop, count, continuation⟩ := finish
    exact ⟨remaining, upper_sound ast map bound stop upperChecked image.read fp boundValue env represented upperRead
      line contract.counter lo contract.body loop, by omega, established.1, established.2, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.LoopEntry
