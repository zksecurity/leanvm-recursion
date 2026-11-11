/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopContract
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopComparison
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
  /-- The actual condition has precisely the source counter difference's zero decision. -/
  comparison : LoopComparison.Evidence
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
  equations : List EquationCases.Evidence
  /-- Every first-frame base-field invariant is established. -/
  bases : List BaseProof
  /-- An untaken entry proves every postcondition from the caller facts and exact empty-loop equality. -/
  emptyPostconditions : List Preconditions.Evidence := []
  /-- The actual initial counter and stopping value establish every finite helper domain. -/
  domain : List Preconditions.Evidence := []
  /-- Every equation at the initial finite cutpoint is derived at the actual advised helper frame. -/
  cutpoint : List Preconditions.Evidence := []

/-- Even an untaken loop-entry jump demands its actual condition, destination and advised frame operands. -/
def Certificate.facts (certificate : Certificate) (premises : List Equation) (bases : List Term) :
    List Equation × List Term :=
  let jump := Instr.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
  (premises ++ instructionReadEquations jump, bases ++ instructionBaseFacts jump)

/-- A complete source loop exports its exact enclosing-frame postconditions after the checked helper returns. -/
def Certificate.established (certificate : Certificate) (contract : LoopContract.Contract)
    (premises : List Equation) (bases : List Term) : List Equation × List Term :=
  let setup := certificate.facts premises bases
  (setup.1 ++ contract.postconditions, setup.2)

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
  guard (LoopComparison.check facts.1 (.local (gpow certificate.condition)) (.constant (ofK (gpow lo))) stop certificate.comparison)
  guard (checkTermEq facts.1 (.local (gpow certificate.destination)) (.constant (ofK (gpow contract.helper.entry))) certificate.destinationProof)
  guard (checkTermEq facts.1 (.load pointer 1) (.constant (ofK (gpow (start + 1)))) certificate.pcProof)
  guard (checkTermEq facts.1 (.load pointer g) (.frame 1) certificate.fpProof)
  guard (checkTermEq facts.1 (.load pointer (gpow 2)) (.constant (ofK (gpow lo))) certificate.counterProof)
  guard (checkTermEq facts.1 (contract.stop.inFrame pointer) stop certificate.stopProof)
  guard (LoopState.checkEquations facts.1 pointer contract.equations certificate.equations)
  guard (LoopState.checkBases facts.2 pointer contract.bases certificate.bases)
  guard (Postconditions.check (facts.1 ++ [⟨.constant (ofK (gpow lo)), stop⟩])
    contract.postconditions certificate.emptyPostconditions)
  guard (CounterDomain.check contract.domain facts.1 lo stop certificate.domain)
  guard (Postconditions.check facts.1 ((contract.cutpoint lo).map (Postconditions.inFrame pointer)) certificate.cutpoint)
  pure (contract, stop)

/-- Checked helper entry and complete loop contracts execute the original loop and resume the exact caller successor. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array LoopContract.Contract)
    (sound : ∀ contract ∈ contracts.toList, LoopContract.Correct ast raw contract)
    (start : Nat) (map : FrameMap) (premises : List Equation) (bases : List Term)
    (statement : Stmt) (certificate : Certificate) (contract : LoopContract.Contract) (stop : Term)
    (checked : check ast raw contracts start map premises bases statement certificate = some (contract, stop))
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (initialized : GlobalInitialization.Facts raw image.read) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ remaining, Statement ast image.read env statement (.next env) ∧ remaining < steps ∧
      (∀ eq ∈ (certificate.established contract premises bases).1, eq.Holds image.read fp) ∧
      (∀ term ∈ (certificate.established contract premises bases).2, BaseFact image.read fp term) ∧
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
  obtain ⟨basesChecked, tail⟩ := guard_some tail
  obtain ⟨emptyPostChecked, tail⟩ := guard_some tail
  obtain ⟨domainChecked, tail⟩ := guard_some tail
  obtain ⟨cutpointChecked, same⟩ := guard_some tail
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
    obtain ⟨condition, conditionRead, conditionZero⟩ := LoopComparison.sound _ _ _ _ certificate.comparison
      image.read fp established.1 (ofK (gpow lo)) (ofK boundValue) rfl upperRead comparisonChecked
    obtain ⟨target, destinationRead, destination⟩ := checkTermEq_sound _ _ _ certificate.destinationProof image.read fp established.1 destinationChecked
    cases destination
    have successor := LoopComparison.execute image.read ⟨gpow start, fp⟩ next
      (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
      (gpow contract.helper.entry) callee condition (ofK (gpow lo)) (ofK boundValue) conditionRead conditionZero destinationRead frameRead executed
    have finish : ∃ remaining, Loop ast image.read env contract.counter contract.body (gpow lo) boundValue (.next env) ∧
        remaining ≤ restSteps ∧ run (Range.program raw) image remaining ⟨gpow (start + 1), fp⟩ = some (Regs.final (Range.program raw)) ∧
        (∀ equation ∈ contract.postconditions, equation.Holds image.read fp) := by
      by_cases stopped : gpow lo = boundValue
      · have equal := congrArg ofK stopped
        rw [ite_eq_left equal] at successor
        subst next
        have emptyValid : ∀ equation ∈ (certificate.facts premises bases).1 ++ [⟨.constant (ofK (gpow lo)), stop⟩],
            equation.Holds image.read fp := by
          intro equation member
          rcases List.mem_append.mp member with old | current
          · exact established.1 equation old
          · have same : equation = ⟨.constant (ofK (gpow lo)), stop⟩ := List.mem_singleton.mp current
            subst equation
            exact ⟨ofK boundValue, congrArg some equal, upperRead⟩
        exact ⟨restSteps, stopped ▸ Loop.done, Nat.le_refl _,
          by simpa only [Regs.next, gpow_succ] using suffix,
          Postconditions.sound _ _ _ emptyPostChecked image memoryBound fp emptyValid⟩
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
        have domain : contract.CounterHolds image.read callee (gpow lo) boundValue := by
          cases selectedDomain : contract.domain with
          | all => simp only [LoopContract.Contract.CounterHolds, selectedDomain]
          | finite capacity =>
            simp only [LoopContract.Contract.CounterHolds, selectedDomain]
            have domainCheck := domainChecked
            simp only [CounterDomain.check, selectedDomain, Bool.and_eq_true, beq_iff_eq] at domainCheck
            have ordered := CounterDomain.sound contract.domain _ lo stop certificate.domain domainChecked
              image memoryBound fp boundValue established.1 upperRead
            rw [selectedDomain] at ordered
            obtain ⟨index, limit, _, upper, _, boundSame⟩ := ordered
            refine ⟨lo, limit, by rw [domainCheck.1]; exact Nat.zero_le _, upper, rfl, boundSame, ?_⟩
            intro equation member
            exact (Postconditions.inFrame_iff pointer equation image.read fp callee frameRead).mp
              ((Postconditions.sound _ _ certificate.cutpoint cutpointChecked image memoryBound fp established.1)
                _ (List.mem_map.mpr ⟨equation, member, rfl⟩))
        exact helperSound image memoryBound initialized env restSteps callee (gpow lo) boundValue (gpow (start + 1)) fp
          outerRepresents stopped domain equations bases actualCounter actualStop actualPc actualFp suffix
    obtain ⟨remaining, loop, count, continuation, postconditions⟩ := finish
    exact ⟨remaining, upper_sound ast map bound stop upperChecked image.read fp boundValue env represented upperRead
      line contract.counter lo contract.body loop, by omega,
      (by
        intro equation member
        rcases List.mem_append.mp member with old | exported
        · exact established.1 equation old
        · exact postconditions equation exported),
      established.2, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.LoopEntry
