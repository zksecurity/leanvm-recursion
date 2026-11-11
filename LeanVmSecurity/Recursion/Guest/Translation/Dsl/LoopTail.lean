/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopState

/-! Finite loop-tail validation checks actual instructions, saved anchors, all captures and invariant preservation. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopTail
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A loop tail checks the complete linear iteration prefix and its conditional recursive edge and ABI return. -/
structure Certificate where
  /-- Every actual nonjump instruction before the recursive edge. -/
  code : List Instr
  /-- Actual conditional jump operands. -/
  condition : Nat
  /-- Actual recursive destination operand. -/
  destination : Nat
  /-- Actual advised next-frame operand. -/
  frame : Nat
  /-- Actual final return condition operand. -/
  returnCondition : Nat
  /-- The condition is exactly the advanced counter XOR the carried stopping value. -/
  comparison : EqualityProof
  /-- The recursive destination is the helper's exact entry instruction. -/
  destinationProof : EqualityProof
  /-- The falling-through ABI return is unconditional. -/
  returnProof : EqualityProof
  /-- The next frame retains the original saved return PC. -/
  pcProof : EqualityProof
  /-- The next frame retains the original saved enclosing-frame anchor. -/
  fpProof : EqualityProof
  /-- The next frame receives precisely the generator-advanced counter. -/
  counterProof : EqualityProof
  /-- The stopping bound has the same value in the next frame. -/
  stopProof : EqualityProof
  /-- Every invariant equation is re-established in the next frame. -/
  equations : List EquationCases.Evidence
  /-- Every invariant base-field fact is re-established in the next frame. -/
  bases : List BaseProof
  /-- Every carried bound and capture is copied in full to its actual ABI location. -/
  captures : List AbiTransferEvidence

/-- The runtime loop counter advances exactly as in the source Loop judgment. -/
def advanced : Term := .mul (.local (gpow 2)) (.constant (ofK g))

/-- The actual next-frame operand remains symbolic until the VM reads it. -/
def Certificate.pointer (certificate : Certificate) : Term := .local (gpow certificate.frame)

/-- A loop iteration's facts come from its complete bound prefix and all three actual jump operands. -/
def Certificate.facts (certificate : Certificate) (start : Nat)
    (premises : List Equation) (bases : List Term) : List Equation × List Term :=
  let established := extendFacts start certificate.code premises bases
  let jump := Instr.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
  (established.1 ++ instructionReadEquations jump, established.2 ++ instructionBaseFacts jump)

/-- A helper starts with the source loop counter as its exact scalar ABI parameter. -/
def counterParameter (helper : Compiler.Function) (counter : String) : Bool :=
  match helper.source.params.head? with
  | some ⟨name, .runtime .scalar⟩ => name == counter
  | _ => false

/-- Validate every instruction and every finite tail-preservation obligation without runtime unrolling. -/
def check (raw : Array Translation.Pinned.RawInstruction) (helper : Compiler.Function) (counter : String)
    (stop : Term) (premises : List Equation) (bases : List Term) (certificate : Certificate) : Option Unit := do
  guard (helper.check helper.entry)
  guard (counterParameter helper counter)
  guard (helper.source.returns = [])
  guard (certificate.code.length + 2 = helper.size ∧ helper.entry + helper.size < 2 ^ 19 - 1)
  guard (checkInterval (Range.program raw) helper.entry certificate.code)
  guard (checkCallJump raw (helper.entry + certificate.code.length)
    certificate.condition certificate.destination certificate.frame)
  guard (Range.checkReturn raw helper certificate.returnCondition)
  let facts := certificate.facts helper.entry premises bases
  guard (checkTermEq facts.1 (.local (gpow certificate.condition)) (.add advanced stop) certificate.comparison)
  guard (checkTermEq facts.1 (.local (gpow certificate.destination))
    (.constant (ofK (gpow helper.entry))) certificate.destinationProof)
  guard (checkTermEq facts.1 (.local (gpow certificate.returnCondition)) (.constant 1) certificate.returnProof)
  guard (checkTermEq facts.1 (.load certificate.pointer 1) (.local 1) certificate.pcProof)
  guard (checkTermEq facts.1 (.load certificate.pointer g) (.local g) certificate.fpProof)
  guard (checkTermEq facts.1 (.load certificate.pointer (gpow 2)) advanced certificate.counterProof)
  guard (checkTermEq facts.1 (stop.inFrame certificate.pointer) stop certificate.stopProof)
  guard (LoopState.checkEquations facts.1 certificate.pointer premises certificate.equations)
  guard (LoopState.checkBases facts.2 certificate.pointer bases certificate.bases)
  guard (LoopState.checkCaptures facts.1 facts.2 certificate.pointer 3 helper.source.params.tail certificate.captures)

/-- Conditional recursive edges use the actual advised target frame while zero conditions preserve the current frame. -/
theorem execute_compare (read : K → Option E) (regs next : Regs K) (c d f target frame : K) (x y : E)
    (condition : read (regs.fp * c) = some (x + y))
    (destination : read (regs.fp * d) = some (ofK target))
    (pointer : read (regs.fp * f) = some (ofK frame))
    (execution : executeWith read regs (.jump c d f) = some next) :
    next = if x = y then regs.next else ⟨target, frame⟩ := by
  have vc : instructionVC read regs (.jump c d f)
      (fun result => result = if x = y then regs.next else ⟨target, frame⟩) := by
    intro value hv targetValue ht frameValue hf _
    rw [condition] at hv
    rw [destination] at ht
    rw [pointer] at hf
    cases hv; cases ht; cases hf
    simp only [xor_zero_iff, limb_ofK]
    rfl
  exact (instructionVC_iff _ _ _ _).mp vc next execution

/-- The source counter term evaluates to the precise base-field generator advance. -/
theorem advanced_eval (read : K → Option E) (fp current : K)
    (accessed : read (fp * gpow 2) = some (ofK current)) :
    advanced.eval read fp = some (ofK (current * g)) := by
  simp only [advanced, Term.eval, accessed]
  exact congrArg some (ofK_mul current g).symm

/-- A finite tail certificate exports all next-frame invariants and the exact successful VM continuation. -/
theorem check_sound (raw : Array Translation.Pinned.RawInstruction) (helper : Compiler.Function)
    (counter : String) (stop : Term) (premises : List Equation) (bases : List Term) (certificate : Certificate)
    (checked : check raw helper counter stop premises bases certificate = some ())
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp current bound pc parent : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (counterRead : image.read (fp * gpow 2) = some (ofK current))
    (stopRead : stop.eval image.read fp = some (ofK bound))
    (savedPc : image.read fp = some (ofK pc)) (savedFp : image.read (fp * g) = some (ofK parent))
    (execution : run (Range.program raw) image steps ⟨gpow helper.entry, fp⟩ = some (Regs.final (Range.program raw))) :
    (∀ eq ∈ (certificate.facts helper.entry premises bases).1, eq.Holds image.read fp) ∧
    (∀ term ∈ (certificate.facts helper.entry premises bases).2, BaseFact image.read fp term) ∧
    ∃ nextFrame remaining,
      LoopState.Captured image.read fp certificate.pointer 3 helper.source.params.tail ∧
      image.read nextFrame = some (ofK pc) ∧ image.read (nextFrame * g) = some (ofK parent) ∧
      image.read (nextFrame * gpow 2) = some (ofK (current * g)) ∧
      stop.eval image.read nextFrame = some (ofK bound) ∧
      (∀ eq ∈ premises, eq.Holds image.read nextFrame) ∧
      (∀ term ∈ bases, BaseFact image.read nextFrame term) ∧
      ((current * g = bound ∧ steps = certificate.code.length + 2 + remaining ∧
          run (Range.program raw) image remaining ⟨pc, parent⟩ = some (Regs.final (Range.program raw))) ∨
        (current * g ≠ bound ∧ steps = certificate.code.length + 1 + remaining ∧
          run (Range.program raw) image remaining ⟨gpow helper.entry, nextFrame⟩ = some (Regs.final (Range.program raw)))) := by
  obtain ⟨_, rest⟩ := guard_some checked
  obtain ⟨_, rest⟩ := guard_some rest
  obtain ⟨_, rest⟩ := guard_some rest
  obtain ⟨extent, rest⟩ := guard_some rest
  obtain ⟨interval, rest⟩ := guard_some rest
  obtain ⟨jumpChecked, rest⟩ := guard_some rest
  obtain ⟨returnChecked, rest⟩ := guard_some rest
  obtain ⟨comparisonChecked, rest⟩ := guard_some rest
  obtain ⟨destinationChecked, rest⟩ := guard_some rest
  obtain ⟨returnConditionChecked, rest⟩ := guard_some rest
  obtain ⟨pcChecked, rest⟩ := guard_some rest
  obtain ⟨fpChecked, rest⟩ := guard_some rest
  obtain ⟨counterChecked, rest⟩ := guard_some rest
  obtain ⟨stopChecked, rest⟩ := guard_some rest
  obtain ⟨equationsChecked, rest⟩ := guard_some rest
  obtain ⟨basesChecked, rest⟩ := guard_some rest
  have capturesChecked : LoopState.checkCaptures (certificate.facts helper.entry premises bases).1
      (certificate.facts helper.entry premises bases).2 certificate.pointer 3 helper.source.params.tail certificate.captures = true := by
    by_contra rejected
    simp only [guard, rejected, ↓reduceIte] at rest
    cases rest
  have prefixValid := extendFacts_sound raw image helper.entry steps fp certificate.code premises bases valid baseValid interval execution
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) helper.entry certificate.code interval
  obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image certificate.code helper.entry steps fp before fetched execution
  have actualJump := checkCallJump_sound raw _ _ _ _ jumpChecked
  have fetch := Range.fetch_raw raw _ _ (by change _ < 2 ^ 19 - 1 at before; omega) actualJump
  have notFinal := beforeSentinel (Range.program raw) (helper.entry + certificate.code.length) fp before
  cases restSteps with
  | zero => exact False.elim (notFinal (Option.some.inj suffix))
  | succ jumpRemaining =>
    rw [run_succ_of_ne notFinal] at suffix
    obtain ⟨next, head, tail⟩ := Option.bind_eq_some_iff.mp suffix
    have executed := execute_of_step fetch head
    have reads := instructionReadEquations_sound image.read ⟨gpow (helper.entry + certificate.code.length), fp⟩ next
      (.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)) executed
    have memberships := instructionBaseFacts_sound image.read ⟨gpow (helper.entry + certificate.code.length), fp⟩ next
      (.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)) executed
    have established : (∀ eq ∈ (certificate.facts helper.entry premises bases).1, eq.Holds image.read fp) ∧
        (∀ term ∈ (certificate.facts helper.entry premises bases).2, BaseFact image.read fp term) := by
      constructor
      · intro eq member
        rcases List.mem_append.mp member with old | jumpRead
        · exact prefixValid.1 eq old
        · exact reads eq jumpRead
      · intro term member
        rcases List.mem_append.mp member with old | jumpRead
        · exact prefixValid.2 term old
        · exact memberships term jumpRead
    obtain ⟨frameValue, frameRead, frameInside⟩ := memberships (.local (gpow certificate.frame))
      (by simp only [instructionBaseFacts, List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inr trivial))
    obtain ⟨nextFrame, rfl⟩ := (isInK_iff _).mp frameInside
    obtain ⟨condition, conditionRead, sumRead⟩ := checkTermEq_sound _ _ _ certificate.comparison image.read fp established.1 comparisonChecked
    have advance := advanced_eval image.read fp current counterRead
    have sum : (Term.add advanced stop).eval image.read fp = some (ofK (current * g) + ofK bound) := by
      change (advanced.eval image.read fp >>= fun x => stop.eval image.read fp >>= fun y => some (x + y)) = _
      rw [advance, stopRead]
      rfl
    have same := Option.some.inj (sumRead.symm.trans sum)
    subst condition
    obtain ⟨destination, destinationRead, exactDestination⟩ := checkTermEq_sound _ _ _ certificate.destinationProof image.read fp established.1 destinationChecked
    cases exactDestination
    obtain ⟨returnCondition, returnRead, exactReturn⟩ := checkTermEq_sound _ _ _ certificate.returnProof image.read fp established.1 returnConditionChecked
    cases exactReturn
    obtain ⟨saved, nextPcRead, oldPcRead⟩ := checkTermEq_sound _ _ _ certificate.pcProof image.read fp established.1 pcChecked
    have oldPc : saved = ofK pc := Option.some.inj (oldPcRead.symm.trans (by simpa only [Term.eval, mul_one] using savedPc))
    subst saved
    have nextPc : image.read nextFrame = some (ofK pc) := by
      have accessed := (Term.cell_sound certificate.pointer 1 image.read fp nextFrame frameRead).symm.trans nextPcRead
      simpa only [mul_one] using accessed
    obtain ⟨saved, nextFpRead, oldFpRead⟩ := checkTermEq_sound _ _ _ certificate.fpProof image.read fp established.1 fpChecked
    have oldFp : saved = ofK parent := Option.some.inj (oldFpRead.symm.trans savedFp)
    subst saved
    have nextFp : image.read (nextFrame * g) = some (ofK parent) := by
      rw [← Term.cell_sound certificate.pointer g image.read fp nextFrame frameRead]
      exact nextFpRead
    obtain ⟨advancedValue, nextCounterRead, oldCounterRead⟩ := checkTermEq_sound _ _ _ certificate.counterProof image.read fp established.1 counterChecked
    have exactCounter : advancedValue = ofK (current * g) := Option.some.inj (oldCounterRead.symm.trans advance)
    subst advancedValue
    have nextCounter : image.read (nextFrame * gpow 2) = some (ofK (current * g)) := by
      rw [← Term.cell_sound certificate.pointer (gpow 2) image.read fp nextFrame frameRead]
      exact nextCounterRead
    obtain ⟨stopValue, nextStopRead, oldStopRead⟩ := checkTermEq_sound _ _ _ certificate.stopProof image.read fp established.1 stopChecked
    have exactStop : stopValue = ofK bound := Option.some.inj (oldStopRead.symm.trans stopRead)
    subst stopValue
    have nextStop := (Term.inFrame_sound certificate.pointer stop image.read fp nextFrame frameRead).symm.trans nextStopRead
    have nextEquations := LoopState.checkEquations_sound _ _ _ _ equationsChecked image.read fp nextFrame established.1 frameRead
    have nextBases := LoopState.checkBases_sound _ _ _ _ basesChecked image.read fp nextFrame established.2 frameRead
    have captures := LoopState.checkCaptures_sound _ _ _ _ _ _ capturesChecked image.read fp established.1 established.2
    have successor := execute_compare image.read ⟨gpow (helper.entry + certificate.code.length), fp⟩ next
      (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
      (gpow helper.entry) nextFrame (ofK (current * g)) (ofK bound) conditionRead destinationRead frameRead executed
    by_cases done : current * g = bound
    · have equal : ofK (current * g) = ofK bound := congrArg ofK done
      rw [ite_eq_left equal] at successor
      subst next
      have returnAt : helper.entry + certificate.code.length + 1 = helper.entry + helper.size - 1 := by omega
      have finalJump := Range.checkReturn_sound raw helper certificate.returnCondition returnChecked
      rw [← returnAt] at finalJump
      have returnFetch := Range.fetch_raw raw _ _ (by omega) finalJump
      have after : helper.entry + certificate.code.length + 1 < 2 ^ (Range.program raw).logSize - 1 := by
        change _ < 2 ^ 19 - 1
        omega
      have returnRun : run (Range.program raw) image jumpRemaining
          ⟨gpow (helper.entry + certificate.code.length + 1), fp⟩ = some (Regs.final (Range.program raw)) := by
        simpa only [Regs.next, gpow_succ] using tail
      obtain ⟨remaining, returnCount, continuation⟩ := jump_split (Range.program raw) image
        (gpow (helper.entry + certificate.code.length + 1)) fp jumpRemaining
        (gpow certificate.returnCondition) (gpow 0) (gpow 1) pc parent
        (beforeSentinel (Range.program raw) _ fp after) returnFetch returnRead
        (by simpa only [pow_zero, mul_one] using savedPc) (by simpa only [pow_one] using savedFp) returnRun
      exact ⟨established.1, established.2, nextFrame, remaining, captures, nextPc, nextFp, nextCounter,
        nextStop, nextEquations, nextBases, Or.inl ⟨done, by omega, continuation⟩⟩
    · have different : ofK (current * g) ≠ ofK bound := fun equal => done (ofK_injective equal)
      rw [ite_eq_right different] at successor
      subst next
      exact ⟨established.1, established.2, nextFrame, jumpRemaining, captures, nextPc, nextFp, nextCounter,
        nextStop, nextEquations, nextBases, Or.inr ⟨done, by omega, tail⟩⟩

end LeanVmSecurity.Recursion.Translation.Dsl.LoopTail
