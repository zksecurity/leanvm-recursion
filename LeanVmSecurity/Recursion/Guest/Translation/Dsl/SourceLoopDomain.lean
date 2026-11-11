/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopValidation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots

/-! Bounded helpers check one complete symbolic iteration under their proved counter interval. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopDomain
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The active helper counter has an exact root in its independently established natural interval. -/
def premises (contract : LoopContract.Contract) (capacity : Nat) : List Equation :=
  contract.equations ++ [⟨FiniteRoots.term (.local (gpow 2)) 0 capacity, .constant 0⟩]

/-- The counter interval adds only the actual defined counter's exact finite root equation. -/
theorem premises_sound (contract : LoopContract.Contract) (capacity index : Nat) (active : index < capacity)
    (read : K → Option E) (fp : K)
    (valid : ∀ equation ∈ contract.equations, equation.Holds read fp)
    (counterRead : read (fp * gpow 2) = some (ofK (gpow index))) :
    ∀ equation ∈ premises contract capacity, equation.Holds read fp := by
  intro equation member
  rcases List.mem_append.mp member with common | counter
  · exact valid equation common
  · have same := List.mem_singleton.mp counter
    subst equation
    refine ⟨0, ?_, rfl⟩
    change (read (fp * gpow 2)).map (fun x => rootProduct x 0 capacity) = some 0
    rw [counterRead, Option.map_some]
    exact congrArg some (FiniteRoots.zero _ 0 capacity index (by omega) (by omega) rfl)

/-- A bounded body checks its complete source trace and preserves the common recursive equations. -/
def checkBody (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (functions : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contract : LoopContract.Contract) (capacity : Nat) (certificate : SourceLoopValidation.Certificate) : Option FrameMap := do
  let trace ← SourceTrace.check ast raw functions loops contract.helper.entry
    (LoopState.sourceMap contract.outer contract.counter) (premises contract capacity) contract.bases contract.body certificate.body
  let map ← trace.finalMap
  let _ ← LoopEdge.check raw contract.helper trace.stop contract.counter contract.stop contract.equations contract.bases
    trace.equations trace.bases certificate.tail
  guard (Postconditions.check (SourceLoopValidation.exitFacts contract.stop certificate trace)
    (contract.postconditions.map (Postconditions.inFrame (.local g))) certificate.postconditions)
  pure map

/-- One complete symbolic iteration retains its independently checked finite domain. -/
structure Certificate where
  /-- The exact finite counter capacity. -/
  capacity : Nat
  /-- The original source body and every recursive frame transfer are checked once. -/
  iteration : SourceLoopValidation.Certificate

/-- Bounded checking requires the exact domain and common cutpoints before accepting its complete body. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (functions : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (contract : LoopContract.Contract) (certificate : Certificate) : Bool :=
  decide (contract.domain = .finite certificate.capacity ∧ contract.cutpoints = []) &&
    (checkBody ast raw functions loops contract certificate.capacity certificate.iteration).isSome

/-- A checked bounded iteration supplies its exact source execution and preserves every common recursive invariant. -/
theorem advance (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (functions : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (functionsSound : ∀ contract ∈ functions.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (contract : LoopContract.Contract) (capacity index : Nat) (active : index < capacity) (certificate : SourceLoopValidation.Certificate) (result : FrameMap)
    (checked : checkBody ast raw functions loops contract capacity certificate = some result)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem)
    (initialized : GlobalInitialization.Facts raw image.read) (env : Env) (bound pc parent : K)
    (represented : contract.outer.Represents env image.read parent)
    (steps : Nat) (fp : K)
    (savedPc : image.read fp = some (ofK pc)) (savedFp : image.read (fp * g) = some (ofK parent))
    (counterRead : image.read (fp * gpow 2) = some (ofK (gpow index)))
    (stopRead : contract.stop.eval image.read fp = some (ofK bound))
    (valid : ∀ equation ∈ contract.equations, equation.Holds image.read fp)
    (baseValid : ∀ term ∈ contract.bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow contract.helper.entry, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ middle next remaining,
      Block ast image.read (bind env contract.counter (.scalar (ofK (gpow index))) none) contract.body (.next middle) ∧
      remaining < steps ∧
      SourceLoopValidation.Invariant image.read contract.helper contract.stop contract.equations contract.bases
        contract.postconditions bound pc parent next (gpow index * g) ∧
      run (Range.program raw) image remaining next = some (Regs.final (Range.program raw)) := by
  obtain ⟨trace, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨map, finalMap, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨selected, tailChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨postChecked, same⟩ := guard_some tail
  cases selected
  cases same
  have sourceMap := LoopState.sourceMap_represents contract.outer env image.read parent fp (gpow index) contract.counter represented
    (by simpa only [pow_one] using savedFp) counterRead
  obtain ⟨outcome, restSteps, source, matched, bodyCount, equations, memberships, atTail⟩ :=
    SourceTrace.check_sound ast raw functions loops functionsSound loopsSound certificate.body contract.helper.entry
      (LoopState.sourceMap contract.outer contract.counter) (premises contract capacity) contract.bases contract.body trace
      bodyChecked image memoryBound initialized steps fp (bind env contract.counter (.scalar (ofK (gpow index))) none)
      sourceMap (premises_sound contract capacity index active image.read fp valid counterRead) baseValid execution
  obtain ⟨middle, rfl, _⟩ : ∃ middle, outcome = .next middle ∧ result.Represents middle image.read fp := by
    simpa only [SourceTrace.Result.Holds, finalMap] using matched
  obtain ⟨edgeEquations, _, nextFrame, remaining, _, nextPc, nextFp, nextCounter, nextStop,
      nextEquations, nextBases, continuation⟩ :=
    LoopEdge.check_sound raw contract.helper trace.stop contract.counter contract.stop contract.equations contract.bases
      trace.equations trace.bases certificate.tail tailChecked image restSteps fp (gpow index) bound pc parent equations memberships
      counterRead stopRead savedPc savedFp atTail
  rcases continuation with ⟨done, count, suffix⟩ | ⟨more, count, suffix⟩
  · have exitValid : ∀ equation ∈ SourceLoopValidation.exitFacts contract.stop certificate trace, equation.Holds image.read fp := by
      intro equation member
      rcases List.mem_append.mp member with established | stopped
      · exact edgeEquations equation established
      · have same : equation = ⟨LoopTail.advanced, contract.stop⟩ := List.mem_singleton.mp stopped
        subst equation
        exact ⟨ofK bound, done ▸ LoopTail.advanced_eval image.read fp (gpow index) counterRead, stopRead⟩
    have rebased := Postconditions.sound (SourceLoopValidation.exitFacts contract.stop certificate trace)
      (contract.postconditions.map (Postconditions.inFrame (.local g))) certificate.postconditions postChecked image memoryBound fp exitValid
    have exported : ∀ equation ∈ contract.postconditions, equation.Holds image.read parent := by
      intro equation member
      exact (Postconditions.inFrame_iff (.local g) equation image.read fp parent savedFp).mp
        (rebased (Postconditions.inFrame (.local g) equation) (List.mem_map.mpr ⟨equation, member, rfl⟩))
    exact ⟨middle, ⟨pc, parent⟩, remaining, source, by omega, .inl ⟨done, rfl, exported⟩, suffix⟩
  · exact ⟨middle, ⟨gpow contract.helper.entry, nextFrame⟩, remaining, source, by omega,
      .inr ⟨more, nextFrame, rfl, nextPc, nextFp, nextCounter, nextStop, nextEquations, nextBases⟩, suffix⟩

/-- A bounded iteration and exact counter interval prove the unchanged complete helper contract. -/
theorem sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction)
    (functions : Array ContractCalls.Contract) (loops : Array LoopContract.Contract)
    (functionsSound : ∀ contract ∈ functions.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (contract : LoopContract.Contract) (certificate : Certificate)
    (checked : check ast raw functions loops contract certificate = true) : LoopContract.Correct ast raw contract := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨result, bodyChecked⟩ := Option.isSome_iff_exists.mp checked.2
  intro κ image memoryBound initialized env steps fp current bound pc parent represented different domain valid baseValid
    counterRead stopRead savedPc savedFp execution
  let invariant := fun regs value => SourceLoopValidation.Invariant image.read contract.helper contract.stop contract.equations contract.bases
    contract.postconditions bound pc parent regs value ∧
      (value ≠ bound → contract.CounterHolds image.read regs.fp value bound)
  have advance : LoopCutpoints.AdvancesNext ast (Range.program raw) image env contract.counter contract.body bound invariant := by
    intro count regs value established run different
    rcases established with ⟨state, domain⟩
    rcases state with ⟨same, _⟩ | ⟨_, frame, rfl, pcRead, fpRead, valueRead, endRead, equations, bases⟩
    · exact False.elim (different same)
    have domain := domain different
    simp only [LoopContract.Contract.CounterHolds, checked.1.1] at domain
    obtain ⟨index, stopIndex, ordered, upper, valueSame, boundSame, refined⟩ := domain
    have active : index < stopIndex := by
      by_contra absent
      have same : index = stopIndex := by omega
      exact different (valueSame.trans (same ▸ boundSame.symm))
    subst value
    obtain ⟨middle, next, remaining, source, count, state, suffix⟩ :=
      advance ast raw functions loops functionsSound loopsSound contract certificate.capacity index (by omega) certificate.iteration result bodyChecked
        image memoryBound initialized env bound pc parent represented count frame pcRead fpRead valueRead endRead equations bases run
    refine ⟨middle, next, remaining, source, count, ?_, suffix⟩
    rcases state with exit | ⟨differentNext, nextFrame, registers, nextPc, nextFp, nextCounter, nextStop, nextEquations, nextBases⟩
    · exact ⟨.inl exit, fun differentNext => False.elim (differentNext exit.1)⟩
    · subst next
      refine ⟨.inr ⟨differentNext, nextFrame, rfl, nextPc, nextFp, nextCounter, nextStop,
        nextEquations, nextBases⟩, ?_⟩
      intro _
      simp only [LoopContract.Contract.CounterHolds, checked.1.1]
      exact ⟨index + 1, stopIndex, by omega, upper, by rw [gpow_succ, mul_comm], boundSame,
        by simp only [LoopContract.Contract.cutpoint, checked.1.2, List.getElem?_nil, Option.getD_none, List.not_mem_nil, false_implies, implies_true]⟩
  have finish : LoopCutpoints.Exits (Range.program raw) image bound ⟨pc, parent⟩ invariant := by
    intro count regs established run
    rcases established.1 with ⟨_, rfl, _⟩ | ⟨different, _⟩
    · exact ⟨count, Nat.le_refl _, run⟩
    · exact False.elim (different rfl)
  obtain ⟨remaining, loop, post, count, suffix⟩ := LoopPostconditions.sound ast (Range.program raw) image env
    contract.counter contract.body bound ⟨pc, parent⟩ invariant
    (∀ equation ∈ contract.postconditions, equation.Holds image.read parent) advance finish
    (by
      intro regs established
      rcases established.1 with ⟨_, _, post⟩ | ⟨different, _⟩
      · exact post
      · exact False.elim (different rfl)) steps ⟨gpow contract.helper.entry, fp⟩ current
    ⟨.inr ⟨different, fp, rfl, savedPc, savedFp, counterRead, stopRead, valid, baseValid⟩, fun _ => domain⟩ execution
  exact ⟨remaining, loop, count, suffix, post⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopDomain
