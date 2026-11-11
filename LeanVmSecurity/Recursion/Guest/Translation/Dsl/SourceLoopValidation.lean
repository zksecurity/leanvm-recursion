/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopEdge
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTrace
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Fallthrough
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopContract
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPostconditions

/-! Finite runtime-loop certificates compose exact anchored source iterations through checked recursive edges. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopValidation
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A finite loop certificate checks one complete source iteration and its invariant-preserving VM tail. -/
structure Certificate where
  /-- The actual complete helper instructions and recursive-edge preservation proofs. -/
  tail : LoopTail.Certificate
  /-- Each source operation in the iteration has its own exact frame-aware certificate. -/
  body : SourceTrace.Certificate
  /-- Exit equations are derived only under the exact stopping-counter equality. -/
  postconditions : List Preconditions.Evidence := []

/-- Exit checking adds only the actual advanced-counter equality to the established tail facts. -/
def exitFacts (stop : Term) (certificate : Certificate) (trace : SourceTrace.Result) : List Equation :=
  (certificate.tail.facts trace.stop trace.equations trace.bases).1 ++ [⟨LoopTail.advanced, stop⟩]

/-- Check the iteration in the original anchored environment and every recursive frame transfer. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (helper : Compiler.Function)
    (outer : FrameMap) (counter : String) (body : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (postconditions : List Equation) (certificate : Certificate) : Option FrameMap := do
  let result ← SourceTrace.check ast raw contracts loops helper.entry (LoopState.sourceMap outer counter)
    premises bases body certificate.body
  let map ← result.finalMap
  let _ ← LoopEdge.check raw helper result.stop counter stop premises bases result.equations result.bases certificate.tail
  guard (Postconditions.check (exitFacts stop certificate result)
    (postconditions.map (Postconditions.inFrame (.local g))) certificate.postconditions)
  pure map

/-- A loop cutpoint is either the exact stopped caller continuation or a fully established active helper frame. -/
def Invariant (read : K → Option E) (helper : Compiler.Function) (stop : Term)
    (premises : List Equation) (bases : List Term) (postconditions : List Equation) (bound pc parent : K) (regs : Regs K) (current : K) : Prop :=
  (current = bound ∧ regs = ⟨pc, parent⟩ ∧
    (∀ equation ∈ postconditions, equation.Holds read parent)) ∨
  (current ≠ bound ∧ ∃ fp, regs = ⟨gpow helper.entry, fp⟩ ∧
    read fp = some (ofK pc) ∧ read (fp * g) = some (ofK parent) ∧
    read (fp * gpow 2) = some (ofK current) ∧ stop.eval read fp = some (ofK bound) ∧
    (∀ eq ∈ premises, eq.Holds read fp) ∧ (∀ term ∈ bases, BaseFact read fp term))

/-- Accepted finite loop checking supplies both cutpoint contracts without a source-termination hypothesis. -/
theorem contracts (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (helper : Compiler.Function)
    (outer : FrameMap) (counter : String) (body : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (postconditions : List Equation) (certificate : Certificate) (result : FrameMap)
    (contractsSound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (checked : check ast raw contracts loops helper outer counter body stop premises bases postconditions certificate = some result)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (initialized : GlobalInitialization.Facts raw image.read) (env : Env) (bound pc parent : K)
    (represented : outer.Represents env image.read parent) :
    LoopCutpoints.AdvancesNext ast (Range.program raw) image env counter body bound
      (Invariant image.read helper stop premises bases postconditions bound pc parent) ∧
    LoopCutpoints.Exits (Range.program raw) image bound ⟨pc, parent⟩
      (Invariant image.read helper stop premises bases postconditions bound pc parent) := by
  obtain ⟨trace, bodyChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨map, finalMap, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨selected, tailChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨postChecked, same⟩ := guard_some tail
  cases selected
  cases same
  constructor
  · intro steps regs current invariant execution different
    rcases invariant with ⟨same, _⟩ | ⟨_, fp, rfl, savedPc, savedFp, counterRead, stopRead, valid, baseValid⟩
    · exact False.elim (different same)
    have sourceMap := LoopState.sourceMap_represents outer env image.read parent fp current counter represented
      (by simpa only [pow_one] using savedFp) counterRead
    obtain ⟨outcome, restSteps, source, matched, bodyCount, equations, memberships, atTail⟩ :=
      SourceTrace.check_sound ast raw contracts loops contractsSound loopsSound certificate.body helper.entry
        (LoopState.sourceMap outer counter) premises bases body trace bodyChecked image memoryBound initialized steps fp
        (bind env counter (.scalar (ofK current)) none) sourceMap valid baseValid execution
    obtain ⟨middle, rfl, _⟩ : ∃ middle, outcome = .next middle ∧ result.Represents middle image.read fp := by
      simpa only [SourceTrace.Result.Holds, finalMap] using matched
    obtain ⟨edgeEquations, _, nextFrame, remaining, _, nextPc, nextFp, nextCounter, nextStop,
        nextEquations, nextBases, continuation⟩ :=
      LoopEdge.check_sound raw helper trace.stop counter stop premises bases trace.equations trace.bases
        certificate.tail tailChecked image restSteps fp current bound pc parent equations memberships
        counterRead stopRead savedPc savedFp atTail
    rcases continuation with ⟨done, count, suffix⟩ | ⟨more, count, suffix⟩
    · have exitValid : ∀ equation ∈ exitFacts stop certificate trace, equation.Holds image.read fp := by
        intro equation member
        rcases List.mem_append.mp member with established | stopped
        · exact edgeEquations equation established
        · have same : equation = ⟨LoopTail.advanced, stop⟩ := List.mem_singleton.mp stopped
          subst equation
          exact ⟨ofK bound, done ▸ LoopTail.advanced_eval image.read fp current counterRead, stopRead⟩
      have rebased := Postconditions.sound (exitFacts stop certificate trace)
        (postconditions.map (Postconditions.inFrame (.local g))) certificate.postconditions postChecked image memoryBound fp exitValid
      have exported : ∀ equation ∈ postconditions, equation.Holds image.read parent := by
        intro equation member
        exact (Postconditions.inFrame_iff (.local g) equation image.read fp parent savedFp).mp
          (rebased (Postconditions.inFrame (.local g) equation) (List.mem_map.mpr ⟨equation, member, rfl⟩))
      exact ⟨middle, ⟨pc, parent⟩, remaining, source, by omega, .inl ⟨done, rfl, exported⟩, suffix⟩
    · exact ⟨middle, ⟨gpow helper.entry, nextFrame⟩, remaining, source, by omega,
        .inr ⟨more, nextFrame, rfl, nextPc, nextFp, nextCounter, nextStop, nextEquations, nextBases⟩, suffix⟩
  · intro steps regs invariant execution
    rcases invariant with ⟨_, rfl, _⟩ | ⟨different, _⟩
    · exact ⟨steps, Nat.le_refl _, execution⟩
    · exact False.elim (different rfl)

/-- A finite accepted helper certificate proves complete source-loop execution and the exact saved caller continuation. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (contracts : Array ContractCalls.Contract) (loops : Array LoopContract.Contract) (helper : Compiler.Function)
    (outer : FrameMap) (counter : String) (body : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (postconditions : List Equation) (certificate : Certificate) (result : FrameMap)
    (contractsSound : ∀ contract ∈ contracts.toList, ContractCalls.Correct ast raw contract)
    (loopsSound : ∀ contract ∈ loops.toList, LoopContract.Correct ast raw contract)
    (checked : check ast raw contracts loops helper outer counter body stop premises bases postconditions certificate = some result)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (initialized : GlobalInitialization.Facts raw image.read) (env : Env) (steps : Nat) (fp current bound pc parent : K)
    (represented : outer.Represents env image.read parent) (different : current ≠ bound)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (counterRead : image.read (fp * gpow 2) = some (ofK current))
    (stopRead : stop.eval image.read fp = some (ofK bound))
    (savedPc : image.read fp = some (ofK pc)) (savedFp : image.read (fp * g) = some (ofK parent))
    (execution : run (Range.program raw) image steps ⟨gpow helper.entry, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ remaining, Loop ast image.read env counter body current bound (.next env) ∧ remaining ≤ steps ∧
      run (Range.program raw) image remaining ⟨pc, parent⟩ = some (Regs.final (Range.program raw)) ∧
      (∀ equation ∈ postconditions, equation.Holds image.read parent) := by
  obtain ⟨advance, finish⟩ := SourceLoopValidation.contracts ast raw contracts loops helper outer counter body stop premises bases postconditions certificate result contractsSound loopsSound checked
    image memoryBound initialized env bound pc parent represented
  obtain ⟨remaining, loop, post, count, continuation⟩ :=
    LoopPostconditions.sound ast (Range.program raw) image env counter body bound ⟨pc, parent⟩
      (Invariant image.read helper stop premises bases postconditions bound pc parent)
      (∀ equation ∈ postconditions, equation.Holds image.read parent) advance finish
      (by
        intro regs invariant
        rcases invariant with ⟨_, _, post⟩ | ⟨different, _⟩
        · exact post
        · exact False.elim (different rfl))
      steps ⟨gpow helper.entry, fp⟩ current
      (.inr ⟨different, fp, rfl, savedPc, savedFp, counterRead, stopRead, valid, baseValid⟩) execution
  exact ⟨remaining, loop, count, continuation, post⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SourceLoopValidation
