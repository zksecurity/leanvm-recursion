/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopTail
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Fallthrough

/-! Finite runtime-loop certificates compose exact anchored source iterations through checked recursive edges. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopValidation
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A finite loop certificate checks one complete source iteration and its invariant-preserving VM tail. -/
structure Certificate where
  /-- The actual complete helper instructions and recursive-edge preservation proofs. -/
  tail : LoopTail.Certificate
  /-- Each source operation in the iteration has its own exact frame-aware certificate. -/
  body : Fallthrough.Certificate

/-- Check the iteration in the original anchored environment and every recursive frame transfer. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (helper : Compiler.Function)
    (outer : FrameMap) (counter : String) (body : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (certificate : Certificate) : Option FrameMap := do
  let _ ← LoopTail.check raw helper counter stop premises bases certificate.tail
  Fallthrough.check ast (addressClosure (certificate.tail.facts helper.entry premises bases).1)
    (LoopState.sourceMap outer counter) body certificate.body

/-- A loop cutpoint is either the exact stopped caller continuation or a fully established active helper frame. -/
def Invariant (read : K → Option E) (helper : Compiler.Function) (stop : Term)
    (premises : List Equation) (bases : List Term) (bound pc parent : K) (regs : Regs K) (current : K) : Prop :=
  (current = bound ∧ regs = ⟨pc, parent⟩) ∨
  (current ≠ bound ∧ ∃ fp, regs = ⟨gpow helper.entry, fp⟩ ∧
    read fp = some (ofK pc) ∧ read (fp * g) = some (ofK parent) ∧
    read (fp * gpow 2) = some (ofK current) ∧ stop.eval read fp = some (ofK bound) ∧
    (∀ eq ∈ premises, eq.Holds read fp) ∧ (∀ term ∈ bases, BaseFact read fp term))

/-- Accepted finite loop checking supplies both cutpoint contracts without a source-termination hypothesis. -/
theorem contracts (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (helper : Compiler.Function)
    (outer : FrameMap) (counter : String) (body : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (certificate : Certificate) (result : FrameMap)
    (checked : check ast raw helper outer counter body stop premises bases certificate = some result)
    {κ : Nat} (image : MemImage κ) (env : Env) (bound pc parent : K)
    (represented : outer.Represents env image.read parent) :
    LoopCutpoints.Advances ast (Range.program raw) image env counter body bound ⟨pc, parent⟩
      (Invariant image.read helper stop premises bases bound pc parent) ∧
    LoopCutpoints.Exits (Range.program raw) image bound ⟨pc, parent⟩
      (Invariant image.read helper stop premises bases bound pc parent) := by
  obtain ⟨selected, tailChecked, bodyChecked⟩ := Option.bind_eq_some_iff.mp checked
  cases selected
  constructor
  · intro steps regs current invariant execution different
    rcases invariant with ⟨same, _⟩ | ⟨_, fp, rfl, savedPc, savedFp, counterRead, stopRead, valid, baseValid⟩
    · exact False.elim (different same)
    obtain ⟨equations, _, nextFrame, remaining, _, nextPc, nextFp, nextCounter, nextStop,
        nextEquations, nextBases, continuation⟩ :=
      LoopTail.check_sound raw helper counter stop premises bases certificate.tail tailChecked image steps fp
        current bound pc parent valid baseValid counterRead stopRead savedPc savedFp execution
    have sourceMap := LoopState.sourceMap_represents outer env image.read parent fp current counter represented
      (by simpa only [pow_one] using savedFp) counterRead
    obtain ⟨middle, source, _⟩ := Fallthrough.check_sound ast _ image.read fp (addressClosure_sound _ image.read fp equations) certificate.body
      (LoopState.sourceMap outer counter) result body _ sourceMap bodyChecked
    right
    rcases continuation with ⟨done, count, suffix⟩ | ⟨more, count, suffix⟩
    · exact ⟨middle, ⟨pc, parent⟩, remaining, source, by omega, .inl ⟨done, rfl⟩, suffix⟩
    · exact ⟨middle, ⟨gpow helper.entry, nextFrame⟩, remaining, source, by omega,
        .inr ⟨more, nextFrame, rfl, nextPc, nextFp, nextCounter, nextStop, nextEquations, nextBases⟩, suffix⟩
  · intro steps regs invariant execution
    rcases invariant with ⟨_, rfl⟩ | ⟨different, _⟩
    · exact ⟨steps, Nat.le_refl _, execution⟩
    · exact False.elim (different rfl)

/-- A finite accepted helper certificate proves complete source-loop execution and the exact saved caller continuation. -/
theorem check_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (helper : Compiler.Function)
    (outer : FrameMap) (counter : String) (body : List Stmt) (stop : Term)
    (premises : List Equation) (bases : List Term) (certificate : Certificate) (result : FrameMap)
    (checked : check ast raw helper outer counter body stop premises bases certificate = some result)
    {κ : Nat} (image : MemImage κ) (env : Env) (steps : Nat) (fp current bound pc parent : K)
    (represented : outer.Represents env image.read parent) (different : current ≠ bound)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (counterRead : image.read (fp * gpow 2) = some (ofK current))
    (stopRead : stop.eval image.read fp = some (ofK bound))
    (savedPc : image.read fp = some (ofK pc)) (savedFp : image.read (fp * g) = some (ofK parent))
    (execution : run (Range.program raw) image steps ⟨gpow helper.entry, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ outcome remaining, Loop ast image.read env counter body current bound outcome ∧ remaining ≤ steps ∧
      run (Range.program raw) image remaining ⟨pc, parent⟩ = some (Regs.final (Range.program raw)) := by
  obtain ⟨advance, finish⟩ := contracts ast raw helper outer counter body stop premises bases certificate result checked
    image env bound pc parent represented
  exact LoopCutpoints.sound ast (Range.program raw) image env counter body bound ⟨pc, parent⟩
    (Invariant image.read helper stop premises bases bound pc parent) advance finish steps ⟨gpow helper.entry, fp⟩ current
    (.inr ⟨different, fp, rfl, savedPc, savedFp, counterRead, stopRead, valid, baseValid⟩) execution

end LeanVmSecurity.Recursion.Translation.Dsl.LoopValidation
