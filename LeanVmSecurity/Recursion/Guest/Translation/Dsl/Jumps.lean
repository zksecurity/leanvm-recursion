/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PrefixFacts

/-! Exact frame-preserving join edges and conditional control extracted from actual VM jumps. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A field XOR is zero exactly when its inputs agree in the VM's characteristic-two field. -/
theorem xor_zero_iff (x y : E) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have added := congrArg (fun z => z + y) h
    simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using added
  · rintro rfl
    exact CharTwo.add_self_eq_zero x

/-- A conditional jump's exact successor depends on the checked source equality and preserves the caller frame. -/
theorem executeJump_compare (read : K → Option E) (r next : Regs K) (c d f target : K) (x y : E)
    (condition : read (r.fp * c) = some (x + y))
    (destination : read (r.fp * d) = some (ofK target))
    (pointer : read (r.fp * f) = some (ofK r.fp))
    (execution : executeWith read r (.jump c d f) = some next) :
    next = if x = y then r.next else ⟨target, r.fp⟩ := by
  have vc : instructionVC read r (.jump c d f)
      (fun result => result = if x = y then r.next else ⟨target, r.fp⟩) := by
    intro value hv targetValue ht frameValue hf _
    rw [condition] at hv
    rw [destination] at ht
    rw [pointer] at hf
    cases hv; cases ht; cases hf
    simp only [xor_zero_iff, limb_ofK]
    rfl
  exact (instructionVC_iff _ _ _ _).mp vc next execution

/-- An unconditional join certificate fixes all jump operands and the exact destination instruction. -/
structure JoinCertificate where
  /-- Nonjump instructions immediately before the edge. -/
  code : List Instr
  /-- Actual condition operand offset. -/
  condition : Nat
  /-- Actual destination operand offset. -/
  destination : Nat
  /-- Actual frame operand offset. -/
  frame : Nat
  /-- A defined equality of the condition to one. -/
  conditionProof : EqualityProof
  /-- A defined equality of the destination to the join's generator power. -/
  destinationProof : EqualityProof
  /-- A defined equality of the frame operand to the unchanged frame pointer. -/
  frameProof : EqualityProof

/-- Check an unconditional join against only inherited constraints and the actual executed prefix. -/
def checkJoin (raw : Array Translation.Pinned.RawInstruction) (start target : Nat)
    (premises : List Equation) (bases : List Term) (certificate : JoinCertificate) : Bool :=
  let facts := extendFacts start certificate.code premises bases
  checkInterval (Range.program raw) start certificate.code &&
    checkCallJump raw (start + certificate.code.length) certificate.condition certificate.destination certificate.frame &&
    checkTermEq facts.1 (.local (gpow certificate.condition)) (.constant 1) certificate.conditionProof &&
    checkTermEq facts.1 (.local (gpow certificate.destination)) (.constant (ofK (gpow target))) certificate.destinationProof &&
    checkTermEq facts.1 (.local (gpow certificate.frame)) (.frame 1) certificate.frameProof

/-- Accepted joins execute the checked edge and resume the exact same frame at the declared join. -/
theorem checkJoin_sound (raw : Array Translation.Pinned.RawInstruction) (start target : Nat)
    (premises : List Equation) (bases : List Term) (certificate : JoinCertificate)
    (checked : checkJoin raw start target premises bases certificate = true)
    {κ : Nat} (image : MemImage κ) (fp : K) (steps : Nat)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ remaining, steps = certificate.code.length + 1 + remaining ∧
      run (Range.program raw) image remaining ⟨gpow target, fp⟩ = some (Regs.final (Range.program raw)) := by
  simp only [checkJoin, Bool.and_eq_true] at checked
  have established := extendFacts_sound raw image start steps fp certificate.code premises bases valid baseValid checked.1.1.1.1 execution
  obtain ⟨condition, hc, hOne⟩ := checkTermEq_sound _ _ _ certificate.conditionProof image.read fp established.1 checked.1.1.2
  cases hOne
  obtain ⟨destination, hd, hTarget⟩ := checkTermEq_sound _ _ _ certificate.destinationProof image.read fp established.1 checked.1.2
  cases hTarget
  obtain ⟨frame, hf, hFrame⟩ := checkTermEq_sound _ _ _ certificate.frameProof image.read fp established.1 checked.2
  have same : frame = ofK fp := by simpa only [Term.eval, mul_one] using Option.some.inj hFrame.symm
  subst frame
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start certificate.code checked.1.1.1.1
  obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image certificate.code start steps fp before fetched execution
  have selected := checkCallJump_sound raw _ _ _ _ checked.1.1.1.2
  have actual := Range.fetch_raw raw (start + certificate.code.length) _ (by change _ < 2 ^ 19 - 1 at before; omega) selected
  obtain ⟨remaining, jumpCount, tail⟩ := jump_split (Range.program raw) image _ fp restSteps _ _ _ (gpow target) fp
    (beforeSentinel (Range.program raw) _ fp before) actual hc hd hf suffix
  exact ⟨remaining, by omega, tail⟩

end LeanVmSecurity.Recursion.Translation.Dsl
