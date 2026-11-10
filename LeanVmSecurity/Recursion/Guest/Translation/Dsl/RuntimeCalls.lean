/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CallValidation

/-! Computable call-site validation binds executed setup, advised frames, source invocation and actual return control. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Scalar equality checking supplies defined symbolic terms before exposing their underlying field values. -/
def checkTermEq (premises : List Equation) (left right : Term) (proof : EqualityProof) : Bool :=
  (ValueTerm.scalar left).checkEq premises (.scalar right) (.scalar proof)

/-- Accepted scalar equality yields defined equal field values in the exact VM frame. -/
theorem checkTermEq_sound (premises : List Equation) (left right : Term) (proof : EqualityProof)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (checked : checkTermEq premises left right proof = true) :
    ∃ value, left.eval read fp = some value ∧ right.eval read fp = some value := by
  obtain ⟨value, hl, hr⟩ := ValueTerm.checkEq_sound premises read fp valid (.scalar left) (.scalar right) (.scalar proof) checked
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact ⟨x, hx, Option.map_injective (fun _ _ h => Value.scalar.inj h) hr⟩

/-- A runtime call certificate checks all setup instructions, jump operands, saves and the callee's complete body. -/
structure RuntimeCallCertificate where
  /-- Exact nonjump setup instructions, which may also establish caller-side facts. -/
  code : List Instr
  /-- Exact condition, destination and advised-frame operand offsets of the call jump. -/
  condition : Nat
  /-- The frame cell holding the callee entry. -/
  destination : Nat
  /-- The frame cell holding the arbitrary advised callee base. -/
  frame : Nat
  /-- Base-field evidence for the actual advised callee frame. -/
  frameProof : BaseProof
  /-- Defined equality of the jump condition to one. -/
  conditionProof : EqualityProof
  /-- Defined equality of the destination to the exact callee entry. -/
  destinationProof : EqualityProof
  /-- Exact saved return-PC equality. -/
  pcProof : EqualityProof
  /-- Exact saved caller-frame equality. -/
  fpProof : EqualityProof
  /-- Source specialization, ABI transfers and complete callee-body evidence. -/
  callee : CalleeCertificate

/-- Check the exact raw call jump without accepting certificate-selected VM successors. -/
def checkCallJump (raw : Array Translation.Pinned.RawInstruction) (pc : Nat)
    (condition destination frame : Nat) : Bool :=
  match raw[pc]? with
  | some (.jump c d f) => c == condition && d == destination && f == frame
  | _ => false

/-- An accepted call jump is bound to all three actual operands in the pinned program. -/
theorem checkCallJump_sound (raw : Array Translation.Pinned.RawInstruction) (pc c d f : Nat)
    (checked : checkCallJump raw pc c d f = true) : raw[pc]? = some (.jump c d f) := by
  unfold checkCallJump at checked
  split at checked
  · rename_i a b e selected
    simp only [Bool.and_eq_true, beq_iff_eq] at checked
    rcases checked with ⟨⟨rfl, rfl⟩, rfl⟩
    exact selected
  · contradiction

/-- The call's equality and membership premise tables include only inherited facts and its executed setup prefix. -/
def RuntimeCallCertificate.facts (certificate : RuntimeCallCertificate) (start : Nat)
    (premises : List Equation) (bases : List Term) : List Equation × List Term :=
  let localFacts := prefixFacts start certificate.code
  (premises ++ localFacts.1, bases ++ localFacts.2)

/-- Check a complete ordinary call site and the callee body under exact source arguments and saved registers. -/
def checkRuntimeCall (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat)
    (caller : FrameMap) (premises : List Equation) (bases : List Term) (name : String) (args : List Expr)
    (certificate : RuntimeCallCertificate) : Option (Compiler.Function × FrameMap) := do
  guard (checkInterval (Range.program raw) start certificate.code)
  let pc := start + certificate.code.length
  guard (checkCallJump raw pc certificate.condition certificate.destination certificate.frame)
  let facts := certificate.facts start premises bases
  let pointer := Term.local (gpow certificate.frame)
  guard (checkBase facts.2 pointer certificate.frameProof)
  let result ← checkCallee ast raw caller pointer facts.1 facts.2 name args certificate.callee
  guard (checkTermEq facts.1 (.local (gpow certificate.condition)) (.constant 1) certificate.conditionProof)
  guard (checkTermEq facts.1 (.local (gpow certificate.destination))
    (.constant (ofK (gpow result.1.entry))) certificate.destinationProof)
  guard (checkTermEq facts.1 (.load pointer 1) (.constant (ofK (gpow (pc + 1)))) certificate.pcProof)
  guard (checkTermEq facts.1 (.load pointer g) (.frame 1) certificate.fpProof)
  pure result

/-- Accepted ordinary calls execute the source invocation and resume the exact caller frame after consuming real VM steps. -/
theorem checkRuntimeCall_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat)
    (caller : FrameMap) (premises : List Equation) (bases : List Term) (name : String) (args : List Expr)
    (certificate : RuntimeCallCertificate) (compiled : Compiler.Function) (map : FrameMap)
    (checked : checkRuntimeCall ast raw start caller premises bases name args certificate = some (compiled, map))
    {κ : Nat} (image : MemImage κ) (fp : K) (env : Env)
    (represents : caller.Represents env image.read fp)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term) (steps : Nat)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∃ callee values remaining, Invoke ast image.read env name args values ∧
      image.read (fp * gpow certificate.frame) = some (ofK callee) ∧
      valueTuple image.read callee (Range.results (2 + compiled.argumentCells) compiled.source.returns) = some values ∧
      steps = certificate.code.length + 1 + compiled.size + remaining ∧
      run (Range.program raw) image remaining ⟨gpow (start + certificate.code.length + 1), fp⟩ =
        some (Regs.final (Range.program raw)) := by
  obtain ⟨interval, rest⟩ := guard_some checked
  obtain ⟨jumpChecked, rest⟩ := guard_some rest
  obtain ⟨baseChecked, rest⟩ := guard_some rest
  obtain ⟨result, calleeChecked, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨conditionChecked, rest⟩ := guard_some rest
  obtain ⟨destinationChecked, rest⟩ := guard_some rest
  obtain ⟨pcChecked, rest⟩ := guard_some rest
  obtain ⟨fpChecked, same⟩ := guard_some rest
  cases same
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start certificate.code interval
  have prefixValid := prefixFacts_sound (Range.program raw) image certificate.code start steps fp before fetched execution
  have equations : ∀ eq ∈ (certificate.facts start premises bases).1, eq.Holds image.read fp := by
    intro eq member
    rcases List.mem_append.mp member with old | localFact
    · exact valid eq old
    · exact prefixValid.1 eq localFact
  have memberships : ∀ term ∈ (certificate.facts start premises bases).2, BaseFact image.read fp term := by
    intro term member
    rcases List.mem_append.mp member with old | localFact
    · exact baseValid term old
    · exact prefixValid.2 term localFact
  obtain ⟨callee, pointer⟩ := checkBase_sound _ _ certificate.frameProof image.read fp memberships baseChecked
  obtain ⟨c, hc, hOne⟩ := checkTermEq_sound _ _ _ certificate.conditionProof image.read fp equations conditionChecked
  cases hOne
  obtain ⟨d, hd, hTarget⟩ := checkTermEq_sound _ _ _ certificate.destinationProof image.read fp equations destinationChecked
  cases hTarget
  obtain ⟨pc, hp, hPc⟩ := checkTermEq_sound _ _ _ certificate.pcProof image.read fp equations pcChecked
  cases hPc
  obtain ⟨saved, hs, hFrame⟩ := checkTermEq_sound _ _ _ certificate.fpProof image.read fp equations fpChecked
  have savedFrame : saved = ofK fp := by
    simpa only [Term.eval, mul_one] using Option.some.inj hFrame.symm
  subst saved
  have savedPc : image.read callee = some (ofK (gpow (start + certificate.code.length + 1))) := by
    simpa only [mul_one] using
      (Term.cell_sound (.local (gpow certificate.frame)) 1 image.read fp callee pointer).symm.trans hp
  have savedFp : image.read (callee * g) = some (ofK fp) := by
    rw [← Term.cell_sound (.local (gpow certificate.frame)) g image.read fp callee pointer]
    exact hs
  obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image certificate.code start steps fp
    before fetched execution
  have actualJump := checkCallJump_sound raw _ _ _ _ jumpChecked
  have fetch := Range.fetch_raw raw (start + certificate.code.length) _ (by change _ < 2 ^ 19 - 1 at before; omega) actualJump
  obtain ⟨calleeSteps, callCount, calleeRun⟩ := jump_split (Range.program raw) image
    (gpow (start + certificate.code.length)) fp restSteps (gpow certificate.condition) (gpow certificate.destination)
    (gpow certificate.frame) (gpow compiled.entry) callee
    (beforeSentinel (Range.program raw) _ fp before) fetch hc hd pointer suffix
  obtain ⟨values, invocation, tuple⟩ := checkCallee_sound ast raw caller _ _ _ name args certificate.callee compiled map
    calleeChecked image fp callee env represents equations memberships pointer calleeSteps calleeRun
  obtain ⟨remaining, calleeCount, continuation⟩ := checkCallee_exit ast raw caller _ _ _ name args certificate.callee compiled map
    calleeChecked image callee _ fp calleeSteps savedPc savedFp calleeRun
  exact ⟨callee, values, remaining, invocation, pointer, tuple, by omega, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl
