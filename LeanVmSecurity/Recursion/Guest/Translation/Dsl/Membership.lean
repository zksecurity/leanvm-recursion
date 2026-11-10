/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Jumps

/-! Untaken jumps enforce base-field membership of both operands without changing the current frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A checked zero condition makes the actual jump fall through regardless of its destination and frame operands. -/
theorem executeJump_zero (read : K → Option E) (regs next : Regs K) (c d f : K)
    (zero : read (regs.fp * c) = some 0)
    (executed : executeWith read regs (.jump c d f) = some next) : next = regs.next := by
  have vc : instructionVC read regs (.jump c d f) (fun result => result = regs.next) := by
    intro x hx y hy z hz inside
    rw [zero] at hx
    cases hx
    simp only [↓reduceIte]
  exact (instructionVC_iff _ _ _ _).mp vc next executed

/-- A membership certificate binds the executed zero jump and the two exact source operands. -/
structure MembershipCertificate where
  /-- Nonjump instructions executed before the membership jump. -/
  code : List Instr
  /-- The actual zero-condition cell offset. -/
  condition : Nat
  /-- The actual destination operand cell offset. -/
  destination : Nat
  /-- The actual frame operand cell offset. -/
  frame : Nat
  /-- Defined equality of the actual condition with zero. -/
  zero : EqualityProof
  /-- Defined equality of the first source operand with the jump destination operand. -/
  left : EqualityProof
  /-- Defined equality of the second source operand with the jump frame operand. -/
  right : EqualityProof

/-- Membership facts include inherited constraints, the actual setup and the three demanded jump reads. -/
def MembershipCertificate.facts (certificate : MembershipCertificate) (start : Nat)
    (premises : List Equation) (bases : List Term) : List Equation × List Term :=
  let setup := extendFacts start certificate.code premises bases
  let jump := Instr.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
  (setup.1 ++ instructionReadEquations jump, setup.2 ++ instructionBaseFacts jump)

/-- Check an `assert_in_k` against the actual untaken jump and both source expressions. -/
def checkMembership (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat)
    (map : FrameMap) (premises : List Equation) (bases : List Term) (stmt : Stmt)
    (certificate : MembershipCertificate) : Bool := Id.run do
  let .call _ "assert_in_k" [a, b] := stmt | return false
  let some (.scalar left) := map.encode ast a | return false
  let some (.scalar right) := map.encode ast b | return false
  let facts := certificate.facts start premises bases
  return checkInterval (Range.program raw) start certificate.code &&
    checkCallJump raw (start + certificate.code.length) certificate.condition certificate.destination certificate.frame &&
    checkTermEq facts.1 (.local (gpow certificate.condition)) (.constant 0) certificate.zero &&
    checkTermEq facts.1 left (.local (gpow certificate.destination)) certificate.left &&
    checkTermEq facts.1 right (.local (gpow certificate.frame)) certificate.right

/-- Accepted membership checking executes the source intrinsic and returns the exact shorter VM continuation. -/
theorem checkMembership_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat)
    (map : FrameMap) (premises : List Equation) (bases : List Term) (stmt : Stmt)
    (certificate : MembershipCertificate) (checked : checkMembership ast raw start map premises bases stmt certificate = true)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp) (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    (∀ eq ∈ (certificate.facts start premises bases).1, eq.Holds image.read fp) ∧
    (∀ term ∈ (certificate.facts start premises bases).2, BaseFact image.read fp term) ∧
    Statement ast image.read env stmt (.next env) ∧
    ∃ remaining, steps = certificate.code.length + 1 + remaining ∧
      run (Range.program raw) image remaining ⟨gpow (start + certificate.code.length + 1), fp⟩ =
        some (Regs.final (Range.program raw)) := by
  unfold checkMembership at checked
  split at checked <;> try contradiction
  rename_i original line a b
  split at checked <;> try contradiction
  rename_i left leftEncoded
  split at checked <;> try contradiction
  rename_i right rightEncoded
  dsimp only [Id.run, pure] at checked
  simp only [Bool.and_eq_true] at checked
  have interval := checked.1.1.1.1
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start certificate.code interval
  have prefixValid := extendFacts_sound raw image start steps fp certificate.code premises bases valid baseValid interval execution
  obtain ⟨restSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image certificate.code start steps fp before fetched execution
  have selected := checkCallJump_sound raw _ _ _ _ checked.1.1.1.2
  have fetch := Range.fetch_raw raw _ _ (by change _ < 2 ^ 19 - 1 at before; omega) selected
  have notFinal := beforeSentinel (Range.program raw) (start + certificate.code.length) fp before
  cases restSteps with
  | zero => exact False.elim (notFinal (Option.some.inj suffix))
  | succ remaining =>
    rw [run_succ_of_ne notFinal] at suffix
    obtain ⟨next, head, tail⟩ := Option.bind_eq_some_iff.mp suffix
    have executed := execute_of_step fetch head
    let jump := Instr.jump (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame)
    have reads := instructionReadEquations_sound image.read ⟨gpow (start + certificate.code.length), fp⟩ next jump executed
    have memberships := instructionBaseFacts_sound image.read ⟨gpow (start + certificate.code.length), fp⟩ next jump executed
    have established : (∀ eq ∈ (certificate.facts start premises bases).1, eq.Holds image.read fp) ∧
        (∀ term ∈ (certificate.facts start premises bases).2, BaseFact image.read fp term) := by
      constructor
      · intro eq member
        rcases List.mem_append.mp member with old | actual
        · exact prefixValid.1 eq old
        · exact reads eq actual
      · intro term member
        rcases List.mem_append.mp member with old | actual
        · exact prefixValid.2 term old
        · exact memberships term actual
    obtain ⟨condition, hc, hz⟩ := checkTermEq_sound _ _ _ certificate.zero image.read fp established.1 checked.1.1.2
    cases hz
    obtain ⟨x, hx, xd⟩ := checkTermEq_sound _ _ _ certificate.left image.read fp established.1 checked.1.2
    obtain ⟨y, hy, yf⟩ := checkTermEq_sound _ _ _ certificate.right image.read fp established.1 checked.2
    have dx := memberships (.local (gpow certificate.destination)) (by simp only [jump, instructionBaseFacts, List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inl True.intro))
    have fy := memberships (.local (gpow certificate.frame)) (by simp only [jump, instructionBaseFacts, List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inr True.intro))
    obtain ⟨u, hu, uInside⟩ := dx
    obtain ⟨v, hv, vInside⟩ := fy
    have sameX : x = u := Option.some.inj (xd.symm.trans hu)
    have sameY : y = v := Option.some.inj (yf.symm.trans hv)
    have sourceLeft := map.encode_sound ast env image.read fp represented a _ _ leftEncoded (congrArg (Option.map Value.scalar) hx)
    have sourceRight := map.encode_sound ast env image.read fp represented b _ _ rightEncoded (congrArg (Option.map Value.scalar) hy)
    have registers : next = ⟨gpow (start + certificate.code.length + 1), fp⟩ := by
      rw [executeJump_zero image.read ⟨gpow (start + certificate.code.length), fp⟩ next
        (gpow certificate.condition) (gpow certificate.destination) (gpow certificate.frame) hc executed]
      simp only [Regs.next, gpow_succ]
    rw [registers] at tail
    refine ⟨established.1, established.2, ?_, remaining, by omega, tail⟩
    exact .intrinsic (.cons sourceLeft (.cons sourceRight .nil)) ⟨sameX ▸ uInside, sameY ▸ vInside⟩

end LeanVmSecurity.Recursion.Translation.Dsl
