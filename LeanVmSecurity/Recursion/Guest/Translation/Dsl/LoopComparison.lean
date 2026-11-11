/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopTail

/-! Loop entry tests preserve the exact zero decision, including proved nonempty constant loops. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopComparison
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A test either computes the source XOR or independently proves both tests nonzero. -/
inductive Evidence where
  /-- The actual jump condition equals the source counter difference. -/
  | xor (proof : EqualityProof)
  /-- Both the actual condition and the source counter difference are nonzero. -/
  | nonzero (condition difference : NonzeroProof)

/-- Check the exact operands of either equivalent zero test. -/
def check (premises : List Equation) (condition left right : Term) : Evidence → Bool
  | .xor proof => checkTermEq premises condition (.add left right) proof
  | .nonzero actual difference =>
    decide (actual.check premises = some condition ∧ difference.check premises = some (.add left right))

/-- Accepted test evidence reads the actual condition and preserves precisely the source equality decision. -/
theorem sound (premises : List Equation) (condition left right : Term) (evidence : Evidence)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (x y : E) (leftRead : left.eval read fp = some x) (rightRead : right.eval read fp = some y)
    (checked : check premises condition left right evidence = true) :
    ∃ value, condition.eval read fp = some value ∧ (value = 0 ↔ x = y) := by
  cases evidence with
  | xor proof =>
    obtain ⟨value, actual, difference⟩ := checkTermEq_sound premises condition (.add left right) proof read fp valid checked
    have sumRead : (Term.add left right).eval read fp = some (x + y) := by
      simp only [Term.eval, leftRead, rightRead]; rfl
    have same := Option.some.inj (difference.symm.trans sumRead)
    exact ⟨value, actual, same ▸ xor_zero_iff x y⟩
  | nonzero actual difference =>
    have checked := of_decide_eq_true checked
    obtain ⟨value, actualRead, actualNonzero⟩ := actual.check_sound premises read fp valid condition checked.1
    obtain ⟨delta, deltaRead, deltaNonzero⟩ := difference.check_sound premises read fp valid (.add left right) checked.2
    have sumRead : (Term.add left right).eval read fp = some (x + y) := by
      simp only [Term.eval, leftRead, rightRead]; rfl
    have deltaValue := Option.some.inj (deltaRead.symm.trans sumRead)
    refine ⟨value, actualRead, ?_⟩
    constructor
    · intro zero; exact False.elim (actualNonzero zero)
    · intro same
      exact False.elim (deltaNonzero (deltaValue.trans ((xor_zero_iff x y).mpr same)))

/-- A VM jump depends only on whether its actual condition is zero. -/
theorem execute (read : K → Option E) (regs next : Regs K) (c d f target frame : K) (value x y : E)
    (condition : read (regs.fp * c) = some value) (zero : value = 0 ↔ x = y)
    (destination : read (regs.fp * d) = some (ofK target))
    (pointer : read (regs.fp * f) = some (ofK frame))
    (execution : executeWith read regs (.jump c d f) = some next) :
    next = if x = y then regs.next else ⟨target, frame⟩ := by
  have vc : instructionVC read regs (.jump c d f)
      (fun result => result = if x = y then regs.next else ⟨target, frame⟩) := by
    intro actual actualRead dest destRead ptr ptrRead _
    rw [condition] at actualRead
    rw [destination] at destRead
    rw [pointer] at ptrRead
    cases actualRead; cases destRead; cases ptrRead
    simp only [zero, limb_ofK]
    rfl
  exact (instructionVC_iff _ _ _ _).mp vc next execution

end LeanVmSecurity.Recursion.Translation.Dsl.LoopComparison
