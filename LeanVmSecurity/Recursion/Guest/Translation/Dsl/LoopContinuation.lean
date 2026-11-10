/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopCutpoints

/-! Fallthrough loop contracts preserve the exact enclosing source environment at their saved VM continuation. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopCutpoints
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A fallthrough iteration always reaches a strictly shorter invariant cutpoint after its complete source body. -/
def AdvancesNext (ast : Ast) (prog : Program) {κ : Nat} (image : MemImage κ) (env : Env)
    (name : String) (body : List Stmt) (stop : K) (invariant : Regs K → K → Prop) : Prop :=
  ∀ steps regs current, invariant regs current →
    run prog image steps regs = some (Regs.final prog) → current ≠ stop →
      ∃ middle next remaining, Block ast image.read (bind env name (.scalar (ofK current)) none) body (.next middle) ∧
        remaining < steps ∧ invariant next (current * g) ∧
        run prog image remaining next = some (Regs.final prog)

/-- Finite fallthrough cutpoint contracts prove a complete loop that restores its original source environment. -/
theorem sound_next (ast : Ast) (prog : Program) {κ : Nat} (image : MemImage κ) (env : Env)
    (name : String) (body : List Stmt) (stop : K) (exit : Regs K)
    (invariant : Regs K → K → Prop)
    (advance : AdvancesNext ast prog image env name body stop invariant)
    (finish : Exits prog image stop exit invariant)
    (steps : Nat) (regs : Regs K) (current : K) (established : invariant regs current)
    (execution : run prog image steps regs = some (Regs.final prog)) :
    ∃ remaining, Loop ast image.read env name body current stop (.next env) ∧
      remaining ≤ steps ∧ run prog image remaining exit = some (Regs.final prog) := by
  induction steps using Nat.strong_induction_on generalizing regs current with
  | h steps ih =>
    by_cases stopped : current = stop
    · subst current
      obtain ⟨remaining, count, continuation⟩ := finish steps regs established execution
      exact ⟨remaining, .done, count, continuation⟩
    · obtain ⟨middle, next, restSteps, bodyRun, decrease, preserved, suffix⟩ :=
        advance steps regs current established execution stopped
      obtain ⟨remaining, loop, count, continuation⟩ := ih restSteps decrease next (current * g) preserved suffix
      exact ⟨remaining, .step stopped bodyRun loop, by omega, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.LoopCutpoints
