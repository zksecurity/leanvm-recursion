/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopContinuation

/-! Loop postconditions retain the facts established at the final invariant cutpoint. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopPostconditions
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Complete loop simulation exports a property proved at its stopping cutpoint on the same image. -/
theorem sound (ast : Ast) (prog : Program) {κ : Nat} (image : MemImage κ) (env : Env)
    (name : String) (body : List Stmt) (stop : K) (exit : Regs K)
    (invariant : Regs K → K → Prop) (postcondition : Prop)
    (advance : LoopCutpoints.AdvancesNext ast prog image env name body stop invariant)
    (finish : LoopCutpoints.Exits prog image stop exit invariant)
    (establish : ∀ regs, invariant regs stop → postcondition)
    (steps : Nat) (regs : Regs K) (current : K) (established : invariant regs current)
    (execution : run prog image steps regs = some (Regs.final prog)) :
    ∃ remaining, Loop ast image.read env name body current stop (.next env) ∧ postcondition ∧
      remaining ≤ steps ∧ run prog image remaining exit = some (Regs.final prog) := by
  induction steps using Nat.strong_induction_on generalizing regs current with
  | h steps ih =>
    by_cases stopped : current = stop
    · subst current
      obtain ⟨remaining, count, continuation⟩ := finish steps regs established execution
      exact ⟨remaining, .done, establish regs established, count, continuation⟩
    · obtain ⟨middle, next, restSteps, bodyRun, decrease, preserved, suffix⟩ :=
        advance steps regs current established execution stopped
      obtain ⟨remaining, loop, post, count, continuation⟩ :=
        ih restSteps decrease next (current * g) preserved suffix
      exact ⟨remaining, .step stopped bodyRun loop, post, by omega, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.LoopPostconditions
