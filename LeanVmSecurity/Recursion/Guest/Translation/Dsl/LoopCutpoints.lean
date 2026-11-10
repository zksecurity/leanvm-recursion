/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Flow

/-! Loop cutpoint simulation uses the remaining successful VM execution as its well-founded measure. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.LoopCutpoints
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An iteration contract exposes either a checked source return or a strictly shorter next-cutpoint execution. -/
def Advances (ast : Ast) (prog : Program) {κ : Nat} (image : MemImage κ) (env : Env)
    (name : String) (body : List Stmt) (stop : K) (exit : Regs K)
    (invariant : Regs K → K → Prop) : Prop :=
  ∀ steps regs current, invariant regs current →
    run prog image steps regs = some (Regs.final prog) → current ≠ stop →
      (∃ values remaining, Block ast image.read (bind env name (.scalar (ofK current)) none) body (.returned values) ∧
        remaining < steps ∧ run prog image remaining exit = some (Regs.final prog)) ∨
      (∃ middle next remaining, Block ast image.read (bind env name (.scalar (ofK current)) none) body (.next middle) ∧
        remaining < steps ∧ invariant next (current * g) ∧
        run prog image remaining next = some (Regs.final prog))

/-- The stopping cutpoint reaches the exact saved caller continuation without consuming another source iteration. -/
def Exits (prog : Program) {κ : Nat} (image : MemImage κ) (stop : K) (exit : Regs K)
    (invariant : Regs K → K → Prop) : Prop :=
  ∀ steps regs, invariant regs stop → run prog image steps regs = some (Regs.final prog) →
    ∃ remaining, remaining ≤ steps ∧ run prog image remaining exit = some (Regs.final prog)

/-- Local cutpoint contracts imply complete source-loop execution without unrolling its runtime iteration count. -/
theorem sound (ast : Ast) (prog : Program) {κ : Nat} (image : MemImage κ) (env : Env)
    (name : String) (body : List Stmt) (stop : K) (exit : Regs K)
    (invariant : Regs K → K → Prop)
    (advance : Advances ast prog image env name body stop exit invariant)
    (finish : Exits prog image stop exit invariant)
    (steps : Nat) (regs : Regs K) (current : K) (established : invariant regs current)
    (execution : run prog image steps regs = some (Regs.final prog)) :
    ∃ outcome remaining, Loop ast image.read env name body current stop outcome ∧
      remaining ≤ steps ∧ run prog image remaining exit = some (Regs.final prog) := by
  induction steps using Nat.strong_induction_on generalizing regs current with
  | h steps ih =>
    by_cases stopped : current = stop
    · subst current
      obtain ⟨remaining, count, continuation⟩ := finish steps regs established execution
      exact ⟨.next env, remaining, .done, count, continuation⟩
    · rcases advance steps regs current established execution stopped with returned | advanced
      · obtain ⟨values, remaining, bodyRun, count, continuation⟩ := returned
        exact ⟨.returned values, remaining, .returned stopped bodyRun, Nat.le_of_lt count, continuation⟩
      · obtain ⟨middle, next, restSteps, bodyRun, decrease, preserved, suffix⟩ := advanced
        obtain ⟨outcome, remaining, loop, count, continuation⟩ := ih restSteps decrease next (current * g) preserved suffix
        exact ⟨outcome, remaining, .step stopped bodyRun loop, by omega, continuation⟩

/-- A constant-bound source loop inherits its checked cutpoint execution and exact caller continuation. -/
theorem forConst (ast : Ast) (prog : Program) {κ : Nat} (image : MemImage κ) (env : Env)
    (line : Nat) (name : String) (body : List Stmt) (lo hi : Nat) (exit : Regs K)
    (invariant : Regs K → K → Prop)
    (advance : Advances ast prog image env name body (gpow hi) exit invariant)
    (finish : Exits prog image (gpow hi) exit invariant)
    (steps : Nat) (regs : Regs K) (established : invariant regs (gpow lo))
    (execution : run prog image steps regs = some (Regs.final prog)) :
    ∃ outcome remaining, Statement ast image.read env (.for_ line name lo (.const hi) body) outcome ∧
      remaining ≤ steps ∧ run prog image remaining exit = some (Regs.final prog) := by
  obtain ⟨outcome, remaining, source, count, continuation⟩ :=
    sound ast prog image env name body (gpow hi) exit invariant advance finish steps regs (gpow lo) established execution
  exact ⟨outcome, remaining, .forConst source, count, continuation⟩

/-- A runtime-bound source loop evaluates its stopping value once and retains the exact cutpoint and caller frames. -/
theorem forRuntime (ast : Ast) (prog : Program) {κ : Nat} (image : MemImage κ) (env : Env)
    (line : Nat) (name : String) (body : List Stmt) (lo : Nat) (hi : Expr) (stop : K) (exit : Regs K)
    (bound : Eval ast image.read env hi (.scalar (ofK stop))) (invariant : Regs K → K → Prop)
    (advance : Advances ast prog image env name body stop exit invariant)
    (finish : Exits prog image stop exit invariant)
    (steps : Nat) (regs : Regs K) (established : invariant regs (gpow lo))
    (execution : run prog image steps regs = some (Regs.final prog)) :
    ∃ outcome remaining, Statement ast image.read env (.for_ line name lo (.runtime hi) body) outcome ∧
      remaining ≤ steps ∧ run prog image remaining exit = some (Regs.final prog) := by
  obtain ⟨outcome, remaining, source, count, continuation⟩ :=
    sound ast prog image env name body stop exit invariant advance finish steps regs (gpow lo) established execution
  exact ⟨outcome, remaining, .forRuntime bound source, count, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.LoopCutpoints
