/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Validator

/-! Nonzero conditional jumps retain the exact target continuation of an actual successful run. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.BranchStep
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A successful jump with any nonzero condition takes its actual target and frame. -/
theorem execute_taken (read : K → Option E) (r next : Regs K)
    (c d f target frame : K) (value : E) (nonzero : value ≠ 0)
    (condition : read (r.fp * c) = some value)
    (destination : read (r.fp * d) = some (ofK target))
    (pointer : read (r.fp * f) = some (ofK frame))
    (execution : executeWith read r (.jump c d f) = some next) :
    next = ⟨target, frame⟩ := by
  have vc : instructionVC read r (.jump c d f) (fun result => result = ⟨target, frame⟩) := by
    intro x hx y hy z hz _
    rw [condition] at hx
    rw [destination] at hy
    rw [pointer] at hz
    cases hx; cases hy; cases hz
    simp only [nonzero, ↓reduceIte, limb_ofK]
    rfl
  exact (instructionVC_iff _ _ _ _).mp vc next execution

/-- A taken conditional jump consumes one transition and preserves the shorter successful target run. -/
theorem jump_split {κ : Nat} (prog : Program) (image : MemImage κ)
    (pc fp : K) (steps : Nat) (c d f target frame : K) (value : E)
    (notFinal : (⟨pc, fp⟩ : Regs K) ≠ Regs.final prog)
    (fetched : prog.fetch pc = some (.jump c d f))
    (condition : image.read (fp * c) = some value) (nonzero : value ≠ 0)
    (destination : image.read (fp * d) = some (ofK target))
    (pointer : image.read (fp * f) = some (ofK frame))
    (execution : run prog image steps ⟨pc, fp⟩ = some (Regs.final prog)) :
    ∃ remaining, steps = remaining + 1 ∧
      run prog image remaining ⟨target, frame⟩ = some (Regs.final prog) := by
  cases steps with
  | zero => exact False.elim (notFinal (Option.some.inj execution))
  | succ steps =>
    rw [run_succ_of_ne notFinal] at execution
    obtain ⟨next, head, tail⟩ := Option.bind_eq_some_iff.mp execution
    have entered := execute_taken image.read ⟨pc, fp⟩ next c d f target frame value nonzero
      condition destination pointer (execute_of_step fetched head)
    subst next
    exact ⟨steps, rfl, tail⟩

end LeanVmSecurity.Recursion.GuestReader.BranchStep
