/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Replay

/-! Chronological reader replay agrees with the exact fixed-image execution checker. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Forgetting replay's pre-states gives exactly the existing checker, including every failure mode. -/
theorem replay_length {κ : Nat} (small : κ < 64) (prog : Program) (image : MemImage κ)
    (fuel : Nat) (regs : Regs K) :
    (replay prog image fuel regs).map List.length = runToHalt prog image [] fuel regs := by
  induction fuel generalizing regs with
  | zero => simp only [replay, runToHalt]; split <;> rfl
  | succ fuel ih =>
      rw [replay, runToHalt, stepIndexed_eq_step small, stepChecked_eq_step small]
      split
      · rfl
      · cases step prog image regs with
        | none => rfl
        | some next =>
            dsimp only
            rw [← ih next]
            cases replay prog image fuel next <;> rfl

/-- Every successful exact checker run yields a replay with precisely the same number of pre-states. -/
theorem replay_exists_of_checked {κ : Nat} (small : κ < 64) (prog : Program) (image : MemImage κ)
    (fuel : Nat) (regs : Regs K) (steps : Nat)
    (checked : runToHalt prog image [] fuel regs = .ok steps) :
    ∃ states, replay prog image fuel regs = .ok states ∧ states.length = steps := by
  rw [← replay_length small] at checked
  cases found : replay prog image fuel regs with
  | error message => rw [found] at checked; cases checked
  | ok states =>
      rw [found] at checked
      exact ⟨states, rfl, Except.ok.inj checked⟩

/-- A successful replay is an exact semantic run to the full final register pair within its budget. -/
theorem replay_run {κ : Nat} (small : κ < 64) (prog : Program) (image : MemImage κ)
    (fuel : Nat) (regs : Regs K) (states : List (Regs K))
    (checked : replay prog image fuel regs = .ok states) :
    states.length ≤ fuel ∧ run prog image states.length regs = some (Regs.final prog) := by
  apply (runToHalt_eq_ok_iff small prog image [] fuel states.length regs).mp
  rw [← replay_length small, checked]
  rfl

/-- Every valid fixed-image execution has a chronological replay at any sufficient fuel budget. -/
theorem replay_of_valid (prog : Program) (input : PublicInput) (trace : Trace prog)
    (valid : ValidExecution prog input trace) (fuel : Nat) (enough : trace.steps ≤ fuel) :
    ∃ states, replay prog trace.image fuel Regs.initial = .ok states ∧ states.length = trace.steps := by
  have small : trace.κ < 64 := by
    have upper := valid.1.2.1
    change trace.κ ≤ 32 at upper
    omega
  exact replay_exists_of_checked small prog trace.image fuel Regs.initial trace.steps
    ((runToHalt_eq_ok_iff small prog trace.image [] fuel trace.steps Regs.initial).mpr ⟨enough, valid.2⟩)

/-- The replay's entry at each index is exactly the semantic pre-state after that many transitions. -/
theorem replay_chronology {κ : Nat} (small : κ < 64) (prog : Program) (image : MemImage κ)
    (fuel : Nat) (regs : Regs K) (states : List (Regs K))
    (checked : replay prog image fuel regs = .ok states) :
    ∀ i (bound : i < states.length), run prog image i regs = some states[i] := by
  induction fuel generalizing regs states with
  | zero =>
      rw [replay] at checked
      split at checked
      · cases checked
        intro i bound
        exact (Nat.not_lt_zero i bound).elim
      · cases checked
  | succ fuel ih =>
      rw [replay] at checked
      split at checked
      · cases checked
        intro i bound
        exact (Nat.not_lt_zero i bound).elim
      · rename_i notFinal
        rw [stepIndexed_eq_step small] at checked
        cases advanced : step prog image regs with
        | none => rw [advanced] at checked; cases checked
        | some next =>
            rw [advanced] at checked
            dsimp only at checked
            cases tail : replay prog image fuel next with
            | error message => rw [tail] at checked; cases checked
            | ok rest =>
                rw [tail] at checked
                have same : regs :: rest = states := Except.ok.inj checked
                subst states
                intro i bound
                cases i with
                | zero => rfl
                | succ i =>
                    rw [run_succ_of_ne notFinal, advanced]
                    exact ih next rest tail i (Nat.lt_of_succ_lt_succ bound)

end LeanVmSecurity.Recursion.GuestReader
