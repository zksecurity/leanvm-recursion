/-
Copyright (c) 2026 zkSecurity.
Adapted from leanerVM (Apache-2.0).
  LeanVmSecurity.Semantics.Execution

  The execution loop with its halting test, traces, and valid executions.
-/

module

public import LeanVmSecurity.Semantics.Step

/-!
# Exact executions and public boundaries

Execution starts at `(1, 1)` and halts at `(g^(Nprog - 1), 1)`. The full register pair
is tested before fetching. A trace fixes the memory image and the exact number of transitions.
-/

namespace LeanVmSecurity.Semantics

open LeanVmSecurity.Field

@[expose] public section

/-! ## Boundary registers -/

/-- The initial registers `(1, 1)`, that is `(g^0, g^0)` (specification §2). -/
def Regs.initial : Regs K := ⟨1, 1⟩

/-- The final program counter `g^(Nprog - 1)`. -/
def Program.finalPc (prog : Program) : K := gpow (2 ^ prog.logSize - 1)

/-- The final program slot is not a jump, a program-shape premise for constraint arguments. -/
def SentinelSafe (prog : Program) : Prop :=
  (prog.code ⟨2 ^ prog.logSize - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩).opcode ≠ .jump

/-- Sentinel safety is checked from the last typed instruction, without an address search. -/
instance (prog : Program) : Decidable (SentinelSafe prog) :=
  inferInstanceAs (Decidable (_ ≠ Opcode.jump))

/-- The final register pair `(g^(Nprog - 1), 1)`. -/
def Regs.final (prog : Program) : Regs K := ⟨prog.finalPc, 1⟩

/-! ## The loop -/

/-- Take exactly `n` transitions, stopping before a fetch at the complete final register pair. -/
noncomputable def run {κ : ℕ} (prog : Program) (L : MemImage κ) : ℕ → Regs K → Option (Regs K)
  | 0, r => some r
  | n + 1, r => if r = Regs.final prog then none else step prog L r >>= run prog L n

/-! ## Traces and valid executions -/

/-- What the prover chooses for a run of `prog`: the memory log-size, the committed image, and
the number of steps (§2, "Non determinism"). -/
structure Trace (prog : Program) where
  /-- The memory log-size `κ_mem`. -/
  κ : ℕ
  /-- The committed memory image. -/
  image : MemImage κ
  /-- The exact number of main-run transitions, excluding padding rows. -/
  steps : ℕ

/-- The verifier's boundary on a trace: `16 ≤ κ ≤ 32`, and the two public words at `g^0` and
`g^1` (§2; §6.1). -/
def HasPublicBoundary {prog : Program} (input : PublicInput) (t : Trace prog) : Prop :=
  minLogMem ≤ t.κ ∧ t.κ ≤ maxLogMem ∧
    t.image.read (gpow 0) = some input.word0 ∧ t.image.read (gpow 1) = some input.word1

/-- A valid execution of `prog` on `input`: the boundary holds and `t.steps` steps from `(1, 1)`
halt at `(g^(N_prog - 1), 1)` (§2). -/
def ValidExecution (prog : Program) (input : PublicInput) (t : Trace prog) : Prop :=
  HasPublicBoundary input t ∧ run prog t.image t.steps Regs.initial = some (Regs.final prog)

/-- The register sequence `r_0 = (1, 1), r_1, …, r_steps` of a trace; a prefix that fails to
run is dropped, so a valid trace has exactly `steps + 1` entries (`Trace.regs_length`). -/
noncomputable def Trace.regs {prog : Program} (t : Trace prog) : List (Regs K) :=
  (List.range (t.steps + 1)).filterMap fun n ↦ run prog t.image n Regs.initial

/-! ## Load-bearing lemmas -/

section

variable {κ : ℕ} {prog : Program} {L : MemImage κ}

/-- Zero steps go nowhere. -/
@[simp] theorem run_zero (r : Regs K) : run prog L 0 r = some r := rfl

/-- Test the complete final state, then fetch, execute, and continue. -/
theorem run_succ (n : ℕ) (r : Regs K) :
    run prog L (n + 1) r = if r = Regs.final prog then none else step prog L r >>= run prog L n :=
  rfl

/-- A nonfinal register pair takes a step. -/
theorem run_succ_of_ne {r : Regs K} (h : r ≠ Regs.final prog) (n : ℕ) :
    run prog L (n + 1) r = step prog L r >>= run prog L n := by
  rw [run_succ, ite_eq_right h]

/-- The complete final register pair has no outgoing run transition. -/
theorem run_succ_of_eq {r : Regs K} (h : r = Regs.final prog) (n : ℕ) :
    run prog L (n + 1) r = none := by
  rw [run_succ, ite_eq_left h]

/-- Runs compose. -/
theorem run_add (m n : ℕ) (r : Regs K) :
    run prog L (m + n) r = run prog L m r >>= run prog L n := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, run_succ, run_succ]
    split_ifs
    · rfl
    · rw [bind_assoc]
      exact bind_congr fun r' ↦ ih r'

/-- A run of `m + n` steps passes through the registers after `m`. -/
theorem run_prefix {m n : ℕ} {r r'' : Regs K} (h : run prog L (m + n) r = some r'') :
    ∃ r', run prog L m r = some r' ∧ run prog L n r' = some r'' := by
  rw [run_add] at h
  exact Option.bind_eq_some_iff.mp h

/-- A state with an outgoing run transition differs from the complete final pair. -/
theorem ne_final_of_run_succ {n : ℕ} {r r' : Regs K} (h : run prog L (n + 1) r = some r') :
    r ≠ Regs.final prog :=
  fun hpc ↦ by rw [run_succ_of_eq hpc] at h; exact Option.some_ne_none r' h.symm

/-- Every intermediate state of an exact run differs from the complete final register pair. -/
theorem run_intermediate {n : ℕ} {r r' : Regs K} (h : run prog L n r = some r') {m : ℕ}
    (hm : m < n) : ∃ r₁, run prog L m r = some r₁ ∧ r₁ ≠ Regs.final prog := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  obtain ⟨r₁, h₁, h₂⟩ := run_prefix h
  exact ⟨r₁, h₁, ne_final_of_run_succ h₂⟩

end

/-- A trace that runs has `steps + 1` register states. -/
theorem Trace.regs_length {prog : Program} {t : Trace prog} {r : Regs K}
    (h : run prog t.image t.steps Regs.initial = some r) : t.regs.length = t.steps + 1 := by
  rw [Trace.regs]
  refine (List.filterMap_length_eq_length.mpr ?_).trans List.length_range
  intro n hn
  rcases Nat.lt_succ_iff_lt_or_eq.mp (List.mem_range.mp hn) with hlt | rfl
  · obtain ⟨r₁, h₁, -⟩ := run_intermediate h hlt
    simp [h₁]
  · simp [h]

end
end LeanVmSecurity.Semantics
