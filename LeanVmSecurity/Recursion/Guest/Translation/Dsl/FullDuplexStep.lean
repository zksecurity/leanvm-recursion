/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FullDuplex
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Jumps

/-! Full-rate source duplexes consume the actual precompile instruction at the exact source-trace cursor. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.FullDuplexStep
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Check the complete full-rate source intrinsic, exact fetched instruction and all actual precompile reads. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) (instruction : Instr) (certificate : FullDuplex.Certificate) : Option (List Equation) := do
  let .call _ "keccak" [a, b, out, .call "__kw_tail" [tailExpression], .call "__kw_cap" [capacity]] := stmt | none
  let .keccak om tail b8 cap output false false := instruction | none
  guard (checkInterval (Range.program raw) start [instruction])
  let facts := premises ++ Duplex.readFacts om tail b8 cap output
  let _ ← FullDuplex.check ast map facts a b tailExpression out capacity om tail b8 cap output certificate
  pure facts

/-- Accepted full-rate precompile steps reconstruct the original source intrinsic and exact shorter same-frame continuation. -/
theorem sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) (instruction : Instr) (certificate : FullDuplex.Certificate)
    (facts : List Equation) (checked : check ast raw start map premises stmt instruction certificate = some facts)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp) (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    (∀ eq ∈ facts, eq.Holds image.read fp) ∧ Statement ast image.read env stmt (.next env) ∧
      ∃ remaining, steps = 1 + remaining ∧
        run (Range.program raw) image remaining ⟨gpow (start + 1), fp⟩ = some (Regs.final (Range.program raw)) := by
  unfold check at checked
  split at checked <;> try contradiction
  rename_i line a b out tailExpression capacity
  split at checked <;> try contradiction
  rename_i om tail b8 cap output
  obtain ⟨interval, tailCheck⟩ := guard_some checked
  obtain ⟨sizes, duplexChecked, same⟩ := Option.bind_eq_some_iff.mp tailCheck
  cases same
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start [_] interval
  have notFinal := beforeSentinel (Range.program raw) start fp (by simp only [List.length_singleton] at before; omega)
  have selected := (fetched 0 _ (by rfl)).1
  simp only [Nat.add_zero] at selected
  cases steps with
  | zero => exact False.elim (notFinal (Option.some.inj execution))
  | succ remaining =>
    rw [run_succ_of_ne notFinal] at execution
    obtain ⟨next, first, continuation⟩ := Option.bind_eq_some_iff.mp execution
    have executed := execute_of_step selected first
    have reads := Duplex.readFacts_sound image.read ⟨gpow start, fp⟩ next om tail b8 cap output false false executed
    have established : ∀ eq ∈ premises ++ Duplex.readFacts om tail b8 cap output, eq.Holds image.read fp := by
      intro eq member
      rcases List.mem_append.mp member with old | actual
      · exact valid eq old
      · exact reads eq actual
    obtain ⟨values, arguments, intrinsic⟩ := FullDuplex.sound ast map _ a b tailExpression out capacity om tail b8 cap output certificate
      sizes.1 sizes.2 duplexChecked image.read (gpow start) fp env represented established next executed
    have nextRegs : next = ⟨gpow (start + 1), fp⟩ := by
      rw [executeWith_fallthrough image.read _ next _ (by intro equal; cases equal) executed]
      simp only [Regs.next, gpow_succ]
    rw [nextRegs] at continuation
    exact ⟨established, .intrinsic arguments intrinsic, remaining, by omega, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.FullDuplexStep
