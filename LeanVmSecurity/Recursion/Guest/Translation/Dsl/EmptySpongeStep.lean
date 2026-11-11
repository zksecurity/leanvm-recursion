/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EmptySponge
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Jumps

/-! Empty sponge finalization consumes its exact precompile and all visible result copies. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.EmptySpongeStep
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Check the complete source byte hash and copy suffix, exact fetched instruction and all actual precompile reads. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) (instruction : Instr) (copies : List Instr) (certificate : EmptySponge.Certificate) : Option (List Equation) := do
  let .call _ "keccak_cells" [.listLit [.lit 0], out, .call "__kw_state" [state], .call "__kw_len" [.lit 0]] := stmt | none
  let .keccak om tail b8 cap output false false := instruction | none
  guard (checkInterval (Range.program raw) start [instruction])
  guard (checkInterval (Range.program raw) (start + 1) copies)
  let facts := (extendFacts (start + 1) copies (premises ++ Duplex.readFacts om tail b8 cap output) []).1
  let _ ← EmptySponge.check ast map facts state out om tail b8 cap output certificate
  pure facts

/-- Accepted padded-hash steps reconstruct the original source intrinsic and exact shorter same-frame continuation. -/
theorem sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) (instruction : Instr) (copies : List Instr) (certificate : EmptySponge.Certificate)
    (facts : List Equation) (checked : check ast raw start map premises stmt instruction copies certificate = some facts)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp) (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    (∀ eq ∈ facts, eq.Holds image.read fp) ∧ Statement ast image.read env stmt (.next env) ∧
      ∃ remaining, steps = 1 + copies.length + remaining ∧
        run (Range.program raw) image remaining ⟨gpow (start + 1 + copies.length), fp⟩ = some (Regs.final (Range.program raw)) := by
  unfold check at checked
  split at checked <;> try contradiction
  rename_i line out state
  split at checked <;> try contradiction
  rename_i om tail b8 cap output
  obtain ⟨interval, tailCheck⟩ := guard_some checked
  obtain ⟨copiesInterval, tailCheck⟩ := guard_some tailCheck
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
    have nextRegs : next = ⟨gpow (start + 1), fp⟩ := by
      rw [executeWith_fallthrough image.read _ next _ (by intro equal; cases equal) executed]
      simp only [Regs.next, gpow_succ]
    rw [nextRegs] at continuation
    have copied := (extendFacts_sound raw image (start + 1) remaining fp copies _ [] established
      (by intro term member; cases member) copiesInterval continuation).1
    obtain ⟨values, arguments, intrinsic⟩ := EmptySponge.sound ast map _ state out om tail b8 cap output certificate
      sizes duplexChecked image.read (gpow start) fp env represented copied next executed
    obtain ⟨copyBound, copyFetched⟩ := checkInterval_sound (Range.program raw) (start + 1) copies copiesInterval
    obtain ⟨tailSteps, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image copies
      (start + 1) remaining fp copyBound copyFetched continuation
    exact ⟨copied, .intrinsic arguments intrinsic, tailSteps, by omega, suffix⟩

end LeanVmSecurity.Recursion.Translation.Dsl.EmptySpongeStep
