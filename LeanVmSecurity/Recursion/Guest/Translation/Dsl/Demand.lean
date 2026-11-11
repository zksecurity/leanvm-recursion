/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexStep

/-! The next unavoidable instruction supplies its demanded reads before an enclosing source invocation. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Demand
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Demanded scalar operands and complete precompile words retain their actual instruction locations. -/
def equations (instruction : Instr) : List Equation :=
  instructionReadEquations instruction ++ match instruction with
    | .keccak om tail b8 cap out _ _ => Duplex.readFacts om tail b8 cap out
    | _ => []

/-- Repeated source statements share demanded evidence without appending duplicate premises. -/
def facts (instruction : Instr) (premises : List Equation) (bases : List Term) : List Equation × List Term :=
  (premises ++ (equations instruction).filter (fun eq =>
    !premises.any (fun old => old.left == eq.left && old.right == eq.right)),
   bases ++ (instructionBaseFacts instruction).filter (fun term => !bases.contains term))

/-- Read anticipation is bound to the exact next fetched instruction strictly before the sentinel. -/
def check (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (instruction : Instr) : Bool :=
  decide (start < 2 ^ 19 - 1) && decide ((raw[start]?).map (·.instruction) = some instruction)

/-- Every anticipated read is established by the exact next successful instruction, without advancing its cursor. -/
theorem sound (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (instruction : Instr)
    (premises : List Equation) (bases : List Term) (checked : check raw start instruction = true)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    (∀ eq ∈ (facts instruction premises bases).1, eq.Holds image.read fp) ∧
      (∀ term ∈ (facts instruction premises bases).2, BaseFact image.read fp term) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨actual, selected, same⟩ := Option.map_eq_some_iff.mp checked.2
  have fetched := Range.fetch_raw raw start actual (by omega) selected
  rw [same] at fetched
  have notFinal := beforeSentinel (Range.program raw) start fp checked.1
  cases steps with
  | zero => exact False.elim (notFinal (Option.some.inj execution))
  | succ remaining =>
    rw [run_succ_of_ne notFinal] at execution
    obtain ⟨next, first, _⟩ := Option.bind_eq_some_iff.mp execution
    have executed := execute_of_step fetched first
    have reads : ∀ eq ∈ equations instruction, eq.Holds image.read fp := by
      intro eq member
      rcases List.mem_append.mp member with scalar | precompile
      · exact instructionReadEquations_sound image.read _ next instruction executed eq scalar
      · cases instruction with
        | xor | mulNative | setConstant | deref | jump => cases precompile
        | keccak om tail b8 cap out oddIn oddOut =>
          exact Duplex.readFacts_sound image.read _ next om tail b8 cap out oddIn oddOut executed eq precompile
    constructor
    · intro eq member
      rcases List.mem_append.mp member with old | added
      · exact valid eq old
      · exact reads eq (List.mem_of_mem_filter added)
    · intro term member
      rcases List.mem_append.mp member with old | added
      · exact baseValid term old
      · exact instructionBaseFacts_sound image.read _ next instruction executed term (List.mem_of_mem_filter added)

end LeanVmSecurity.Recursion.Translation.Dsl.Demand
