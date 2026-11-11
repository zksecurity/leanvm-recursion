/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.WholeSpongeStep

/-! Unavoidable nonjump lookahead exposes fixed-image facts without changing the source or VM cursor. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Lookahead
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Preserve all original premise indices while adding only exact unavoidable instruction and permutation consequences. -/
def facts (start : Nat) (code : List Instr) (premises : List Equation) : List Equation :=
  appendEquations premises (WholeSpongeStep.facts start code [])

/-- Every observed fact holds on the same image before any source statement or VM cursor is advanced. -/
theorem sound (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (code : List Instr)
    (premises : List Equation) (interval : checkInterval (Range.program raw) start code = true)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∀ eq ∈ facts start code premises, eq.Holds image.read fp := by
  intro eq member
  rcases appendEquations_mem premises _ eq member with old | observed
  · exact valid eq old
  · exact WholeSpongeStep.facts_sound raw start code [] interval image steps fp
      (by intro selected member; cases member) execution eq observed

end LeanVmSecurity.Recursion.Translation.Dsl.Lookahead
