/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Statement
public import LeanVmSecurity.Recursion.Guest.Translation.Program

/-! The fixed production aggregation deployment. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Aggregation
open LeanVmSecurity.Semantics

/-- The pinned compiler output leaves the final slot for a non-jump halt sentinel. -/
theorem program_wellFormed : Arithmetization.WellFormedBytecode Translation.Pinned.program := by
  apply (Arithmetization.wellFormedBytecode_iff _).mpr
  have count : (Translation.Pinned.parsed.get Translation.Pinned.parsed_checked.1).size = 488806 := by
    obtain ⟨raw, parsed, size⟩ := Option.map_eq_some_iff.mp Translation.Pinned.parsed_checked.2
    have getEq : Translation.Pinned.parsed.get Translation.Pinned.parsed_checked.1 = raw := by
      apply Option.some.inj
      exact (Option.some_get _).trans parsed
    rw [getEq]
    exact size
  change (Translation.Pinned.program.code ⟨2 ^ 19 - 1, by decide⟩).opcode ≠ Opcode.jump
  unfold Translation.Pinned.program
  dsimp only
  rw [dite_eq_right (by rw [count]; decide)]
  exact nofun

/-- The deployed bytecode and standard production Johnson profile. -/
def setup : Setup :=
  ⟨Translation.Pinned.program, Instance.productionChoices, program_wellFormed⟩

end LeanVmSecurity.Recursion.Aggregation
