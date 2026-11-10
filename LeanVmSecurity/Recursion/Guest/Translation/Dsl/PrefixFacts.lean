/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Calls

/-! Premise tables extend only with constraints of the actual executed prefix. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Extend a caller's fact tables only with constraints of its actually executed nonjump prefix. -/
def extendFacts (start : Nat) (code : List Instr) (premises : List Equation) (bases : List Term) :
    List Equation × List Term :=
  let added := prefixFacts start code
  (premises ++ added.1, bases ++ added.2)

/-- Fact-table extension is justified solely by inherited facts and actual execution of its checked prefix. -/
theorem extendFacts_sound {κ : Nat} (raw : Array Translation.Pinned.RawInstruction) (image : MemImage κ)
    (start steps : Nat) (fp : K) (code : List Instr) (premises : List Equation) (bases : List Term)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) (baseValid : ∀ term ∈ bases, BaseFact image.read fp term)
    (interval : checkInterval (Range.program raw) start code = true)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    (∀ eq ∈ (extendFacts start code premises bases).1, eq.Holds image.read fp) ∧
    (∀ term ∈ (extendFacts start code premises bases).2, BaseFact image.read fp term) := by
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code interval
  have added := prefixFacts_sound (Range.program raw) image code start steps fp before fetched execution
  constructor
  · intro eq member
    rcases List.mem_append.mp member with old | newFact
    · exact valid eq old
    · exact added.1 eq newFact
  · intro term member
    rcases List.mem_append.mp member with old | newFact
    · exact baseValid term old
    · exact added.2 term newFact

end LeanVmSecurity.Recursion.Translation.Dsl
