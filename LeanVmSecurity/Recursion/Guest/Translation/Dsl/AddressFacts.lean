/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ZeroSums

/-! Readable indirect accesses justify the exact scaled-pointer form used by source heap indexing. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A directly checked indirect equality implies the corresponding source scaled-pointer equality. -/
def Equation.addressFacts (eq : Equation) : List Equation :=
  match eq.left with
  | .load pointer offset => if offset = 1 then [] else [⟨.load (.mul pointer (.constant (ofK offset))) 1, eq.right⟩]
  | _ => []

/-- Every scaled-pointer equality is justified by a defined original access on the identical memory image. -/
theorem Equation.addressFacts_sound (eq : Equation) (read : K → Option E) (fp : K)
    (valid : eq.Holds read fp) : ∀ extra ∈ eq.addressFacts, extra.Holds read fp := by
  intro extra member
  cases hleft : eq.left with
  | constant | «local» | frame | add | mul | pow | limb | roots =>
    simp only [addressFacts, hleft] at member
    cases member
  | load pointer offset =>
    simp only [addressFacts, hleft] at member
    split at member
    · cases member
    · have member := List.mem_singleton.mp member
      subst extra
      obtain ⟨value, accessed, right⟩ := valid
      rw [hleft] at accessed
      exact ⟨value, Term.load_scaled read fp pointer offset value accessed, right⟩

/-- Preserve original premise indices and append only proved scaled-pointer consequences of actual accesses. -/
def addressClosure (premises : List Equation) : List Equation :=
  zeroSumClosure (appendEquations premises (premises.flatMap Equation.addressFacts))

/-- Address closure retains only consequences of the established instruction relations. -/
theorem addressClosure_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) : ∀ eq ∈ addressClosure premises, eq.Holds read fp := by
  apply zeroSumClosure_sound
  intro eq member
  rcases appendEquations_mem _ _ eq member with original | derived
  · exact valid eq original
  · obtain ⟨source, selected, consequence⟩ := List.mem_flatMap.mp derived
    exact source.addressFacts_sound read fp (valid source selected) eq consequence

end LeanVmSecurity.Recursion.Translation.Dsl
