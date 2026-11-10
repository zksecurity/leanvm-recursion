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

/-- A successful indirect read also reads its exact scaled-pointer form, with membership inherited from that actual access. -/
theorem Term.load_scaled (read : K → Option E) (fp : K) (pointer : Term) (offset : K) (value : E)
    (accessed : (Term.load pointer offset).eval read fp = some value) :
    (Term.load (.mul pointer (.constant (ofK offset))) 1).eval read fp = some value := by
  obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp accessed
  have inside : IsInK p := by
    by_contra h
    simp only [guard, h, ↓reduceIte] at rest
    contradiction
  obtain ⟨base, rfl⟩ := (isInK_iff _).mp inside
  have hg : (guard (IsInK (ofK base)) : Option Unit) = some () := by
    simp only [guard, inside, ↓reduceIte, pure]
  rw [hg] at rest
  change read ((ofK base).limb 0 * offset) = some value at rest
  change read (base * offset) = some value at rest
  simp only [Term.eval, hp]
  change ((guard (IsInK (ofK base * ofK offset)) : Option Unit) >>= fun _ =>
    read ((ofK base * ofK offset).limb 0 * 1)) = some value
  rw [← ofK_mul]
  have productInside : IsInK (ofK (base * offset)) := (isInK_iff _).mpr ⟨_, rfl⟩
  have productGuard : (guard (IsInK (ofK (base * offset))) : Option Unit) = some () := by
    simp only [guard, productInside, ↓reduceIte, pure]
  rw [productGuard]
  change read ((ofK (base * offset)).limb 0 * 1) = some value
  change read (base * offset * 1) = some value
  simpa only [mul_one] using rest

/-- A directly checked indirect equality implies the corresponding source scaled-pointer equality. -/
def Equation.addressFacts (eq : Equation) : List Equation :=
  match eq.left with
  | .load pointer offset => [⟨.load (.mul pointer (.constant (ofK offset))) 1, eq.right⟩]
  | _ => []

/-- Every scaled-pointer equality is justified by a defined original access on the identical memory image. -/
theorem Equation.addressFacts_sound (eq : Equation) (read : K → Option E) (fp : K)
    (valid : eq.Holds read fp) : ∀ extra ∈ eq.addressFacts, extra.Holds read fp := by
  intro extra member
  cases hleft : eq.left with
  | constant | «local» | frame | add | mul | pow =>
    simp only [addressFacts, hleft] at member
    cases member
  | load pointer offset =>
    simp only [addressFacts, hleft, List.mem_singleton] at member
    subst extra
    obtain ⟨value, accessed, right⟩ := valid
    rw [hleft] at accessed
    exact ⟨value, Term.load_scaled read fp pointer offset value accessed, right⟩

/-- Preserve original premise indices and append only proved scaled-pointer consequences of actual accesses. -/
def addressClosure (premises : List Equation) : List Equation :=
  zeroSumClosure (premises ++ premises.flatMap Equation.addressFacts)

/-- Address closure retains only consequences of the established instruction relations. -/
theorem addressClosure_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) : ∀ eq ∈ addressClosure premises, eq.Holds read fp := by
  apply zeroSumClosure_sound
  intro eq member
  rcases List.mem_append.mp member with original | derived
  · exact valid eq original
  · obtain ⟨source, selected, consequence⟩ := List.mem_flatMap.mp derived
    exact source.addressFacts_sound read fp (valid source selected) eq consequence

end LeanVmSecurity.Recursion.Translation.Dsl
