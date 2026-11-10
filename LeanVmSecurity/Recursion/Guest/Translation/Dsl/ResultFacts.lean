/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Abi

/-! Successful ABI result decoding establishes the defined scalar reads consumed by later source bindings. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every returned scalar supplies its exact defined read; unused buffer contents supply no facts. -/
def resultFacts : List ValueTerm → List Equation
  | [] => []
  | .scalar term :: rest => ⟨term, term⟩ :: resultFacts rest
  | _ :: rest => resultFacts rest

/-- ABI result facts follow from the successful return tuple without assuming any buffer cell is readable. -/
theorem resultFacts_sound (read : K → Option E) (fp : K) (terms : List ValueTerm) (values : List Value)
    (tuple : valueTuple read fp terms = some values) :
    ∀ eq ∈ resultFacts terms, eq.Holds read fp := by
  induction terms generalizing values with
  | nil => intro eq member; cases member
  | cons term rest ih =>
    simp only [valueTuple, List.mapM_cons] at tuple
    obtain ⟨value, accessed, tail⟩ := Option.bind_eq_some_iff.mp tuple
    obtain ⟨remaining, returned, _⟩ := Option.bind_eq_some_iff.mp tail
    have established := ih remaining returned
    cases term with
    | scalar scalar =>
      obtain ⟨x, actual, _⟩ := Option.map_eq_some_iff.mp accessed
      intro eq member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨x, actual, actual⟩
      · exact established eq member
    | buffer | bufferAt | heapRun | array => exact established

end LeanVmSecurity.Recursion.Translation.Dsl
