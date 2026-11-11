/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

/-! Base-field membership transports only along independently checked defined equalities. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.BaseTransport
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A transported fact retains its defined base-field source and exact target equality. -/
structure Certificate where
  /-- The independently derived base-field expression. -/
  source : Term
  /-- The expression whose membership is exported. -/
  target : Term
  /-- Membership uses only established instruction facts and field closure. -/
  membership : BaseProof
  /-- Both expressions must have the identical defined value. -/
  equality : EqualityProof

/-- Membership and equality are independently checked against their original premise tables. -/
def check (premises : List Equation) (bases : List Term) (certificate : Certificate) : Bool :=
  checkBase bases certificate.source certificate.membership &&
    checkTermEq premises certificate.source certificate.target certificate.equality

/-- Successful transport establishes the target's actual value and base-field membership. -/
theorem sound (premises : List Equation) (bases : List Term) (certificate : Certificate)
    (checked : check premises bases certificate = true) (read : K → Option E) (fp : K)
    (valid : ∀ equation ∈ premises, equation.Holds read fp)
    (memberships : ∀ term ∈ bases, BaseFact read fp term) : BaseFact read fp certificate.target := by
  simp only [check, Bool.and_eq_true] at checked
  obtain ⟨baseChecked, equalityChecked⟩ := checked
  obtain ⟨base, sourceRead⟩ := checkBase_sound bases certificate.source certificate.membership read fp memberships baseChecked
  obtain ⟨value, sameRead, targetRead⟩ := checkTermEq_sound premises certificate.source certificate.target
    certificate.equality read fp valid equalityChecked
  have same : value = ofK base := Option.some.inj (sameRead.symm.trans sourceRead)
  exact ⟨value, targetRead, same ▸ (isInK_iff _).mpr ⟨base, rfl⟩⟩

end LeanVmSecurity.Recursion.Translation.Dsl.BaseTransport
