/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Postconditions

/-! Loop domains retain an exact natural counter interval without changing source iteration semantics. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CounterDomain
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- General helpers admit every field counter; finite helpers require an ordered bounded interval. -/
inductive Domain where
  /-- An unrestricted recursive helper carries no natural counter bound. -/
  | all
  /-- The counter and stopping value are ordered generator powers bounded by this capacity. -/
  | finite (capacity : Nat)
  deriving Repr, BEq, DecidableEq

/-- A finite interval binds the actual counter and stopping value to their exact generator powers. -/
def Domain.Holds : Domain → K → K → Prop
  | .all, _, _ => True
  | .finite capacity, current, stop => ∃ index bound, index ≤ bound ∧ bound ≤ capacity ∧
      current = gpow index ∧ stop = gpow bound

/-- Finite source entries start at zero and prove the actual stopping value's complete finite range. -/
def check (domain : Domain) (premises : List Equation) (lo : Nat) (stop : Term)
    (evidence : List Preconditions.Evidence) : Bool :=
  match domain with
  | .all => evidence.isEmpty
  | .finite capacity => lo == 0 && Postconditions.check premises
      [⟨FiniteRoots.term stop 0 (capacity + 1), .constant 0⟩] evidence

/-- Checked entry evidence establishes the interval over the actual defined stopping value. -/
theorem sound (domain : Domain) (premises : List Equation) (lo : Nat) (stop : Term)
    (evidence : List Preconditions.Evidence) (checked : check domain premises lo stop evidence = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp bound : K)
    (valid : ∀ equation ∈ premises, equation.Holds image.read fp)
    (accessed : stop.eval image.read fp = some (ofK bound)) : domain.Holds (gpow lo) bound := by
  cases domain with
  | all => trivial
  | finite capacity =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨rfl, accepted⟩ := checked
    have facts := Postconditions.sound premises _ evidence accepted image memoryBound fp valid
    obtain ⟨index, upper, selected⟩ := FiniteRoots.sound stop (capacity + 1) image.read fp
      (facts _ (List.mem_singleton_self _))
    exact ⟨0, index, Nat.zero_le _, by omega, rfl,
      ofK_injective (Option.some.inj (accessed.symm.trans selected))⟩

end LeanVmSecurity.Recursion.Translation.Dsl.CounterDomain
