/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameCheck
public import LeanVmSecurity.Recursion.Guest.Layout

/-! Saved reader pointers are demanded VM cells even when their pointed-to source regions are empty. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ReaderBindings
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every scalar pointer cell read unconditionally by the deployed reader. -/
def offsets : List Nat := [GuestLayout.xmssTableOffset, GuestLayout.sphincsTableOffset,
  GuestLayout.coverageOffset, GuestLayout.daDigestsOffset, GuestLayout.childPiOffset,
  GuestLayout.childFreshOffset, GuestLayout.childCarriedOffset, GuestLayout.deferredOffset]

/-- Each saved pointer has independent definedness evidence from the checked execution trace. -/
def check (premises : List Equation) : List Nat → List EqualityProof → Bool
  | [], [] => true
  | offset :: rest, proof :: remaining =>
    definedBy premises (.local (gpow offset)) proof && check premises rest remaining
  | _, _ => false

/-- Accepted evidence supplies the actual saved pointer value without imposing any property on that value. -/
theorem check_sound (premises : List Equation) (locations : List Nat) (proofs : List EqualityProof)
    (checked : check premises locations proofs = true) (read : K → Option E)
    (valid : ∀ equation ∈ premises, equation.Holds read 1) :
    ∀ offset ∈ locations, ∃ value, read (gpow offset) = some value := by
  induction locations generalizing proofs with
  | nil => intro offset member; cases member
  | cons offset rest ih =>
    cases proofs with
    | nil => cases checked
    | cons proof remaining =>
      have parts := Bool.and_eq_true.mp checked
      intro selected member
      rcases List.mem_cons.mp member with rfl | later
      · obtain ⟨value, accessed⟩ := definedBy_sound premises _ proof read 1 valid parts.1
        exact ⟨value, by simpa only [Term.eval, one_mul] using accessed⟩
      · exact ih remaining parts.2 selected later

end LeanVmSecurity.Recursion.Translation.Dsl.ReaderBindings
