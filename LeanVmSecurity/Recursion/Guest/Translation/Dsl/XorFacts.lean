/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ZeroSums

/-! An executed XOR fixes each original operand from the exact result and the other operand. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Each XOR relation preserves both original operand reads when solved in either direction. -/
def Equation.xorFacts (equation : Equation) : List Equation :=
  match equation.left with
  | .add left right => [⟨left, .add equation.right right⟩, ⟨right, .add equation.right left⟩]
  | _ => []

/-- Solving an XOR relation uses only its already defined original operands and result. -/
theorem Equation.xorFacts_sound (equation : Equation) (read : K → Option E) (fp : K)
    (valid : equation.Holds read fp) : ∀ extra ∈ equation.xorFacts, extra.Holds read fp := by
  intro extra member
  cases selected : equation.left with
  | constant | «local» | frame | mul | pow | load =>
    simp only [xorFacts, selected] at member
    cases member
  | add left right =>
    obtain ⟨value, leftRead, resultRead⟩ := valid
    rw [selected] at leftRead
    obtain ⟨a, aRead, tail⟩ := Option.bind_eq_some_iff.mp leftRead
    obtain ⟨b, bRead, result⟩ := Option.bind_eq_some_iff.mp tail
    have sum : a + b = value := Option.some.inj result
    simp only [xorFacts, selected, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · refine ⟨a, aRead, ?_⟩
      change (equation.right.eval read fp >>= fun x => right.eval read fp >>= fun y => some (x + y)) = some a
      rw [resultRead, bRead]
      have cancel : value + b = a := by rw [← sum, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact congrArg some cancel
    · refine ⟨b, bRead, ?_⟩
      change (equation.right.eval read fp >>= fun x => left.eval read fp >>= fun y => some (x + y)) = some b
      rw [resultRead, aRead]
      have cancel : value + a = b := by rw [← sum, add_comm a b, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact congrArg some cancel

/-- Original premise indices stay fixed while exact inverse XOR consequences are appended once. -/
def xorClosure (premises : List Equation) : List Equation :=
  appendEquations premises (premises.flatMap Equation.xorFacts)

/-- Every inverse XOR consequence follows from an actual established instruction relation on the same image. -/
theorem xorClosure_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ equation ∈ premises, equation.Holds read fp) :
    ∀ equation ∈ xorClosure premises, equation.Holds read fp := by
  intro equation member
  rcases appendEquations_mem premises _ equation member with original | derived
  · exact valid equation original
  · obtain ⟨source, selected, consequence⟩ := List.mem_flatMap.mp derived
    exact source.xorFacts_sound read fp (valid source selected) equation consequence

end LeanVmSecurity.Recursion.Translation.Dsl
