/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Constraints
public import Std.Data.HashSet.Basic

/-! Zero-result instruction additions establish equality of their two actually read operands. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- New consequences retain source order while each exact endpoint pair is inserted at most once. -/
def freshEquations (seen : Std.HashSet (Term × Term)) : List Equation → List Equation
  | [] => []
  | eq :: rest =>
    let key := (eq.left, eq.right)
    if seen.contains key then freshEquations seen rest
    else eq :: freshEquations (seen.insert key) rest

/-- Hash lookup can omit a candidate but cannot introduce any equation absent from the supplied consequences. -/
theorem freshEquations_mem (seen : Std.HashSet (Term × Term)) (extra : List Equation) (eq : Equation)
    (member : eq ∈ freshEquations seen extra) : eq ∈ extra := by
  induction extra generalizing seen with
  | nil => cases member
  | cons head rest ih =>
    simp only [freshEquations] at member
    split at member
    · exact List.mem_cons_of_mem head (ih _ member)
    · rcases List.mem_cons.mp member with same | tail
      · exact List.mem_cons.mpr (.inl same)
      · exact List.mem_cons_of_mem head (ih _ tail)

/-- Original premise indices remain fixed and only unseen derived endpoint pairs are appended. -/
def appendEquations (premises extra : List Equation) : List Equation :=
  premises ++ freshEquations (premises.foldl (fun seen eq => seen.insert (eq.left, eq.right)) {}) extra

/-- Every retained equation is either an original premise or one of the supplied derived consequences. -/
theorem appendEquations_mem (premises extra : List Equation) (eq : Equation)
    (member : eq ∈ appendEquations premises extra) : eq ∈ premises ∨ eq ∈ extra := by
  rcases List.mem_append.mp member with old | fresh
  · exact .inl old
  · exact .inr (freshEquations_mem _ extra eq fresh)

/-- Identify an explicitly established zero term without relying on a source assertion or witness generator. -/
def zeroTerm (premises : List Equation) (term : Term) : Bool :=
  premises.any fun eq => decide ((eq.left = term ∧ eq.right = .constant 0) ∨
    (eq.right = term ∧ eq.left = .constant 0))

/-- An explicitly established zero has a defined value in the exact current frame. -/
theorem zeroTerm_sound (premises : List Equation) (term : Term) (checked : zeroTerm premises term = true)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    term.eval read fp = some 0 := by
  obtain ⟨eq, member, checked⟩ := List.any_eq_true.mp checked
  have selected := of_decide_eq_true checked
  obtain ⟨x, hx, hy⟩ := valid eq member
  rcases selected with ⟨rfl, right⟩ | ⟨rfl, left⟩
  · rw [right] at hy
    cases hy
    exact hx
  · rw [left] at hx
    cases hx
    exact hy

/-- Equality of defined operands follows from their executed characteristic-two sum being zero. -/
theorem sumZero_sound (read : K → Option E) (fp : K) (left right : Term)
    (checked : (Term.add left right).eval read fp = some 0) :
    (Equation.mk left right).Holds read fp := by
  obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨y, hy, same⟩ := Option.bind_eq_some_iff.mp rest
  have equal : x = y := CharTwo.add_eq_zero.mp (Option.some.inj same)
  exact ⟨x, hx, equal ▸ hy⟩

/-- Extract a pair equality only when the original sum's result is explicitly pinned to zero. -/
def Equation.zeroSumFacts (premises : List Equation) (eq : Equation) : List Equation :=
  match eq.left, eq.right with
  | .add a b, result => if zeroTerm premises result then [⟨a, b⟩] else []
  | result, .add a b => if zeroTerm premises result then [⟨a, b⟩] else []
  | _, _ => []

/-- Each extracted pair equality retains definedness of both operands from the actual sum instruction. -/
theorem Equation.zeroSumFacts_sound (premises : List Equation) (eq : Equation)
    (read : K → Option E) (fp : K) (valid : ∀ original ∈ premises, original.Holds read fp)
    (established : eq.Holds read fp) : ∀ extra ∈ eq.zeroSumFacts premises, extra.Holds read fp := by
  intro extra member
  unfold zeroSumFacts at member
  split at member
  · rename_i a b left
    split at member
    · rename_i checked
      have same : extra = ⟨a, b⟩ := List.mem_singleton.mp member
      subst extra
      obtain ⟨x, hx, hy⟩ := established
      have zero := zeroTerm_sound premises eq.right checked read fp valid
      have value : x = 0 := Option.some.inj (hy.symm.trans zero)
      subst x
      exact sumZero_sound read fp a b (left ▸ hx)
    · cases member
  · rename_i a b right noLeftAdd
    split at member
    · rename_i checked
      have same : extra = ⟨a, b⟩ := List.mem_singleton.mp member
      subst extra
      obtain ⟨x, hx, hy⟩ := established
      have zero := zeroTerm_sound premises eq.left checked read fp valid
      have value : x = 0 := Option.some.inj (hx.symm.trans zero)
      subst x
      exact sumZero_sound read fp a b (right ▸ hy)
    · cases member
  · cases member

/-- An untrusted lookup filters possible zero-result additions before the complete original zero check. -/
def zeroSumCandidates (premises : List Equation) : List Equation :=
  let zeros : Std.HashSet Term := premises.foldl (fun seen equation =>
    let seen := if equation.right == .constant 0 then seen.insert equation.left else seen
    if equation.left == .constant 0 then seen.insert equation.right else seen) {}
  premises.filter fun equation => match equation.left, equation.right with
    | .add .., result => zeros.contains result
    | result, .add .. => zeros.contains result
    | _, _ => false

/-- Preserve every original premise index and append checked consequences of zero-result additions. -/
def zeroSumClosure (premises : List Equation) : List Equation :=
  appendEquations premises ((zeroSumCandidates premises).flatMap (Equation.zeroSumFacts premises))

/-- Zero-result closure retains only consequences of the executed instruction equations. -/
theorem zeroSumClosure_sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    ∀ eq ∈ zeroSumClosure premises, eq.Holds read fp := by
  intro eq member
  rcases appendEquations_mem _ _ eq member with original | derived
  · exact valid eq original
  · obtain ⟨source, selected, consequence⟩ := List.mem_flatMap.mp derived
    exact source.zeroSumFacts_sound premises read fp valid (valid source (List.mem_of_mem_filter selected)) eq consequence

end LeanVmSecurity.Recursion.Translation.Dsl
