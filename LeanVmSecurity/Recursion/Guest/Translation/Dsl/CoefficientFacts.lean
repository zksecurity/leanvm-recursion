/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressFacts

/-! Canonicality closure distributes exact polynomial-basis coefficients over established additive relations. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CoefficientFacts
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Multiplication coefficients follow the exact reduction by the deployed cubic modulus. -/
def multiply (a b : Fin 3 → Term) : Fin 3 → Term
  | 0 => .add (.add (.mul (a 0) (b 0)) (.mul (a 1) (b 2))) (.mul (a 2) (b 1))
  | 1 => .add (.add (.add (.add (.mul (a 0) (b 1)) (.mul (a 1) (b 0)))
      (.mul (a 1) (b 2))) (.mul (a 2) (b 1))) (.mul (a 2) (b 2))
  | 2 => .add (.add (.add (.mul (a 0) (b 2)) (.mul (a 1) (b 1)))
      (.mul (a 2) (b 0))) (.mul (a 2) (b 2))

/-- Every multiplication coefficient uses only the original operands' actual defined values. -/
theorem multiply_sound (a b : Fin 3 → Term) (x z : E) (read : K → Option E) (fp : K)
    (left : ∀ i, (a i).eval read fp = some (ofK (x.limb i)))
    (right : ∀ i, (b i).eval read fp = some (ofK (z.limb i))) (i : Fin 3) :
    (multiply a b i).eval read fp = some (ofK ((x * z).limb i)) := by
  have product := mul_limbs (x.limb 0) (x.limb 1) (x.limb 2) (z.limb 0) (z.limb 1) (z.limb 2)
  rw [ofLimbs_limb, ofLimbs_limb] at product
  rw [product]
  fin_cases i
  · change _ = some (ofK (x.limb 0 * z.limb 0 + x.limb 1 * z.limb 2 + x.limb 2 * z.limb 1))
    simp only [multiply, Term.eval, left, right, ofK_add, ofK_mul]
    rfl
  · change _ = some (ofK (x.limb 0 * z.limb 1 + x.limb 1 * z.limb 0 + x.limb 1 * z.limb 2 + x.limb 2 * z.limb 1 + x.limb 2 * z.limb 2))
    simp only [multiply, Term.eval, left, right, ofK_add, ofK_mul]
    rfl
  · change _ = some (ofK (x.limb 0 * z.limb 2 + x.limb 1 * z.limb 1 + x.limb 2 * z.limb 0 + x.limb 2 * z.limb 2))
    simp only [multiply, Term.eval, left, right, ofK_add, ofK_mul]
    rfl

/-- Addition and multiplication expand coefficient-wise while memory operands retain exact coefficient projections. -/
def project (index : Fin 3) : Term → Term
  | .constant value => .constant (ofK (value.limb index))
  | .add left right => .add (project index left) (project index right)
  | .mul left right => multiply (fun i => project i left) (fun i => project i right) index
  | term => .limb term index

/-- A projected term evaluates to the exact selected coefficient of its original defined value. -/
theorem project_sound (index : Fin 3) (term : Term) (read : K → Option E) (fp : K)
    (value : E) (accessed : term.eval read fp = some value) :
    (project index term).eval read fp = some (ofK (value.limb index)) := by
  induction term generalizing value index with
  | constant x => cases accessed; rfl
  | «local» | frame | pow | load | limb | roots => exact congrArg (Option.map (fun x => ofK (x.limb index))) accessed
  | add left right ihLeft ihRight =>
    obtain ⟨a, first, tail⟩ := Option.bind_eq_some_iff.mp accessed
    obtain ⟨b, second, same⟩ := Option.bind_eq_some_iff.mp tail
    cases same
    simp only [project, Term.eval, ihLeft index a first, ihRight index b second, limb_add, ofK_add]
    rfl
  | mul left right ihLeft ihRight =>
    obtain ⟨a, first, tail⟩ := Option.bind_eq_some_iff.mp accessed
    obtain ⟨b, second, same⟩ := Option.bind_eq_some_iff.mp tail
    cases same
    exact multiply_sound _ _ a b read fp (fun i => ihLeft i a first) (fun i => ihRight i b second) index

/-- Exact additive and multiplicative instruction relations supply their three coefficient equations. -/
def algebraic (equation : Equation) : Bool :=
  match equation.left, equation.right with
  | .add .., _ | _, .add .. | .mul .., _ | _, .mul .. => true
  | _, _ => false

/-- Preserve all premise indices while appending exact coefficient consequences once. -/
def facts (premises : List Equation) : List Equation :=
  appendEquations premises ((premises.filter algebraic).flatMap fun eq =>
    (List.finRange 3).map fun i => ⟨project i eq.left, project i eq.right⟩)

/-- Every distributed equation follows from an established original equality on the same image. -/
theorem sound (premises : List Equation) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) : ∀ eq ∈ facts premises, eq.Holds read fp := by
  intro eq member
  rcases appendEquations_mem premises _ eq member with old | derived
  · exact valid eq old
  · obtain ⟨original, selected, member⟩ := List.mem_flatMap.mp derived
    obtain ⟨i, _, same⟩ := List.mem_map.mp member
    subst eq
    obtain ⟨value, left, right⟩ := valid original (List.mem_of_mem_filter selected)
    exact ⟨ofK (value.limb i), project_sound i _ read fp value left, project_sound i _ read fp value right⟩

end LeanVmSecurity.Recursion.Translation.Dsl.CoefficientFacts
