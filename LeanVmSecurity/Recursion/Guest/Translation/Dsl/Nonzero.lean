/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expressions
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots

/-! Nonzero certificates use actual defined instruction equalities rather than witness-generator inversion. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A nonzero derivation contains only literal checks, checked equalities and nonzero product factors. -/
inductive NonzeroProof where
  /-- A nonzero literal is a defined value. -/
  | constant (value : E)
  /-- Transport nonzeroness through a defined checked equality. -/
  | equal (equality : EqualityProof) (proof : NonzeroProof)
  /-- Two independently nonzero operands have a nonzero product. -/
  | multiply (left right : NonzeroProof)
  /-- A nonzero product has a nonzero left factor. -/
  | left (proof : NonzeroProof)
  /-- A nonzero product has a nonzero right factor. -/
  | right (proof : NonzeroProof)
  /-- A nonzero positive power has a nonzero base. -/
  | power (proof : NonzeroProof)
  /-- A complement quotient excludes a zero challenge times an independently nonzero factor. -/
  | complement (denominator quotient challenge factor : Term)
      (multiplication relation : EqualityProof) (proof : NonzeroProof)

  /-- A checked equality between distinct literals excludes an impossible path. -/
  | absurd (target : Term) (left right : E) (proof : EqualityProof)

  /-- Every possible value of an independently bounded selector proves the same original term nonzero. -/
  | cases (selector : Term) (count : Nat) (roots : EqualityProof) (target : Term)
      (branches : Fin count → NonzeroProof)

/-- Check the exact term established nonzero by a finite derivation. -/
def NonzeroProof.check (premises : List Equation) : NonzeroProof → Option Term
  | .constant value => do
    guard (value ≠ 0)
    pure (.constant value)
  | .equal equality proof => do
    let eq ← equality.check premises
    let term ← proof.check premises
    guard (eq.right = term)
    pure eq.left
  | .multiply a b => do return .mul (← a.check premises) (← b.check premises)
  | .left proof => do
    let .mul lhs _ ← proof.check premises | none
    pure lhs
  | .right proof => do
    let .mul _ rhs ← proof.check premises | none
    pure rhs
  | .power proof => do
    let .pow base exponent ← proof.check premises | none
    guard (0 < exponent)
    pure base

  | .complement denominator quotient challenge factor multiplication relation proof => do
    let product ← multiplication.check premises
    let factors ← relation.check premises
    guard (product.left = .mul quotient denominator ∧ product.right = .add (.constant 1) challenge)
    guard (factors.left = denominator ∧ factors.right = .mul challenge factor)
    guard (proof.check premises = some factor)
    pure denominator

  | .absurd target lhs rhs proof => do
    guard (lhs ≠ rhs)
    let equation ← proof.check premises
    guard (equation.left = .constant lhs ∧ equation.right = .constant rhs)
    pure target

  | .cases selector count roots target branches => do
    let root ← roots.check premises
    guard (root.left = FiniteRoots.term selector 0 count ∧ root.right = .constant 0)
    guard ((List.finRange count).all fun i =>
      (branches i).check (premises ++ [⟨selector, .constant (ofK (gpow i.val))⟩]) == some target)
    pure target

/-- Successful nonzero checking certifies both actual definedness and inequality to zero. -/
theorem NonzeroProof.check_sound (premises : List Equation) (proof : NonzeroProof)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp) (term : Term)
    (checked : proof.check premises = some term) : ∃ value, term.eval read fp = some value ∧ value ≠ 0 := by
  induction proof generalizing premises term with
  | constant value =>
    obtain ⟨nonzero, same⟩ := guard_some checked
    cases same
    exact ⟨value, rfl, nonzero⟩
  | equal equality proof ih =>
    obtain ⟨eq, equation, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨other, established, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨same, result⟩ := guard_some tail
    cases result
    obtain ⟨x, left, right⟩ := equality.check_sound premises read fp valid eq equation
    obtain ⟨y, evaluated, nonzero⟩ := ih premises valid other established
    have identical : x = y := Option.some.inj (right.symm.trans (same ▸ evaluated))
    exact ⟨x, left, identical ▸ nonzero⟩
  | multiply left right ihLeft ihRight =>
    obtain ⟨a, leftChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, rightChecked, same⟩ := Option.bind_eq_some_iff.mp tail
    cases same
    obtain ⟨x, leftRead, leftNonzero⟩ := ihLeft premises valid a leftChecked
    obtain ⟨y, rightRead, rightNonzero⟩ := ihRight premises valid b rightChecked
    refine ⟨x * y, ?_, mul_ne_zero leftNonzero rightNonzero⟩
    simp only [Term.eval, leftRead, rightRead]
    rfl
  | left proof ih =>
    obtain ⟨product, established, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases product with
    | constant | «local» | frame | pow | load | add | limb | roots => cases tail
    | mul a b =>
      cases tail
      obtain ⟨x, evaluated, nonzero⟩ := ih premises valid (.mul term b) established
      obtain ⟨left, leftRead, rest⟩ := Option.bind_eq_some_iff.mp evaluated
      obtain ⟨right, _, product⟩ := Option.bind_eq_some_iff.mp rest
      have same : left * right = x := Option.some.inj product
      exact ⟨left, leftRead, fun zero => nonzero (by rw [← same, zero, zero_mul])⟩
  | right proof ih =>
    obtain ⟨product, established, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases product with
    | constant | «local» | frame | pow | load | add | limb | roots => cases tail
    | mul a b =>
      cases tail
      obtain ⟨x, evaluated, nonzero⟩ := ih premises valid (.mul a term) established
      obtain ⟨left, _, rest⟩ := Option.bind_eq_some_iff.mp evaluated
      obtain ⟨right, rightRead, product⟩ := Option.bind_eq_some_iff.mp rest
      have same : left * right = x := Option.some.inj product
      exact ⟨right, rightRead, fun zero => nonzero (by rw [← same, zero, mul_zero])⟩
  | power proof ih =>
    obtain ⟨powered, established, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases powered with
    | constant | «local» | frame | load | add | mul | limb | roots => cases tail
    | pow base exponent =>
      obtain ⟨positive, same⟩ := guard_some tail
      cases same
      obtain ⟨x, evaluated, nonzero⟩ := ih premises valid (.pow term exponent) established
      obtain ⟨value, read, result⟩ := Option.map_eq_some_iff.mp evaluated
      refine ⟨value, read, ?_⟩
      intro zero
      exact nonzero (result.symm.trans (by rw [zero, zero_pow (Nat.ne_of_gt positive)]))
  | complement denominator quotient challenge factor multiplication relation proof ih =>
    obtain ⟨productEquation, productChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨factorEquation, factorChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨productShape, tail⟩ := guard_some tail
    obtain ⟨factorShape, tail⟩ := guard_some tail
    obtain ⟨nonzeroChecked, same⟩ := guard_some tail
    cases same
    obtain ⟨product, productRead, complementRead⟩ := multiplication.check_sound premises read fp valid productEquation productChecked
    obtain ⟨value, denominatorRead, factorRead⟩ := relation.check_sound premises read fp valid factorEquation factorChecked
    rw [productShape.1] at productRead
    rw [productShape.2] at complementRead
    rw [factorShape.1] at denominatorRead
    rw [factorShape.2] at factorRead
    obtain ⟨nonzeroFactor, nonzeroRead, nonzero⟩ := ih premises valid factor nonzeroChecked
    refine ⟨value, denominatorRead, ?_⟩
    intro zero
    obtain ⟨c, challengeRead, factorTail⟩ := Option.bind_eq_some_iff.mp factorRead
    obtain ⟨f, fRead, multiplied⟩ := Option.bind_eq_some_iff.mp factorTail
    have sameFactor : f = nonzeroFactor := Option.some.inj (fRead.symm.trans nonzeroRead)
    have challengeZero : c = 0 := by
      have equation : c * f = 0 := (Option.some.inj multiplied).trans zero
      exact (mul_eq_zero.mp equation).resolve_right (sameFactor ▸ nonzero)
    obtain ⟨q, _, productTail⟩ := Option.bind_eq_some_iff.mp productRead
    rw [denominatorRead] at productTail
    have productEq : product = q * value := (Option.some.inj productTail).symm
    have complementEq : product = 1 + c := by
      change ((Term.constant 1).eval read fp >>= fun one => challenge.eval read fp >>= fun x => some (one + x)) = some product at complementRead
      rw [challengeRead] at complementRead
      exact (Option.some.inj complementRead).symm
    have impossible : (0 : E) = 1 := by
      simpa only [zero, mul_zero, challengeZero, add_zero] using productEq.symm.trans complementEq
    exact zero_ne_one impossible

  | absurd target lhs rhs proof =>
    obtain ⟨different, tail⟩ := guard_some checked
    obtain ⟨equation, accepted, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨shape, _⟩ := guard_some tail
    obtain ⟨value, first, second⟩ := proof.check_sound premises read fp valid equation accepted
    rw [shape.1] at first
    rw [shape.2] at second
    cases first
    exact False.elim (different (Option.some.inj second.symm))
  | cases selector count roots target branches ih =>
    obtain ⟨root, rootChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨rootShape, tail⟩ := guard_some tail
    obtain ⟨branchesChecked, same⟩ := guard_some tail
    cases same
    have rootHolds := roots.check_sound premises read fp valid root rootChecked
    have rootSame : root = (⟨FiniteRoots.term selector 0 count, .constant 0⟩ : Equation) := by
      cases root
      exact congrArg₂ Equation.mk rootShape.1 rootShape.2
    rw [rootSame] at rootHolds
    obtain ⟨chosen, less, accessed⟩ := FiniteRoots.sound selector count read fp rootHolds
    let selected : Fin count := ⟨chosen, less⟩
    have accepted := List.all_eq_true.mp branchesChecked selected (List.mem_finRange selected)
    have accepted : (branches selected).check (premises ++ [⟨selector, .constant (ofK (gpow chosen))⟩]) = some target := by
      simpa only [selected, beq_iff_eq] using accepted
    apply ih selected _ _ target accepted
    intro original member
    rcases List.mem_append.mp member with old | extra
    · exact valid original old
    · cases List.mem_singleton.mp extra
      exact ⟨ofK (gpow chosen), accessed, rfl⟩

end LeanVmSecurity.Recursion.Translation.Dsl
