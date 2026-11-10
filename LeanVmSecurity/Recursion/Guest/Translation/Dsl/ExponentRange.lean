/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expressions
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RuntimeCalls

/-! Exponent range assertions use the verifier's memory bound and both demanded complement reads. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ExponentRange
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A range gadget demands both addresses and pins their product times the generator to the bound. -/
structure Evidence where
  /-- The complement pointer constrained by the multiplication instruction. -/
  complement : Term
  /-- A defined read through the asserted source value. -/
  leftRead : EqualityProof
  /-- A defined read through the actual complement. -/
  rightRead : EqualityProof
  /-- The exact product relation to the asserted bound. -/
  product : EqualityProof

/-- Both reads must be actual demanded addresses; an unconstrained multiplication is insufficient. -/
def check (premises : List Equation) (value bound : Term) (evidence : Evidence) : Bool :=
  definedBy premises (.load value 1) evidence.leftRead &&
    definedBy premises (.load evidence.complement 1) evidence.rightRead &&
    checkTermEq premises (.mul (.mul value evidence.complement) (.constant (ofK g))) bound evidence.product

/-- A demanded indirect read recovers an address exponent inside the identical committed image. -/
theorem read_exponent {κ : Nat} (image : MemImage κ) (small : κ < 64) (fp : K)
    (term : Term) (word : E) (accessed : (Term.load term 1).eval image.read fp = some word) :
    ∃ index : Fin (2 ^ κ), term.eval image.read fp = some (ofK (gpow index)) := by
  obtain ⟨pointer, pointerRead, rest⟩ := Option.bind_eq_some_iff.mp accessed
  have inside : IsInK pointer := by
    by_contra h
    simp only [guard, h, ↓reduceIte] at rest
    contradiction
  obtain ⟨address, rfl⟩ := (isInK_iff _).mp inside
  have actual : image.read address = some word := by
    have allowed : (guard (IsInK (ofK address)) : Option Unit) = some () := by
      simp only [guard, inside, ↓reduceIte, pure]
    rw [allowed] at rest
    change image.read (address * 1) = some word at rest
    simpa only [mul_one] using rest
  obtain ⟨index, same, _⟩ := (image.read_eq_some_iff small).mp actual
  exact ⟨index, same ▸ pointerRead⟩

/-- Two addressable factors cannot wrap around the generator order at verifier-supported memory sizes. -/
theorem check_sound (premises : List Equation) (value bound : Term) (evidence : Evidence)
    (accepted : check premises value bound evidence = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) :
    ∃ k n, value.eval image.read fp = some (ofK (gpow k)) ∧
      bound.eval image.read fp = some (ofK (gpow n)) ∧ k < n ∧ n < 2 ^ 64 - 1 := by
  simp only [check, Bool.and_eq_true] at accepted
  have small : κ < 64 := by change κ ≤ 32 at memoryBound; omega
  obtain ⟨leftWord, leftRead⟩ := definedBy_sound premises _ evidence.leftRead image.read fp valid accepted.1.1
  obtain ⟨rightWord, rightRead⟩ := definedBy_sound premises _ evidence.rightRead image.read fp valid accepted.1.2
  obtain ⟨left, leftValue⟩ := read_exponent image small fp value leftWord leftRead
  obtain ⟨right, rightValue⟩ := read_exponent image small fp evidence.complement rightWord rightRead
  obtain ⟨product, productRead, boundRead⟩ := checkTermEq_sound premises _ _ evidence.product image.read fp valid accepted.2
  have productSame : product = ofK (gpow (left.val + right.val + 1)) := by
    simp only [Term.eval, leftValue, rightValue] at productRead
    have same := Option.some.inj productRead
    rw [← ofK_mul, ← ofK_mul, ← pow_add, ← pow_succ] at same
    exact same.symm
  have limit : 2 ^ κ ≤ (2 : Nat) ^ 32 := Nat.pow_le_pow_right (by decide) memoryBound
  refine ⟨left.val, left.val + right.val + 1, leftValue, productSame ▸ boundRead, by omega, ?_⟩
  have := left.isLt
  have := right.isLt
  omega

/-- Decode the exact static or runtime assertion bound without imposing additional source guards. -/
def checkStatement (ast : Ast) (map : FrameMap) (premises : List Equation)
    (statement : Stmt) (evidence : Evidence) : Bool :=
  match statement with
  | .assertLt _ expression bound => match map.encode ast expression with
    | some (.scalar value) => match bound with
      | .const n => n < 2 ^ 64 - 1 && check premises value (.constant (ofK (gpow n))) evidence
      | .runtime expression => match map.encode ast expression with
        | some (.scalar upper) => check premises value upper evidence
        | _ => false
    | _ => false
  | _ => false

/-- Accepted range assertions reconstruct the exact source relation using only demanded addresses. -/
theorem checkStatement_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (statement : Stmt) (evidence : Evidence) (accepted : checkStatement ast map premises statement evidence = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp) (valid : ∀ eq ∈ premises, eq.Holds image.read fp) :
    Statement ast image.read env statement (.next env) := by
  cases statement <;> try cases accepted
  rename_i line expression bound
  cases encoded : map.encode ast expression with
  | none => simp only [checkStatement, encoded] at accepted; contradiction
  | some term =>
    cases term <;> try (simp only [checkStatement, encoded] at accepted; contradiction)
    rename_i value
    cases bound with
    | const upper =>
      simp only [checkStatement, encoded, Bool.and_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨k, n, evaluated, boundRead, less, belowOrder⟩ :=
        check_sound premises value _ evidence accepted.2 image memoryBound fp valid
      have same : upper = n := gpow_injOn accepted.1 belowOrder (ofK_injective (Option.some.inj boundRead))
      exact .assertLt (map.encode_sound ast env image.read fp represented expression _ _ encoded
        (congrArg (Option.map Value.scalar) evaluated)) (same ▸ less)
    | runtime expressionUpper =>
      cases encodedUpper : map.encode ast expressionUpper with
      | none => simp only [checkStatement, encoded, encodedUpper] at accepted; contradiction
      | some term =>
        cases term <;> try (simp only [checkStatement, encoded, encodedUpper] at accepted; contradiction)
        rename_i upper
        simp only [checkStatement, encoded, encodedUpper] at accepted
        obtain ⟨k, n, evaluated, boundRead, less, belowOrder⟩ :=
          check_sound premises value upper evidence accepted image memoryBound fp valid
        exact .assertLtRuntime
          (map.encode_sound ast env image.read fp represented expression _ _ encoded
            (congrArg (Option.map Value.scalar) evaluated))
          (map.encode_sound ast env image.read fp represented expressionUpper _ _ encodedUpper
            (congrArg (Option.map Value.scalar) boundRead)) less belowOrder

end LeanVmSecurity.Recursion.Translation.Dsl.ExponentRange
