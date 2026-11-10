/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Nonzero

/-! Division lowering requires both the actual multiplication constraint and a checked nonzero denominator. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Division
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Check exact quotient multiplication and independently justified nonzero denominator terms. -/
def checkTerms (premises : List Equation) (numerator denominator quotient : Term)
    (multiplication : EqualityProof) (nonzero : NonzeroProof) : Bool :=
  match multiplication.check premises, nonzero.check premises with
  | some eq, some term => decide (eq.left = .mul quotient denominator ∧ eq.right = numerator ∧ term = denominator)
  | _, _ => false

/-- Accepted division evidence yields the defined source quotient and an actually nonzero denominator. -/
theorem checkTerms_sound (premises : List Equation) (numerator denominator quotient : Term)
    (multiplication : EqualityProof) (nonzero : NonzeroProof)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (checked : checkTerms premises numerator denominator quotient multiplication nonzero = true) :
    ∃ x y, numerator.eval read fp = some x ∧ denominator.eval read fp = some y ∧ y ≠ 0 ∧
      quotient.eval read fp = some (x / y) := by
  cases hm : multiplication.check premises with
  | none => simp only [checkTerms, hm] at checked; contradiction
  | some eq =>
    cases hn : nonzero.check premises with
    | none => simp only [checkTerms, hm, hn] at checked; contradiction
    | some term =>
      simp only [checkTerms, hm, hn, decide_eq_true_eq] at checked
      obtain ⟨x, product, numeratorRead⟩ := multiplication.check_sound premises read fp valid eq hm
      rw [checked.1] at product
      obtain ⟨q, quotientRead, rest⟩ := Option.bind_eq_some_iff.mp product
      obtain ⟨y, denominatorRead, multiplied⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨actual, actualRead, nonzeroValue⟩ := nonzero.check_sound premises read fp valid term hn
      have actualDenominator : denominator.eval read fp = some actual := checked.2.2 ▸ actualRead
      have same : actual = y := Option.some.inj (actualDenominator.symm.trans denominatorRead)
      subst actual
      have equality : q * y = x := Option.some.inj multiplied
      have division : q = x / y := (eq_div_iff nonzeroValue).mpr equality
      exact ⟨x, y, checked.2.1 ▸ numeratorRead, denominatorRead, nonzeroValue, division ▸ quotientRead⟩

/-- Check a source division binding at its exact compiler destination without treating zero division as advice. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (a b : Expr)
    (destination : Compiler.FrameBinding) (multiplication : EqualityProof) (nonzero : NonzeroProof) : Option Unit := do
  guard (destination.integer = none)
  let .scalar numerator ← map.encode ast a | none
  let .scalar denominator ← map.encode ast b | none
  let .scalar quotient := destination.location.term | none
  guard (checkTerms premises numerator denominator quotient multiplication nonzero)
  pure ()

/-- Checked division executes the source let and preserves its exact scalar destination and absent integer reading. -/
theorem check_sound (ast : Ast) (map : FrameMap) (premises : List Equation) (a b : Expr)
    (destination : Compiler.FrameBinding) (multiplication : EqualityProof) (nonzero : NonzeroProof)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (line : Nat) (name : String)
    (checked : check ast map premises a b destination multiplication nonzero = some ()) :
    ∃ next, Statement ast read env (.let_ line name (.fieldDiv a b)) (.next next) ∧
      FrameMap.Represents ((name, destination) :: map) next read fp := by
  obtain ⟨integerNone, rest⟩ := guard_some checked
  obtain ⟨left, ha, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases left with
  | buffer | bufferAt | heapRun | array => cases rest
  | scalar numerator =>
    obtain ⟨right, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases right with
    | buffer | bufferAt | heapRun | array => cases rest
    | scalar denominator =>
      cases hq : destination.location.term with
      | buffer | bufferAt | heapRun | array => simp only [hq] at rest; contradiction
      | scalar quotient =>
        simp only [hq] at rest
        obtain ⟨termsChecked, _⟩ := guard_some rest
        obtain ⟨x, y, numeratorRead, denominatorRead, nonzeroValue, quotientRead⟩ :=
          checkTerms_sound premises numerator denominator quotient multiplication nonzero read fp valid termsChecked
        have leftValue := map.encode_sound ast env read fp represented a (.scalar numerator) (.scalar x) ha
          (congrArg (Option.map Value.scalar) numeratorRead)
        have rightValue := map.encode_sound ast env read fp represented b (.scalar denominator) (.scalar y) hb
          (congrArg (Option.map Value.scalar) denominatorRead)
        have located : destination.location.eval read fp = some (.scalar (x / y)) := by
          rw [← destination.location.term_sound, hq]
          exact congrArg (Option.map Value.scalar) quotientRead
        refine ⟨bind env name (.scalar (x / y)) none, .let_ (by intro es impossible; cases impossible)
          (.fieldDiv leftValue rightValue nonzeroValue), ?_⟩
        have result := represented.bind name destination (.scalar (x / y)) (destination.total_value read fp _ located)
        simpa only [integerNone] using result

end LeanVmSecurity.Recursion.Translation.Dsl.Division
