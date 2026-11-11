/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Division

/-! Source argument certificates retain the original expression and justify strict field division from executed constraints. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- An argument either has a direct symbolic encoding or a checked quotient with an actually nonzero denominator. -/
inductive ArgumentEvidence where
  /-- The existing exact scalar or buffer encoding preserves the original source expression. -/
  | encoded
  /-- A quotient is bound to its actual instruction term with independent nonzero evidence. -/
  | division (quotient : Term) (multiplication : EqualityProof) (nonzero : NonzeroProof)
  /-- Addition preserves both original operand expressions and their checked evaluations. -/
  | add (left right : ArgumentEvidence)
  /-- Multiplication preserves both original operand expressions and their checked evaluations. -/
  | mul (left right : ArgumentEvidence)
  /-- A heap read retains both recursively checked pointer operands and its actual accessed cell. -/
  | heapIndex (base index : ArgumentEvidence)

/-- Decode the exact symbolic value consumed by a source argument without accepting zero-over-zero advice. -/
def ArgumentEvidence.check (ast : Ast) (map : FrameMap) (premises : List Equation)
    (expression : Expr) : ArgumentEvidence → Option ValueTerm
  | .encoded => map.encode ast expression
  | .division quotient multiplication nonzero => do
    let .fieldDiv a b := expression | none
    let .scalar numerator ← map.encode ast a | none
    let .scalar denominator ← map.encode ast b | none
    guard (Division.checkTerms premises numerator denominator quotient multiplication nonzero)
    pure (.scalar quotient)

  | .add left right => do
    let .add a b := expression | none
    let .scalar lhs ← left.check ast map premises a | none
    let .scalar rhs ← right.check ast map premises b | none
    pure (.scalar (.add lhs rhs))
  | .mul left right => do
    let .mul a b := expression | none
    let .scalar lhs ← left.check ast map premises a | none
    let .scalar rhs ← right.check ast map premises b | none
    pure (.scalar (.mul lhs rhs))
  | .heapIndex base index => do
    let .index a i := expression | none
    let .scalar pointer ← base.check ast map premises a | none
    let .scalar offset ← index.check ast map premises i | none
    pure (.scalar (.load (.mul pointer offset) 1))

/-- Accepted argument encoding reconstructs the original source evaluation at its exact value. -/
theorem ArgumentEvidence.check_sound (ast : Ast) (map : FrameMap) (premises : List Equation)
    (expression : Expr) (evidence : ArgumentEvidence) (term : ValueTerm)
    (checked : evidence.check ast map premises expression = some term)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (value : Value)
    (evaluated : term.eval read fp = some value) : Eval ast read env expression value := by
  induction evidence generalizing expression term value with
  | encoded => exact map.encode_sound ast env read fp represented expression term value (by simpa only [ArgumentEvidence.check] using checked) evaluated
  | division quotient multiplication nonzero =>
    cases expression <;> try cases checked
    rename_i a b
    obtain ⟨left, ha, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases left <;> try cases tail
    rename_i numerator
    obtain ⟨right, hb, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases right <;> try cases tail
    rename_i denominator
    obtain ⟨divisionChecked, same⟩ := guard_some tail
    cases same
    obtain ⟨x, y, hx, hy, nonzeroValue, hq⟩ := Division.checkTerms_sound premises numerator denominator quotient
      multiplication nonzero read fp valid divisionChecked
    have valueEq := (congrArg (Option.map Value.scalar) hq).symm.trans evaluated
    cases valueEq
    exact .fieldDiv
      (map.encode_sound ast env read fp represented a _ _ ha (congrArg (Option.map Value.scalar) hx))
      (map.encode_sound ast env read fp represented b _ _ hb (congrArg (Option.map Value.scalar) hy)) nonzeroValue
  | add left right leftIH rightIH =>
    cases expression <;> try cases checked
    rename_i a b
    simp only [ArgumentEvidence.check] at checked
    obtain ⟨lhs, lhsChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases lhs <;> try cases tail
    rename_i lhs
    obtain ⟨rhs, rhsChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases rhs <;> try cases tail
    rename_i rhs
    obtain ⟨z, access, rfl⟩ := Option.map_eq_some_iff.mp evaluated
    obtain ⟨x, leftRead, tail⟩ := Option.bind_eq_some_iff.mp access
    obtain ⟨y, rightRead, result⟩ := Option.bind_eq_some_iff.mp tail
    cases result
    exact .add (leftIH a (.scalar lhs) lhsChecked (.scalar x) (congrArg (Option.map Value.scalar) leftRead))
      (rightIH b (.scalar rhs) rhsChecked (.scalar y) (congrArg (Option.map Value.scalar) rightRead))
  | mul left right leftIH rightIH =>
    cases expression <;> try cases checked
    rename_i a b
    simp only [ArgumentEvidence.check] at checked
    obtain ⟨lhs, lhsChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    cases lhs <;> try cases tail
    rename_i lhs
    obtain ⟨rhs, rhsChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases rhs <;> try cases tail
    rename_i rhs
    obtain ⟨z, access, rfl⟩ := Option.map_eq_some_iff.mp evaluated
    obtain ⟨x, leftRead, tail⟩ := Option.bind_eq_some_iff.mp access
    obtain ⟨y, rightRead, result⟩ := Option.bind_eq_some_iff.mp tail
    cases result
    exact .mul (leftIH a (.scalar lhs) lhsChecked (.scalar x) (congrArg (Option.map Value.scalar) leftRead))
      (rightIH b (.scalar rhs) rhsChecked (.scalar y) (congrArg (Option.map Value.scalar) rightRead))
  | heapIndex base index baseIH indexIH =>
    cases expression <;> try cases checked
    rename_i a i
    cases baseChecked : base.check ast map premises a with
    | none => simp only [ArgumentEvidence.check, baseChecked] at checked; contradiction
    | some baseTerm =>
      cases baseTerm <;> try (simp only [ArgumentEvidence.check, baseChecked] at checked; contradiction)
      rename_i pointer
      cases indexChecked : index.check ast map premises i with
      | none => simp only [ArgumentEvidence.check, baseChecked, indexChecked] at checked; contradiction
      | some indexTerm =>
        cases indexTerm <;> try (simp only [ArgumentEvidence.check, baseChecked, indexChecked] at checked; contradiction)
        rename_i offset
        simp only [ArgumentEvidence.check, baseChecked, indexChecked] at checked
        cases checked
        obtain ⟨x, accessed, rfl⟩ := Option.map_eq_some_iff.mp evaluated
        obtain ⟨product, productRead, tail⟩ := Option.bind_eq_some_iff.mp accessed
        obtain ⟨inside, cell⟩ := guard_some tail
        obtain ⟨p, pointerRead, tail⟩ := Option.bind_eq_some_iff.mp productRead
        obtain ⟨k, offsetRead, same⟩ := Option.bind_eq_some_iff.mp tail
        cases same
        apply Eval.heapIndex (baseIH a (.scalar pointer) baseChecked (.scalar p)
          (congrArg (Option.map Value.scalar) pointerRead))
          (indexIH i (.scalar offset) indexChecked (.scalar k)
            (congrArg (Option.map Value.scalar) offsetRead)) inside
        simpa only [mul_one] using cell

/-- Checked scalar expressions cannot be list-allocation syntax. -/
theorem ArgumentEvidence.check_notList (ast : Ast) (map : FrameMap) (premises : List Equation)
    (expression : Expr) (evidence : ArgumentEvidence) (term : ValueTerm)
    (checked : evidence.check ast map premises expression = some term) :
    ∀ values, expression ≠ .listLit values := by
  intro values same
  subst expression
  cases evidence <;> cases checked

end LeanVmSecurity.Recursion.Translation.Dsl
