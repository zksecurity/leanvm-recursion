/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Nonzero

/-! Source inequalities require checked nonzero field sums from actual instruction constraints. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Inequality
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Check the precise encoded source operands and a defined nonzero sum. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (a b : Expr)
    (proof : NonzeroProof) : Option (Term × Term) := do
  let .scalar left ← map.encode ast a | none
  let .scalar right ← map.encode ast b | none
  guard (proof.check premises = some (.add left right))
  pure (left, right)

/-- A checked nonzero sum reconstructs the actual source inequality on the identical memory image. -/
theorem check_sound (ast : Ast) (map : FrameMap) (premises : List Equation) (a b : Expr)
    (proof : NonzeroProof) (result : Term × Term) (checked : check ast map premises a b proof = some result)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (line : Nat) :
    Statement ast read env (.assertNe line a b) (.next env) := by
  obtain ⟨left, encodedLeft, tail⟩ := Option.bind_eq_some_iff.mp checked
  cases left <;> try cases tail
  rename_i left
  obtain ⟨right, encodedRight, tail⟩ := Option.bind_eq_some_iff.mp tail
  cases right <;> try cases tail
  rename_i right
  obtain ⟨nonzeroChecked, _⟩ := guard_some tail
  obtain ⟨sum, evaluated, nonzero⟩ := NonzeroProof.check_sound premises proof read fp valid (.add left right) nonzeroChecked
  obtain ⟨x, leftRead, tail⟩ := Option.bind_eq_some_iff.mp evaluated
  obtain ⟨y, rightRead, total⟩ := Option.bind_eq_some_iff.mp tail
  refine .assertNe (map.encode_sound ast env read fp represented a _ _ encodedLeft (congrArg (Option.map Value.scalar) leftRead))
    (map.encode_sound ast env read fp represented b _ _ encodedRight (congrArg (Option.map Value.scalar) rightRead)) ?_
  intro same
  have sumZero : sum = 0 := by
    rw [same, CharTwo.add_self_eq_zero] at total
    exact (Option.some.inj total).symm
  exact nonzero sumZero

end LeanVmSecurity.Recursion.Translation.Dsl.Inequality
