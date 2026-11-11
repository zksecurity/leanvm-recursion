/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentRange
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots

/-! Finite exponent bounds compose demanded ranges and checked bit-select products without a source assumption. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ExponentBound
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every finite exponent certificate retains actual source values and original instruction evidence. -/
inductive Evidence where
  /-- A literal generator power has its exact natural exponent. -/
  | constant (exponent : Nat)
  /-- Actual demanded complement reads establish a strict exponent range. -/
  | range (value : Term) (bound : Nat) (evidence : ExponentRange.Evidence)
  /-- An exact finite root equation supplied by a checked caller establishes the complete exponent interval. -/
  | roots (value : Term) (bound : Nat) (proof : EqualityProof)
  /-- Multiplication adds the independently bounded natural exponents. -/
  | multiply (left right : Evidence)
  /-- A natural power multiplies the independently bounded natural exponent. -/
  | power (base : Evidence) (exponent : Nat)
  /-- An actual idempotent bit selects either the unit or the stated generator power. -/
  | choice (bit : Term) (exponent : Nat) (idempotent : EqualityProof)
  /-- Checked equality transports a finite bound to its original symbolic source endpoint. -/
  | equal (proof : EqualityProof) (source : Evidence)
  /-- A proved finite counter range selects one independently checked original-value derivation. -/
  | finiteCases (counter : Term) (capacity : Nat) (value : Term) (bound : Nat)
      (domain : Evidence) (branches : Fin capacity → Evidence)

/-- Check each finite exponent operation independently and retain its exact symbolic term and strict bound. -/
def Evidence.check (premises : List Equation) : Evidence → Option (Term × Nat)
  | .constant n => some (.constant (ofK (gpow n)), n + 1)
  | .range value n evidence => do
    guard (n < 2 ^ 64 - 1)
    guard (ExponentRange.check premises value (.constant (ofK (gpow n))) evidence)
    pure (value, n)
  | .roots value bound proof => do
    guard (checkTermEq premises (FiniteRoots.term value 0 bound) (.constant 0) proof)
    pure (value, bound)
  | .multiply left right => do
    let (a, m) ← left.check premises
    let (b, n) ← right.check premises
    guard (0 < m ∧ 0 < n)
    pure (.mul a b, m + n - 1)
  | .power base exponent => do
    let (value, bound) ← base.check premises
    guard (0 < bound)
    pure (.pow value exponent, (bound - 1) * exponent + 1)
  | .choice bit n proof => do
    guard (checkTermEq premises (.mul bit bit) bit proof)
    pure (.add (.constant 1) (.mul bit (.constant (1 + ofK (gpow n)))) , n + 1)
  | .equal proof source => do
    let (value, bound) ← source.check premises
    let equation ← proof.check premises
    guard (equation.right = value)
    pure (equation.left, bound)
  | .finiteCases counter capacity value bound domain branches => do
    let (actual, upper) ← domain.check premises
    guard (actual = counter ∧ upper ≤ capacity)
    guard ((List.finRange capacity).all fun i =>
      match (branches i).check (premises ++ [⟨counter, .constant (ofK (gpow i.val))⟩]) with
      | some (term, limit) => decide (term = value ∧ limit ≤ bound)
      | none => false)
    pure (value, bound)

/-- Every accepted bound supplies an actual natural exponent and its exact source field reading. -/
theorem Evidence.check_sound (premises : List Equation) (certificate : Evidence) (term : Term) (bound : Nat)
    (accepted : certificate.check premises = some (term, bound))
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) :
    ∃ exponent, exponent < bound ∧ term.eval image.read fp = some (ofK (gpow exponent)) := by
  induction certificate generalizing premises term bound with
  | constant n => cases accepted; exact ⟨n, by omega, rfl⟩
  | range value n evidence =>
    obtain ⟨below, tail⟩ := guard_some accepted
    obtain ⟨checked, same⟩ := guard_some tail
    cases same
    obtain ⟨k, upper, accessed, upperRead, less, belowOrder⟩ :=
      ExponentRange.check_sound premises value _ evidence checked image memoryBound fp valid
    have same : n = upper := gpow_injOn below belowOrder (ofK_injective (Option.some.inj upperRead))
    exact ⟨k, same.symm ▸ less, accessed⟩
  | roots value n proof =>
    obtain ⟨checked, same⟩ := guard_some accepted
    cases same
    exact FiniteRoots.sound value n image.read fp
      (checkTermEq_sound premises _ _ proof image.read fp valid checked)
  | multiply left right ihLeft ihRight =>
    obtain ⟨⟨a, m⟩, leftChecked, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨⟨b, n⟩, rightChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨positiveM, positiveN⟩, same⟩ := guard_some tail
    cases same
    obtain ⟨i, insideI, leftRead⟩ := ihLeft premises a m leftChecked valid
    obtain ⟨j, insideJ, rightRead⟩ := ihRight premises b n rightChecked valid
    refine ⟨i + j, by omega, ?_⟩
    simp only [Term.eval, leftRead, rightRead]
    exact congrArg some (by rw [← ofK_mul]; exact congrArg ofK (pow_add g i j).symm)
  | power base n ih =>
    obtain ⟨⟨value, upper⟩, baseChecked, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨positive, same⟩ := guard_some tail
    cases same
    obtain ⟨i, inside, accessed⟩ := ih premises value upper baseChecked valid
    refine ⟨i * n, ?_, ?_⟩
    · have less : i ≤ upper - 1 := by omega
      have scaled := Nat.mul_le_mul_right n less
      omega
    · simp only [Term.eval, accessed, Option.map_some]
      have liftPower (a : K) : ofK (a ^ n) = ofK a ^ n := map_pow (algebraMap K E) a n
      exact congrArg some (by rw [← liftPower]; exact congrArg ofK (pow_mul g i n).symm)
  | choice bit n proof =>
    obtain ⟨checked, same⟩ := guard_some accepted
    cases same
    obtain ⟨b, squareRead, bitRead⟩ := checkTermEq_sound premises _ _ proof image.read fp valid checked
    have idempotent : b * b = b := by
      have evaluated : (Term.mul bit bit).eval image.read fp = some (b * b) := by
        simp only [Term.eval, bitRead]
        rfl
      exact Option.some.inj (evaluated.symm.trans squareRead)
    have expressionRead : (Term.add (.constant 1) (.mul bit (.constant (1 + ofK (gpow n))))).eval image.read fp =
        some (1 + b * (1 + ofK (gpow n))) := by
      simp only [Term.eval, bitRead]
      rfl
    have productZero : b * (b + 1) = 0 := by
      rw [mul_add, mul_one, idempotent, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp productZero with zero | plusZero
    · refine ⟨0, by omega, ?_⟩
      rw [expressionRead, zero, zero_mul, add_zero]
      exact congrArg some (map_one (algebraMap K E)).symm
    · have one : b = 1 := by
        have same := congrArg (fun x : E => x + 1) plusZero
        simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using same
      refine ⟨n, by omega, ?_⟩
      rw [expressionRead, one, one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  | equal proof source ih =>
    obtain ⟨⟨value, upper⟩, sourceChecked, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨equation, equationChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨rightSame, same⟩ := guard_some tail
    cases same
    obtain ⟨i, inside, accessed⟩ := ih premises value _ sourceChecked valid
    obtain ⟨word, leftRead, rightRead⟩ := proof.check_sound premises image.read fp valid equation equationChecked
    rw [rightSame, accessed] at rightRead
    cases rightRead
    exact ⟨i, inside, leftRead⟩
  | finiteCases counter capacity value limit domain branches ihDomain ihBranches =>
    obtain ⟨⟨actual, upper⟩, domainChecked, guarded⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨⟨domainSame, covered⟩, remaining⟩ := guard_some guarded
    change actual = counter at domainSame
    change upper ≤ capacity at covered
    obtain ⟨all, same⟩ := guard_some remaining
    change some (value, limit) = some (term, bound) at same
    cases same
    subst actual
    obtain ⟨index, inside, counterRead⟩ := ihDomain premises counter upper domainChecked valid
    let selected : Fin capacity := ⟨index, by omega⟩
    have branch := List.all_eq_true.mp all selected (List.mem_finRange selected)
    cases branchChecked : (branches selected).check
        (premises ++ [⟨counter, .constant (ofK (gpow selected.val))⟩]) with
    | none => rw [branchChecked] at branch; contradiction
    | some result =>
      rcases result with ⟨term, bound⟩
      simp only [branchChecked, decide_eq_true_eq] at branch
      obtain ⟨rfl, below⟩ := branch
      have refined : ∀ equation ∈ premises ++ [⟨counter, .constant (ofK (gpow selected.val))⟩],
          equation.Holds image.read fp := by
        intro equation member
        rcases List.mem_append.mp member with old | extra
        · exact valid equation old
        · have same := List.mem_singleton.mp extra
          subst equation
          exact ⟨ofK (gpow index), counterRead, rfl⟩
      obtain ⟨exponent, bounded, valueRead⟩ :=
        ihBranches selected _ _ bound branchChecked refined
      exact ⟨exponent, by omega, valueRead⟩

/-- The selected endpoint must have a checked strict bound no larger than the original source arm count. -/
def check (premises : List Equation) (term : Term) (bound : Nat) (certificate : Evidence) : Bool :=
  match certificate.check premises with
  | some (actual, limit) => decide (actual = term ∧ limit ≤ bound)
  | none => false

/-- Finite exponent checking preserves the original exact endpoint and supplied upper bound. -/
theorem check_sound (premises : List Equation) (term : Term) (bound : Nat) (certificate : Evidence)
    (accepted : check premises term bound certificate = true)
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) :
    ∃ exponent, exponent < bound ∧ term.eval image.read fp = some (ofK (gpow exponent)) := by
  cases checked : certificate.check premises with
  | none => simp only [check, checked] at accepted; contradiction
  | some result =>
    rcases result with ⟨actual, limit⟩
    simp only [check, checked, decide_eq_true_eq] at accepted
    obtain ⟨index, inside, accessed⟩ := certificate.check_sound premises actual limit checked image memoryBound fp valid
    exact ⟨index, Nat.lt_of_lt_of_le inside accepted.2, accepted.1 ▸ accessed⟩

end LeanVmSecurity.Recursion.Translation.Dsl.ExponentBound
