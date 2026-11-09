/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.TableBadEvents
public import LeanVmSecurity.Protocol.Algebra.RootFamily
public import ArkLib.Interaction.Oracle.Security.WitnessRefinement

/-! Executable root tests for degree-bounded functions with erased polynomial specifications. -/

@[expose] public section
namespace LeanVmSecurity.Protocol
open LeanVmSecurity.Field OracleComp Interaction.Oracle.Security.StandardBcs
open Sumcheck.Interaction.Knowledge
open scoped ENNReal

/-- A scalar evaluator carries only an erased proof of its polynomial degree cap. -/
structure RootEvaluator (degree : ℕ) where
  /-- The computable discrepancy at a scalar. -/
  value : E → E
  /-- A polynomial specification used only in proofs. -/
  bounded : ∃ polynomial : Polynomial.degreeLE E degree,
    ∀ r, value r = polynomial.val.eval r

/-- Recover the bounded discrepancy from public generator-addressed interpolation nodes. -/
def RootEvaluator.coefficients {degree : ℕ} (data : RootEvaluator degree) : Coefficients E degree :=
  roundCoefficients (TableSumcheck.coefficientNodes degree) data.value

/-- The recovered coefficients evaluate to the exact discrepancy. -/
theorem RootEvaluator.eval_coefficients {degree : ℕ} (data : RootEvaluator degree)
    (limit : degree < 2 ^ 64 - 1) (r : E) :
    evalCoefficients data.coefficients r = data.value r := by
  obtain ⟨polynomial, evaluation⟩ := data.bounded
  exact (evalCoefficients_eq_eval _ polynomial
    (roundCoefficients_coeff _ (TableSumcheck.coefficientNodes_injective degree limit)
      data.value polynomial evaluation) r).trans (evaluation r).symm

/-- Zero recovered coefficients characterize the identically zero discrepancy. -/
theorem RootEvaluator.coefficients_zero_iff {degree : ℕ} (data : RootEvaluator degree)
    (limit : degree < 2 ^ 64 - 1) : data.coefficients = 0 ↔ ∀ r, data.value r = 0 := by
  constructor
  · intro zero r
    rw [← data.eval_coefficients limit r, zero]
    simp only [evalCoefficients, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · intro zero
    have coefficients := roundCoefficients_coeff (TableSumcheck.coefficientNodes degree)
      (TableSumcheck.coefficientNodes_injective degree limit) data.value
      (⟨0, by simp only [Polynomial.mem_degreeLE, Polynomial.degree_zero, bot_le]⟩ :
        Polynomial.degreeLE E degree)
      (by intro r; simpa only [Polynomial.eval_zero] using zero r)
    exact funext fun j => (coefficients j).trans (Polynomial.coeff_zero _)

/-- A nonzero fixed discrepancy vanishes at the sampled scalar. -/
def RootEvaluator.Bad {degree : ℕ} (data : RootEvaluator degree) (r : E) : Prop :=
  data.coefficients ≠ 0 ∧ evalCoefficients data.coefficients r = 0

/-- The scalar event is executable from its finite coefficient vector. -/
instance {degree : ℕ} (data : RootEvaluator degree) (r : E) : Decidable (data.Bad r) := by
  let image := roundCoefficientImage (TableSumcheck.coefficientNodes degree) data.value
  let coefficients : Coefficients E degree := fun j => image[j.val]
  have same : coefficients = data.coefficients :=
    funext (roundCoefficientImage_get (TableSumcheck.coefficientNodes degree) data.value)
  exact decidable_of_iff (coefficients ≠ 0 ∧ evalCoefficients coefficients r = 0)
    (by rw [same]; rfl)

/-- Transporting a degree index preserves the scalar discrepancy event. -/
theorem RootEvaluator.bad_cast {degree next : ℕ} (equal : degree = next)
    (data : RootEvaluator degree) (r : E) : (equal ▸ data).Bad r ↔ data.Bad r := by
  subst next
  rfl

/-- Every fixed discrepancy has its original degree-over-field root bound. -/
theorem RootEvaluator.bad_bound [SampleableType E] {degree : ℕ} (data : RootEvaluator degree) :
    Pr{let r ←$ᵗ E}[data.Bad r] ≤ (degree : ENNReal) / Fintype.card E := by
  refine (prEvent_mono _ _ (BadSummand [data.coefficients] 0) ?_).trans
    (prob_badSummand_singleton_le _ _)
  intro r bad
  refine ⟨_, List.mem_singleton_self _, Ne.symm bad.1, ?_⟩
  simpa only [evalCoefficients, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using bad.2.symm

/-- Scalar discrepancy schemas preserve the finite coefficient data and its exact root bound. -/
def rootEvaluatorSchema [SampleableType E] (degree : ℕ) : BadSchema E where
  Input := RootEvaluator degree
  equality := inferInstance
  isQuery := false
  MaskLE small large := small.coefficients = large.coefficients
  Bad := RootEvaluator.Bad
  check data r := decide (data.Bad r)
  check_iff _ _ := decide_eq_true_iff
  monotone _ _ same _ bad := by simpa only [RootEvaluator.Bad, same] using bad
  error := Erased.mk ((degree : ENNReal) / Fintype.card E)
  bad_bound data _ := by simpa only [Erased.out_mk] using data.bad_bound

/-- Subtract two computable bounded scalar functions at the same public degree cap. -/
def RootEvaluator.sub {degree : ℕ} (left right : RootEvaluator degree) : RootEvaluator degree where
  value r := left.value r - right.value r
  bounded := by
    obtain ⟨p, hp⟩ := left.bounded
    obtain ⟨q, hq⟩ := right.bounded
    refine ⟨⟨p.val - q.val, Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_sub_le _ _ |>.trans
        (max_le (Polynomial.mem_degreeLE.mp p.property) (Polynomial.mem_degreeLE.mp q.property)))⟩, ?_⟩
    intro r
    exact (congrArg₂ (· - ·) (hp r) (hq r)).trans (Polynomial.eval_sub _ _ _).symm

/-- A simultaneous family of scalar discrepancies has one maximum-degree root cost. -/
def rootFamilySchema [SampleableType E] (degree : ℕ) : BadSchema E where
  Input := List (Coefficients E degree)
  equality := inferInstance
  isQuery := false
  MaskLE small large := small = large
  Bad := BadRootFamily
  check data r := decide (BadRootFamily data r)
  check_iff _ _ := decide_eq_true_iff
  monotone _ _ same _ bad := same ▸ bad
  error := Erased.mk ((degree : ENNReal) / Fintype.card E)
  bad_bound data _ := by simpa only [Erased.out_mk] using prob_badRootFamily_le data

end LeanVmSecurity.Protocol
