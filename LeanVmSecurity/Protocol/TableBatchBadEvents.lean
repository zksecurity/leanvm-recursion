/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.TableBadEvents

/-! Executable discrepancy coefficients for the table sumcheck's xi batch. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Protocol.TableSumcheck
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open Interaction Interaction.Oracle Interaction.Oracle.Security OracleComp
open Sumcheck.Interaction.Knowledge
open scoped ENNReal

/-- Runtime evaluation of the xi discrepancy uses the fixed candidate and the actual bus debts. -/
def xiValue {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) (ξ : E) : E :=
  (∑ i : Fin (2 ^ l.maxHeight), summandValue l o ξ q
    (List.ofFn (fun k : Fin l.maxHeight => bit i.val k.val)).reverse) - target o ξ

/-- Recover all xi coefficients at the fixed public degree bound. -/
def xiCoefficients {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog) :
    Coefficients E (constraintCount + 2) :=
  roundCoefficients (coefficientNodes (constraintCount + 2)) (xiValue l o q)

/-- Runtime xi coefficients are exactly those of the bounded debt polynomial. -/
theorem xiCoefficients_coeff {prog : Program} (l : Layout) (o : Bus.Output) (q : Stack prog)
    (j : Fin (constraintCount + 3)) : xiCoefficients l o q j = (debtPolynomial l o q).coeff j.val :=
  roundCoefficients_coeff (coefficientNodes (constraintCount + 2))
    (coefficientNodes_injective _ (by rw [constraintCount_code]; decide)) _
    ⟨debtPolynomial l o q, Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_of_natDegree_le (debtPolynomial_degree l o q))⟩
    (fun ξ => (debtPolynomial_eval l o ξ q).symm) j

/-- A decoded candidate's nonzero debt polynomial vanishes at the sampled xi. -/
def BadTableXi {prog : Program} (l : Layout) (o : Bus.Output) (candidates : List (Stack prog)) (ξ : E) : Prop :=
  BadSummand (candidates.map (xiCoefficients l o)) 0 ξ

/-- The xi checker enumerates precisely the fixed candidate debt polynomials. -/
def checkBadTableXi {prog : Program} (l : Layout) (o : Bus.Output) (candidates : List (Stack prog)) (ξ : E) : Bool :=
  checkBadSummand (candidates.map (xiCoefficients l o)) 0 ξ

/-- The executable xi checker decides the nonzero-debt root event. -/
theorem checkBadTableXi_iff {prog : Program} (l : Layout) (o : Bus.Output) (candidates : List (Stack prog)) (ξ : E) :
    checkBadTableXi l o candidates ξ = true ↔ BadTableXi l o candidates ξ := checkBadSummand_iff _ _ ξ

/-- Hiding committed columns only removes candidates from the xi event. -/
theorem BadTableXi.mono {prog : Program} (l : Layout) (o : Bus.Output)
    {small large : List (Stack prog)} (subset : small ⊆ large) {ξ : E}
    (bad : BadTableXi l o small ξ) : BadTableXi l o large ξ :=
  BadSummand.mono (List.map_subset _ subset) bad

/-- Zero fill preserves the full-word xi degree and list-size bound. -/
theorem prob_badTableXi_le {prog : Program} (l : Layout) (o : Bus.Output)
    (masked completed : List (Stack prog)) (subset : masked ⊆ completed) :
    Pr{let ξ ←$ᵗ E}[BadTableXi l o masked ξ] ≤
      (completed.length : ENNReal) * overE (constraintCount + 2) := by
  change Pr{let ξ ←$ᵗ E}[BadSummand _ _ ξ] ≤ _
  simpa only [List.length_map, overE] using
    prob_badSummand_le (masked.map (xiCoefficients l o)) (completed.map (xiCoefficients l o))
      (List.map_subset _ subset) 0

/-- A retained xi escape lies in the explicit candidate-list debt-polynomial root event. -/
theorem xi_escape_subset_badTableXi {prog : Program} (l : Layout) (o : Bus.Output) (q₀ : Stack prog)
    (candidates : List (Stack prog)) (member : q₀ ∈ candidates) (ξ : E)
    (escape : RoundExtractor.badChallenge (extractor l o q₀) ξ) : BadTableXi l o candidates ξ := by
  change ∃ q, ¬ (q = q₀ ∧ Bus.Terminal l o q) ∧ q = q₀ ∧
    Retained.input (roundsLabels l o ξ l.maxHeight [] (target o ξ) o.active) q at escape
  obtain ⟨q, wrong, same, good⟩ := escape
  subst q
  rw [roundsLabels_input_eq] at good
  obtain ⟨active, side, scalar⟩ := good
  have nonzero : debtPolynomial l o q₀ ≠ 0 := by
    intro zero
    obtain ⟨riders, debts⟩ := (debtValues_zero_iff l o q₀).mp
      ((debtPolynomial_eq_zero_iff l o q₀).mp zero)
    exact wrong ⟨rfl, active, side.1, side.2.1, riders, side.2.2, debts⟩
  refine ⟨xiCoefficients l o q₀, List.mem_map.mpr ⟨q₀, member, rfl⟩, ?_, ?_⟩
  · intro zero
    apply nonzero
    exact polynomial_eq_zero_of_coefficients_zero
      ⟨debtPolynomial l o q₀, Polynomial.mem_degreeLE.mpr
        (Polynomial.degree_le_of_natDegree_le (debtPolynomial_degree l o q₀))⟩
      _ (xiCoefficients_coeff l o q₀) zero.symm
  · rw [evalCoefficients_eq_eval (xiCoefficients l o q₀)
      ⟨debtPolynomial l o q₀, Polynomial.mem_degreeLE.mpr
        (Polynomial.degree_le_of_natDegree_le (debtPolynomial_degree l o q₀))⟩
      (xiCoefficients_coeff l o q₀), debtPolynomial_eval]
    simp only [evalCoefficients, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    exact (sub_eq_zero.mpr scalar.symm).symm

end LeanVmSecurity.Protocol.TableSumcheck
