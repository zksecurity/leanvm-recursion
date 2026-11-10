/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.ExecutableClaims
public import LeanVmSecurity.Protocol.Algebra.RootEvaluator
public import LeanVmSecurity.Compose.GkrPrefixCompletion

/-! Executable discrepancy roots for the fixed-candidate GKR phases. -/

set_option maxHeartbeats 1000000
@[expose] public section
namespace LeanVmSecurity.Keccak.Gkr
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Sumcheck.Interaction.Knowledge

/-- A complete coefficient message is a bounded executable scalar evaluator. -/
def messageEvaluator (degree : ℕ) (message : Fin (degree + 1) → E) : RootEvaluator degree where
  value := polyEval message
  bounded := ⟨⟨messagePolynomial message, Polynomial.mem_degreeLE.mpr
    (messagePolynomial_degree message)⟩, fun r => (messagePolynomial_eval message r).symm⟩

/-- The true product is evaluated directly through the initial pack residual. -/
def productEvaluator {p : ℕ} (q : Witness p) (d : Fin 12) (claim : Claim E p) :
    RootEvaluator 46 where
  value r := residualSum (Executable.packSummand q d claim r) (fun _ => 0) 0
  bounded := ⟨⟨honestProduct q d claim, Polynomial.mem_degreeLE.mpr
    (honestProduct_degree q d claim)⟩, fun r => by
      rw [funext (Executable.packSummand_eq q d claim r), pack_start_identity]⟩

/-- The executable product residual agrees with its polynomial specification. -/
theorem productEvaluator_value_eq {p : ℕ} (q : Witness p) (d : Fin 12)
    (claim : Claim E p) (r : E) :
    (productEvaluator q d claim).value r = (honestProduct q d claim).eval r := by
  change residualSum (Executable.packSummand q d claim r) (fun _ => 0) 0 = _
  rw [funext (Executable.packSummand_eq q d claim r), pack_start_identity]

/-- Product badness is a nonzero true-minus-sent product discrepancy root. -/
def BadProduct {p : ℕ} (q : Witness p) (d : Fin 12) (claim : Claim E p)
    (message : Fin 47 → E) (r : E) : Prop :=
  ((productEvaluator q d claim).sub (messageEvaluator 46 message)).Bad r

/-- Product badness has the finite discrepancy decision procedure. -/
instance {p : ℕ} (q : Witness p) (d : Fin 12) (claim : Claim E p)
    (message : Fin 47 → E) (r : E) : Decidable (BadProduct q d claim message r) :=
  inferInstanceAs (Decidable (((productEvaluator q d claim).sub (messageEvaluator 46 message)).Bad r))

/-- The product checker uses finite interpolated coefficients of executable evaluations. -/
def checkBadProduct {p : ℕ} (q : Witness p) (d : Fin 12) (claim : Claim E p)
    (message : Fin 47 → E) (r : E) : Bool :=
  @decide (BadProduct q d claim message r) (inferInstanceAs (Decidable
    (((productEvaluator q d claim).sub (messageEvaluator 46 message)).Bad r)))

/-- The product checker decides exactly its bounded discrepancy root event. -/
theorem checkBadProduct_iff {p : ℕ} (q : Witness p) (d : Fin 12) (claim : Claim E p)
    (message : Fin 47 → E) (r : E) :
    checkBadProduct q d claim message r = true ↔ BadProduct q d claim message r := decide_eq_true_iff

/-- A false layer claim and an accepting product message force a nonzero discrepancy. -/
theorem product_wrong_coefficients {p : ℕ} (q : Witness p) (d : Fin 12) (claim : Claim E p)
    (message : Fin 47 → E) (wrong : ¬ ClaimHolds q d.castSucc claim)
    (checked : (∑ i, claim.mu i * projectMessage message i) + constantContribution d claim = claim.value) :
    ((productEvaluator q d claim).sub (messageEvaluator 46 message)).coefficients ≠ 0 := by
  intro zero
  let polynomial : Polynomial E := honestProduct q d claim - messagePolynomial message
  have coeff (j : Fin 47) :
      ((productEvaluator q d claim).sub (messageEvaluator 46 message)).coefficients j =
        polynomial.coeff j.val := by
    apply roundCoefficients_coeff _ (TableSumcheck.coefficientNodes_injective 46 (by decide)) _
      ⟨polynomial, Polynomial.mem_degreeLE.mpr
        ((Polynomial.degree_sub_le _ _).trans
          (max_le (honestProduct_degree q d claim) (messagePolynomial_degree message)))⟩
    intro r
    simp only [RootEvaluator.sub, productEvaluator_value_eq, messageEvaluator, polynomial,
      Polynomial.eval_sub, messagePolynomial_eval]
  have equal : honestProduct q d claim = messagePolynomial message :=
    sub_eq_zero.mp (polynomial_eq_zero_of_coefficients_zero
      ⟨polynomial, Polynomial.mem_degreeLE.mpr
        ((Polynomial.degree_sub_le _ _).trans
          (max_le (honestProduct_degree q d claim) (messagePolynomial_degree message)))⟩
      _ coeff zero)
  apply wrong
  apply (layer_projection_identity q d claim).mpr
  simpa only [equal, project_messagePolynomial] using checked

/-- A sampled product equality after a false layer claim lies in the executable event. -/
theorem product_escape_subset_badProduct {p : ℕ} (q : Witness p) (d : Fin 12)
    (claim : Claim E p) (message : Fin 47 → E) (r : E)
    (wrong : ¬ ClaimHolds q d.castSucc claim)
    (checked : (∑ i, claim.mu i * projectMessage message i) + constantContribution d claim = claim.value)
    (equal : (honestProduct q d claim).eval r = polyEval message r) :
    BadProduct q d claim message r := by
  refine ⟨product_wrong_coefficients q d claim message wrong checked, ?_⟩
  rw [RootEvaluator.eval_coefficients _ (by decide)]
  simp only [RootEvaluator.sub, productEvaluator_value_eq, messageEvaluator]
  exact sub_eq_zero.mpr equal

/-- The three true shifted evaluations form the quadratic batching discrepancy. -/
def betaEvaluator {p : ℕ} (q : Witness p) (d : Fin 12) (t : LayerTranscript E p) :
    RootEvaluator 2 :=
  (messageEvaluator 2 (fun k => Executable.shiftedEvaluation q d t.point t.packPoint t.positionPoint k.val)).sub
    (messageEvaluator 2 t.evaluations)

/-- Beta badness is a root of a nonzero true-minus-sent quadratic batch. -/
def BadBeta {p : ℕ} (q : Witness p) (d : Fin 12) (t : LayerTranscript E p) (r : E) : Prop :=
  (betaEvaluator q d t).Bad r

/-- Beta badness has the finite discrepancy decision procedure. -/
instance {p : ℕ} (q : Witness p) (d : Fin 12) (t : LayerTranscript E p) (r : E) :
    Decidable (BadBeta q d t r) := inferInstanceAs (Decidable ((betaEvaluator q d t).Bad r))

/-- The beta checker decides the exact three-value discrepancy root. -/
def checkBadBeta {p : ℕ} (q : Witness p) (d : Fin 12) (t : LayerTranscript E p) (r : E) : Bool :=
  @decide (BadBeta q d t r) (inferInstanceAs (Decidable ((betaEvaluator q d t).Bad r)))

/-- A beta discrepancy check has the precise mathematical root meaning. -/
theorem checkBadBeta_iff {p : ℕ} (q : Witness p) (d : Fin 12) (t : LayerTranscript E p) (r : E) :
    checkBadBeta q d t r = true ↔ BadBeta q d t r := decide_eq_true_iff

end LeanVmSecurity.Keccak.Gkr
