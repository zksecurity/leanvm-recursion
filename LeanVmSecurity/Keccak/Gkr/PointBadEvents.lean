/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.BadEvents

/-! Fixed-prefix containment for product evaluation and quadratic beta batching. -/

@[expose] public section
namespace LeanVmSecurity.Keccak.Gkr
open LeanVmSecurity.Field LeanVmSecurity.Protocol

/-- A canonical product-prefix discrepancy contains every same-prefix accepting escape. -/
theorem prefix_product_escape_subset {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (d : Fin 12) (history : List (List E))
    (length : history.length = layerOffset p d + 1)
    (source : (cuts p)[history.length]? = some (.product d))
    (target : (cuts p)[history.length + 1]? = some (.pack d 0))
    (canonical : Transcript E p) (authored : history <+: transcriptMessages canonical)
    (r : E) (escape : ¬ prefixClaim x output history q ∧ prefixClaim x output (history ++ [[r]]) q) :
    BadProduct q d (claimAt x output canonical d.castSucc) (canonical.layers d).product r := by
  have nextCut : (cuts p)[(history ++ [[r]]).length]? = some (.pack d 0) := by
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using target
  obtain ⟨t, ht, checked, good⟩ := (prefixClaim_at x output _ q _ nextCut).mp escape.2
  have ht' : history <+: transcriptMessages t := (List.prefix_append history _).trans ht
  have claim := prefix_claimAt_fixed x output canonical t history authored ht' d (by omega)
  have message := prefix_product_fixed canonical t history authored ht' d (by omega)
  apply product_escape_subset_badProduct
  · rw [claim]
    intro holds
    exact escape.1 ((prefixClaim_at x output history q _ source).mpr
      ⟨t, ht', checked, good.1, holds⟩)
  · rw [claim, message]
    exact (checked.1 d).1
  · have wire := authored_next_scalar history r t ht
    rw [length, transcriptMessages_get_layer _ d 1 (by omega), layerMessages_get_point] at wire
    have point : (t.layers d).point = r := List.singleton_inj.mp (Option.some.inj wire)
    have equal := good.2
    change runningValue (packOps (claimAt x output t d.castSucc).point)
      (t.layers d).packPolys (t.layers d).packPoint
      (polyEval (t.layers d).product (t.layers d).point) 0 = _ at equal
    rw [runningValue, pack_start_identity, point, ← claim, ← message] at equal
    exact equal.symm

/-- A wrong triple of shifted evaluations has a nonzero computable quadratic discrepancy. -/
theorem beta_wrong_coefficients {p : ℕ} (q : Witness p) (d : Fin 12) (t : LayerTranscript E p)
    (wrong : (fun k : Fin 3 => shiftedEvaluation q d t.point t.packPoint t.positionPoint k.val) ≠
      t.evaluations) : (betaEvaluator q d t).coefficients ≠ 0 := by
  intro zero
  let honest : Fin 3 → E := fun k =>
    Executable.shiftedEvaluation q d t.point t.packPoint t.positionPoint k.val
  let polynomial := messagePolynomial honest - messagePolynomial t.evaluations
  have coefficients (j : Fin 3) : (betaEvaluator q d t).coefficients j = polynomial.coeff j.val := by
    apply roundCoefficients_coeff _
      (TableSumcheck.coefficientNodes_injective 2 (by decide)) _
      ⟨polynomial, Polynomial.mem_degreeLE.mpr
        ((Polynomial.degree_sub_le _ _).trans
          (max_le (messagePolynomial_degree honest) (messagePolynomial_degree t.evaluations)))⟩
    intro r
    simp only [betaEvaluator, RootEvaluator.sub, messageEvaluator, polynomial,
      honest, Polynomial.eval_sub, messagePolynomial_eval]
  have equal := polynomial_eq_zero_of_coefficients_zero
    ⟨polynomial, Polynomial.mem_degreeLE.mpr
      ((Polynomial.degree_sub_le _ _).trans
        (max_le (messagePolynomial_degree honest) (messagePolynomial_degree t.evaluations)))⟩
    _ coefficients zero
  have same := messagePolynomial_injective (sub_eq_zero.mp equal)
  apply wrong
  simpa only [honest, Executable.shiftedEvaluation_eq] using same

/-- The canonical beta event contains the accepting boundary into the next layer or opening. -/
theorem prefix_beta_escape_subset {p : ℕ} (x : E)
    (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (d : Fin 12) (history : List (List E))
    (length : history.length = layerOffset p d + (2 * p + 27))
    (source : (cuts p)[history.length]? = some (.batch d))
    (target : (cuts p)[history.length + 1]? = some (betaNextCut d))
    (canonical : Transcript E p) (authored : history <+: transcriptMessages canonical)
    (r : E) (escape : ¬ prefixClaim x output history q ∧ prefixClaim x output (history ++ [[r]]) q) :
    BadBeta q d (canonical.layers d) r := by
  have nextCut : (cuts p)[(history ++ [[r]]).length]? = some (betaNextCut d) := by
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using target
  obtain ⟨t, ht, checked, good⟩ := (prefixClaim_at x output _ q _ nextCut).mp escape.2
  have ht' : history <+: transcriptMessages t := (List.prefix_append history _).trans ht
  obtain ⟨middle, holds⟩ := beta_next_preserving x output q d t good
  have shared := prefix_layer_beta_fixed canonical t history authored ht' d r (by omega)
  have wire := authored_next_scalar history r t ht
  rw [length, transcriptMessages_get_layer _ d (2 * p + 27) (by omega), layerMessages_get_beta] at wire
  have point : (t.layers d).beta = r := List.singleton_inj.mp (Option.some.inj wire)
  have layer : t.layers d = {canonical.layers d with beta := r} := by rw [shared, ← point]
  refine ⟨beta_wrong_coefficients q d (canonical.layers d) ?_, ?_⟩
  · intro equal
    apply escape.1
    apply (prefixClaim_at x output history q _ source).mpr
    refine ⟨t, ht', checked, middle, ?_⟩
    rw [layer]
    intro k
    exact (congrFun equal k).symm
  · rw [RootEvaluator.eval_coefficients _ (by decide)]
    have equal := (beta_boundary_identity q d (t.layers d)).mp holds
    rw [layer] at equal
    exact sub_eq_zero.mpr (by
      simpa only [betaEvaluator, RootEvaluator.sub, messageEvaluator,
        Executable.shiftedEvaluation_eq] using equal.symm)

end LeanVmSecurity.Keccak.Gkr
