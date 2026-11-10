/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.BadEvents

/-! Executable residual discrepancies for bounded Keccak sumcheck rounds. -/

@[expose] public section
namespace LeanVmSecurity.Keccak.Gkr
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Sumcheck.Interaction Sumcheck.Interaction.Knowledge Sumcheck.Interaction.MultivariateRound

/-- Recover the true scalar residual polynomial using only the executable summand. -/
def residualEvaluator {n degree : ℕ} (f : (Fin n → E) → E)
    (realization : ∃ H : Sumcheck.Spec.OracleStatement E n degree (),
      ∀ z, f z = MvPolynomial.eval z H.val)
    (i : Fin n) (point : Fin n → E) : RootEvaluator degree where
  value r := residualSum f (Function.update point i r) (i.val + 1)
  bounded := by
    obtain ⟨H, eval⟩ := realization
    refine ⟨⟨roundProjection H.val i point, Polynomial.mem_degreeLE.mpr (roundProjection_degree _ _ _
      ((MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mp H.property i))⟩, ?_⟩
    intro r
    simpa only [funext eval] using (roundProjection_eval H.val i point r).symm

/-- Equal scalar evaluation functions have identical executable interpolated discrepancy coefficients. -/
theorem residualEvaluator_congr {n degree : ℕ} (f g : (Fin n → E) → E)
    (realizeF : ∃ H : Sumcheck.Spec.OracleStatement E n degree (),
      ∀ z, f z = MvPolynomial.eval z H.val)
    (realizeG : ∃ H : Sumcheck.Spec.OracleStatement E n degree (),
      ∀ z, g z = MvPolynomial.eval z H.val)
    (same : f = g) (i : Fin n) (point : Fin n → E) :
    residualEvaluator f realizeF i point = residualEvaluator g realizeG i point := by
  subst g
  rfl

/-- A computable claim-aware message evaluator carries the erased degree guarantee of its model. -/
def sentEvaluator {M : Type} (degree : ℕ) (ops : Sumcheck.MessageOps E M)
    (model : Erased (Sumcheck.MessageModel ({0, 1} : Finset E) ops degree))
    (current : E) (message : M) : RootEvaluator degree where
  value := ops.evaluate current message
  bounded := ⟨model.out.interpret current message, fun r => model.out.evaluate_eq current message r⟩

/-- A false running scalar and an accepted message force a nonzero executable discrepancy. -/
theorem residual_discrepancy_nonzero {M : Type} {n degree : ℕ}
    (f : (Fin n → E) → E)
    (realization : ∃ H : Sumcheck.Spec.OracleStatement E n degree (),
      ∀ z, f z = MvPolynomial.eval z H.val)
    (i : Fin n) (point : Fin n → E)
    (ops : Sumcheck.MessageOps E M)
    (model : Sumcheck.MessageModel ({0, 1} : Finset E) ops degree)
    (current : E) (message : M) (limit : degree < 2 ^ 64 - 1)
    (wrong : current ≠ residualSum f point i.val)
    (checked : ops.accept current message = true) :
    ((residualEvaluator f realization i point).sub
      (sentEvaluator degree ops (Erased.mk model) current message)).coefficients ≠ 0 := by
  intro zero
  have equal := (RootEvaluator.coefficients_zero_iff _ limit).mp zero
  obtain ⟨H, evaluation⟩ := realization
  have same (r : E) : (roundProjection H.val i point).eval r =
      (model.interpret current message).val.eval r := by
    rw [roundProjection_eval, ← model.evaluate_eq]
    have eq := sub_eq_zero.mp (equal r)
    simpa only [RootEvaluator.sub, residualEvaluator, sentEvaluator, funext evaluation] using eq
  apply wrong
  rw [funext evaluation, ← roundProjection_sum H.val i point, same, same]
  have accepted := (model.accept_iff _ _).mp checked
  simpa only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.sum_singleton] using accepted.symm

/-- A repaired scalar residual lies in the executable nonzero-discrepancy root event. -/
theorem residual_escape_subset_bad {M : Type} {n degree : ℕ}
    (f : (Fin n → E) → E)
    (realization : ∃ H : Sumcheck.Spec.OracleStatement E n degree (),
      ∀ z, f z = MvPolynomial.eval z H.val)
    (i : Fin n) (point : Fin n → E) (ops : Sumcheck.MessageOps E M)
    (model : Sumcheck.MessageModel ({0, 1} : Finset E) ops degree)
    (current : E) (message : M) (limit : degree < 2 ^ 64 - 1) (r : E)
    (wrong : current ≠ residualSum f point i.val)
    (checked : ops.accept current message = true)
    (good : ops.evaluate current message r =
      residualSum f (Function.update point i r) (i.val + 1)) :
    ((residualEvaluator f realization i point).sub
      (sentEvaluator degree ops (Erased.mk model) current message)).Bad r := by
  refine ⟨residual_discrepancy_nonzero f realization i point ops model current message limit wrong checked, ?_⟩
  rw [RootEvaluator.eval_coefficients _ limit]
  exact sub_eq_zero.mpr good.symm

/-- Prefix-fixed sumcheck data determines one executable discrepancy for all accepting completions. -/
theorem prefix_residual_escape_subset {M : Type} {p n degree : ℕ}
    (x : E) (output : Fin (2 ^ (p + 4)) → Fin 25 → E) (q : Witness p)
    (history : List (List E)) (before after : Cut)
    (source : (cuts p)[history.length]? = some before)
    (target : (cuts p)[history.length + 1]? = some after)
    (H : Transcript E p → MvPolynomial (Fin n) E)
    (ops : Transcript E p → Fin n → Sumcheck.MessageOps E M)
    (model : ∀ t i, Sumcheck.MessageModel ({0, 1} : Finset E) (ops t i) degree)
    (polys : Transcript E p → Fin n → M) (point : Transcript E p → Fin n → E)
    (value : Transcript E p → E) (invariant : Transcript E p → Prop) (i : Fin n)
    (cap : ∀ t j, (H t).degreeOf j ≤ degree)
    (pre : ∀ t, cutHolds x output q t before ↔ invariant t ∧
      runningValue (ops t) (polys t) (point t) (value t) i.val =
        residualSum (fun z => MvPolynomial.eval z (H t)) (point t) i.val)
    (post : ∀ t, cutHolds x output q t after → invariant t ∧
      runningValue (ops t) (polys t) (point t) (value t) (i.val + 1) =
        residualSum (fun z => MvPolynomial.eval z (H t)) (point t) (i.val + 1))
    (checks : ∀ t, Accepts x output t → roundsValid (ops t) (polys t) (point t) (value t))
    (fixed : ∀ t u, history <+: transcriptMessages t → history <+: transcriptMessages u →
      (invariant t ↔ invariant u) ∧ H t = H u ∧ ops t i = ops u i ∧ polys t i = polys u i ∧
      runningValue (ops t) (polys t) (point t) (value t) i.val =
        runningValue (ops u) (polys u) (point u) (value u) i.val ∧
      ∀ j, j.val < i.val → point t j = point u j)
    (sampled : ∀ r t, history ++ [[r]] <+: transcriptMessages t → point t i = r)
    (canonical : Transcript E p) (authored : history <+: transcriptMessages canonical)
    (limit : degree < 2 ^ 64 - 1) (r : E)
    (escape : ¬ prefixClaim x output history q ∧ prefixClaim x output (history ++ [[r]]) q) :
    ((residualEvaluator (fun z => MvPolynomial.eval z (H canonical))
        ⟨⟨H canonical, (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr (cap canonical)⟩,
          fun _ => rfl⟩ i (point canonical)).sub
      (sentEvaluator degree (ops canonical i) (Erased.mk (model canonical i))
        (runningValue (ops canonical) (polys canonical) (point canonical) (value canonical) i.val)
        (polys canonical i))).Bad r := by
  have nextCut : (cuts p)[(history ++ [[r]]).length]? = some after := by
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using target
  obtain ⟨t, ht, accepted, good⟩ := (prefixClaim_at x output _ q _ nextCut).mp escape.2
  have ht' : history <+: transcriptMessages t := (List.prefix_append history _).trans ht
  obtain ⟨inv, polynomial, operation, message, current, coordinates⟩ := fixed canonical t authored ht'
  have wrong : runningValue (ops t) (polys t) (point t) (value t) i.val ≠
      residualSum (fun z => MvPolynomial.eval z (H t)) (point t) i.val := by
    intro same
    exact escape.1 ((prefixClaim_at x output history q _ source).mpr
      ⟨t, ht', accepted, (pre t).mpr ⟨(post t good).1, same⟩⟩)
  apply residual_escape_subset_bad _ _ i (point canonical) (ops canonical i) (model canonical i)
    _ _ limit r
  · rw [current, polynomial]
    intro same
    apply wrong
    exact same.trans (residualSum_prefix _ _ _ _ coordinates)
  · rw [operation, message, current]
    exact roundsValid_at _ _ _ _ (checks t accepted) i
  · have reduced := (post t good).2
    rw [runningValue_succ, sampled r t ht, ← message, ← operation, ← current, ← polynomial] at reduced
    rw [reduced]
    apply residualSum_prefix
    intro j hj
    by_cases same : j = i
    · subst j
      rw [sampled r t ht, Function.update_self]
    · rw [Function.update_of_ne same]
      exact (coordinates j (by have := j.isLt; have := i.isLt; omega)).symm

/-- Authored round reads turn the prefix escape into its canonical executable discrepancy root. -/
theorem prefix_encoded_residual_escape {p n degree width : Nat} (x : E) (output : Fin (2^(p+4)) → Fin 25 → E)
    (q : Witness p) (history : List (List E)) (before after : Cut)
    (source : (cuts p)[history.length]? = some before)
    (target : (cuts p)[history.length+1]? = some after)
    (H : Transcript E p → MvPolynomial (Fin n) E)
    (ops : Transcript E p → Fin n → Sumcheck.MessageOps E (Sumcheck.CompressedMessage E width))
    (model : ∀ t i, Sumcheck.MessageModel ({0,1} : Finset E) (ops t i) degree)
    (polys : Transcript E p → Fin n → Sumcheck.CompressedMessage E width)
    (point : Transcript E p → Fin n → E) (value : Transcript E p → E)
    (invariant : Transcript E p → Prop) (i : Fin n) (offset : Nat)
    (hlen : history.length = offset+2*i.val+1)
    (reads : RoundReads offset polys point)
    (cap : ∀ t j, (H t).degreeOf j ≤ degree)
    (pre : ∀ t, cutHolds x output q t before ↔ invariant t ∧
      runningValue (ops t) (polys t) (point t) (value t) i.val =
        residualSum (fun z => MvPolynomial.eval z (H t)) (point t) i.val)
    (post : ∀ t, cutHolds x output q t after → invariant t ∧
      runningValue (ops t) (polys t) (point t) (value t) (i.val+1) =
        residualSum (fun z => MvPolynomial.eval z (H t)) (point t) (i.val+1))
    (checks : ∀ t, Accepts x output t → roundsValid (ops t) (polys t) (point t) (value t))
    (static : ∀ t u, history <+: transcriptMessages t → history <+: transcriptMessages u →
      (invariant t ↔ invariant u) ∧ H t = H u ∧ value t = value u ∧ ops t = ops u)
    (f : Transcript E p → (Fin n → E) → E)
    (realization : ∀ t z, f t z = MvPolynomial.eval z (H t))
    (canonical : Transcript E p) (authored : history <+: transcriptMessages canonical)
    (limit : degree < 2 ^ 64 - 1) (r : E)
    (escape : ¬ prefixClaim x output history q ∧ prefixClaim x output (history ++ [[r]]) q) :
    ((residualEvaluator (f canonical)
        ⟨⟨H canonical, (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr (cap canonical)⟩,
          realization canonical⟩ i (point canonical)).sub
      (sentEvaluator degree (ops canonical i) (Erased.mk (model canonical i))
        (runningValue (ops canonical) (polys canonical) (point canonical) (value canonical) i.val)
        (polys canonical i))).Bad r := by
  have equal := residualEvaluator_congr (f canonical) (fun z => MvPolynomial.eval z (H canonical))
    ⟨⟨H canonical, (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr (cap canonical)⟩,
      realization canonical⟩
    ⟨⟨H canonical, (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr (cap canonical)⟩,
      fun _ => rfl⟩ (funext (realization canonical)) i (point canonical)
  rw [equal]
  apply prefix_residual_escape_subset x output q history before after source target H ops model polys point value
    invariant i cap pre post checks _ _ canonical authored limit r escape
  · intro t u ht hu
    obtain ⟨inv, hp, hv, ho⟩ := static t u ht hu
    obtain ⟨hs, hr⟩ := reads.fixed t u history ht hu
    refine ⟨inv, hp, congrFun ho i, hs i (by omega), ?_, fun j hj => hr j (by omega)⟩
    exact runningValue_prefix _ _ _ _ _ _ _ _ _ hv
      (fun j hj => ⟨congrFun ho j, hs j (by omega), hr j (by omega)⟩)
  · intro r t ht
    have h := authored_next_scalar history r t ht
    rw [hlen, (reads t i).2] at h
    exact List.singleton_inj.mp (Option.some.inj h)


end LeanVmSecurity.Keccak.Gkr
