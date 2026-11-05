/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.KnowledgeLocal

/-! # Authored-prefix bounds for the four sumcheck phases -/

set_option maxHeartbeats 1000000
@[expose] public section
open OracleComp
open scoped ENNReal BigOperators
namespace LeanVmSecurity.Keccak.Gkr

/-- A residual depends only on the coordinates already sampled. -/
theorem residualSum_prefix {E : Type} [CommRing E] {n : Nat}
    (f : (Fin n → E) → E) (a b : Fin n → E) (used : Nat)
    (same : ∀ j, j.val < used → a j = b j) : residualSum f a used = residualSum f b used := by
  unfold residualSum
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  funext j
  split
  · exact same j ‹_›
  · rfl

/-- The running value immediately after a round is its sampled polynomial evaluation. -/
theorem runningValue_succ {E : Type} [CommRing E] {n degree : Nat}
    (polys : Fin n → Fin (degree+1) → E) (point : Fin n → E) (value : E) (i : Fin n) :
    runningValue polys point value (i.val+1) = polyEval (polys i) (point i) := by
  classical
  simp only [runningValue, Nat.add_one_ne_zero, ite_false, Nat.add_right_cancel_iff,
    ← Fin.ext_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Valid sumcheck messages satisfy the Boolean sum check at every authored round. -/
theorem roundsValid_at {E : Type} [CommRing E] {n degree : Nat}
    (polys : Fin n → Fin (degree+1) → E) (point : Fin n → E) (value : E)
    (valid : roundsValid polys point value) (i : Fin n) :
    polyEval (polys i) 0 + polyEval (polys i) 1 = runningValue polys point value i.val := by
  induction n generalizing value with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact valid.1
    · change _ = runningValue polys point value (j.val+1)
      rw [runningValue_succ _ _ _ ⟨j.val, by omega⟩]
      have h := ih (fun j => polys j.succ) (fun j => point j.succ)
        (polyEval (polys 0) (point 0)) valid.2 j
      by_cases hz : j.val = 0
      · have he : (⟨j.val, by omega⟩ : Fin (n+1)) = 0 := Fin.ext hz
        rw [he]
        simpa only [runningValue, hz, ite_true] using h
      · let prev : Fin n := ⟨j.val-1, by omega⟩
        have hj : j.val = prev.val+1 := by dsimp only [prev]; omega
        rw [hj, runningValue_succ] at h
        have he : prev.succ = (⟨j.val, by omega⟩ : Fin (n+1)) := Fin.ext hj.symm
        simpa only [he] using h

/-- Authored polynomial and challenge messages fix the running target at the next round. -/
theorem runningValue_prefix {E : Type} [CommRing E] {n degree : Nat}
    (a b : Fin n → Fin (degree+1) → E) (r s : Fin n → E) (v w : E) (used : Nat)
    (initial : v = w) (same : ∀ j, j.val < used → a j = b j ∧ r j = s j) :
    runningValue a r v used = runningValue b s w used := by
  unfold runningValue
  split
  · exact initial
  · apply Finset.sum_congr rfl
    intro j _
    split
    · obtain ⟨hp, hr⟩ := same j (by omega)
      rw [hp, hr]
    · rfl

/-- One fixed-prefix sumcheck residual inherits the bound from the sumcheck knowledge certificate. -/
theorem prefix_sumcheck_local_bound {E : Type} [Field E] [Fintype E] [CharP E 2]
    {p n degree : Nat} (x : E) (output : Fin (2^(p+4)) → Fin 25 → E)
    (q : Witness p) (history : List (List E)) (before after : Cut)
    (source : (cuts p)[history.length]? = some before)
    (target : (cuts p)[history.length+1]? = some after)
    (H : Transcript E p → MvPolynomial (Fin n) E)
    (polys : Transcript E p → Fin n → Fin (degree+1) → E)
    (point : Transcript E p → Fin n → E) (value : Transcript E p → E)
    (invariant : Transcript E p → Prop) (i : Fin n)
    (cap : ∀ t j, (H t).degreeOf j ≤ degree)
    (pre : ∀ t, cutHolds x output q t before ↔ invariant t ∧
      runningValue (polys t) (point t) (value t) i.val =
        residualSum (fun z => MvPolynomial.eval z (H t)) (point t) i.val)
    (post : ∀ t, cutHolds x output q t after → invariant t ∧
      runningValue (polys t) (point t) (value t) (i.val+1) =
        residualSum (fun z => MvPolynomial.eval z (H t)) (point t) (i.val+1))
    (checks : ∀ t, Accepts x output t → roundsValid (polys t) (point t) (value t))
    (fixed : ∀ t u, history <+: transcriptMessages t → history <+: transcriptMessages u →
      (invariant t ↔ invariant u) ∧ H t = H u ∧ polys t i = polys u i ∧
      runningValue (polys t) (point t) (value t) i.val =
        runningValue (polys u) (point u) (value u) i.val ∧
      ∀ j, j.val < i.val → point t j = point u j)
    (sampled : ∀ r t, history ++ [[r]] <+: transcriptMessages t → point t i = r) :
    Pr{let r ← uniformField E}[¬ prefixClaim x output history q ∧
      prefixClaim x output (history ++ [[r]]) q] ≤ (degree : ENNReal) / Fintype.card E := by
  classical
  by_cases wrong : ¬ prefixClaim x output history q
  · by_cases possible : ∃ r, prefixClaim x output (history ++ [[r]]) q
    · obtain ⟨r₀, good₀⟩ := possible
      have cutAt (r : E) : (cuts p)[(history ++ [[r]]).length]? = some after := by
        simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using target
      obtain ⟨t, ht, accepted, htgood⟩ := (prefixClaim_at x output _ q _ (cutAt r₀)).mp good₀
      have ht' : history <+: transcriptMessages t := (List.prefix_append history _).trans ht
      have inv := (post t htgood).1
      have wrongResidual : runningValue (polys t) (point t) (value t) i.val ≠
          residualSum (fun z => MvPolynomial.eval z (H t)) (point t) i.val := by
        intro he
        exact wrong ((prefixClaim_at x output history q _ source).mpr
          ⟨t, ht', accepted, (pre t).mpr ⟨inv, he⟩⟩)
      have bound := sumcheck_residual_certificate_bound q (H t) (cap t) i (point t)
        (polys t i) _ wrongResidual (roundsValid_at _ _ _ (checks t accepted) i)
      refine (prEvent_mono (uniformField E) _ _ ?_).trans bound
      intro r event
      obtain ⟨u, hu, _, hugood⟩ := (prefixClaim_at x output _ q _ (cutAt r)).mp event.2
      have hu' : history <+: transcriptMessages u := (List.prefix_append history _).trans hu
      obtain ⟨_, hH, hp, _, hr⟩ := fixed t u ht' hu'
      have good := (post u hugood).2
      rw [runningValue_succ, sampled r u hu, ← hp, ← hH] at good
      rw [good]
      apply residualSum_prefix
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [sampled r u hu, Function.update_self]
      · rw [Function.update_of_ne hji]
        exact (hr j (by have := j.isLt; have := i.isLt; omega)).symm
    · refine (prEvent_mono (uniformField E) _ (fun _ => False) (fun r h => possible ⟨r, h.2⟩)).trans ?_
      simp only [prEvent_false, zero_le]
  · refine (prEvent_mono (uniformField E) _ (fun _ => False) (fun _ h => wrong h.1)).trans ?_
    simp only [prEvent_false, zero_le]

/-- Transcript reads that locate a sumcheck's polynomial and scalar at every round. -/
def RoundReads {E : Type} {p n degree : Nat} (offset : Nat)
    (polys : Transcript E p → Fin n → Fin (degree+1) → E)
    (point : Transcript E p → Fin n → E) : Prop :=
  ∀ t i, (transcriptMessages t)[offset+2*i.val]? = some (List.ofFn (polys t i)) ∧
    (transcriptMessages t)[offset+2*i.val+1]? = some [point t i]

/-- Authored round messages fix the sent vector and every previously sampled coordinate. -/
theorem RoundReads.fixed {E : Type} {p n degree : Nat} {offset : Nat}
    {polys : Transcript E p → Fin n → Fin (degree+1) → E}
    {point : Transcript E p → Fin n → E} (reads : RoundReads offset polys point)
    (t u : Transcript E p) (history : List (List E))
    (ht : history <+: transcriptMessages t) (hu : history <+: transcriptMessages u) :
    (∀ j, offset+2*j.val < history.length → polys t j = polys u j) ∧
    (∀ j, offset+2*j.val+1 < history.length → point t j = point u j) := by
  constructor
  · intro j hj
    have h := authored_getElem_eq history _ _ ht hu _ hj
    rw [(reads t j).1, (reads u j).1] at h
    exact List.ofFn_injective (Option.some.inj h)
  · intro j hj
    have h := authored_getElem_eq history _ _ ht hu _ hj
    rw [(reads t j).2, (reads u j).2] at h
    exact List.singleton_inj.mp (Option.some.inj h)

/-- A fixed static phase header and authored round prefix suffice for the certificate bound. -/
theorem prefix_encoded_sumcheck_bound {E : Type} [Field E] [Fintype E] [CharP E 2]
    {p n degree : Nat} (x : E) (output : Fin (2^(p+4)) → Fin 25 → E)
    (q : Witness p) (history : List (List E)) (before after : Cut)
    (source : (cuts p)[history.length]? = some before)
    (target : (cuts p)[history.length+1]? = some after)
    (H : Transcript E p → MvPolynomial (Fin n) E)
    (polys : Transcript E p → Fin n → Fin (degree+1) → E)
    (point : Transcript E p → Fin n → E) (value : Transcript E p → E)
    (invariant : Transcript E p → Prop) (i : Fin n) (offset : Nat)
    (hlen : history.length = offset+2*i.val+1)
    (reads : RoundReads offset polys point)
    (cap : ∀ t j, (H t).degreeOf j ≤ degree)
    (pre : ∀ t, cutHolds x output q t before ↔ invariant t ∧
      runningValue (polys t) (point t) (value t) i.val =
        residualSum (fun z => MvPolynomial.eval z (H t)) (point t) i.val)
    (post : ∀ t, cutHolds x output q t after → invariant t ∧
      runningValue (polys t) (point t) (value t) (i.val+1) =
        residualSum (fun z => MvPolynomial.eval z (H t)) (point t) (i.val+1))
    (checks : ∀ t, Accepts x output t → roundsValid (polys t) (point t) (value t))
    (static : ∀ t u, history <+: transcriptMessages t → history <+: transcriptMessages u →
      (invariant t ↔ invariant u) ∧ H t = H u ∧ value t = value u) :
    Pr{let r ← uniformField E}[¬ prefixClaim x output history q ∧
      prefixClaim x output (history ++ [[r]]) q] ≤ (degree : ENNReal) / Fintype.card E := by
  apply prefix_sumcheck_local_bound x output q history before after source target H polys point value
    invariant i cap pre post checks
  · intro t u ht hu
    obtain ⟨inv, hp, hv⟩ := static t u ht hu
    obtain ⟨hs, hr⟩ := reads.fixed t u history ht hu
    refine ⟨inv, hp, hs i (by omega), ?_, fun j hj => hr j (by omega)⟩
    exact runningValue_prefix _ _ _ _ _ _ _ hv (fun j hj => ⟨hs j (by omega), hr j (by omega)⟩)
  · intro r t ht
    have h := authored_next_scalar history r t ht
    rw [hlen, (reads t i).2] at h
    exact List.singleton_inj.mp (Option.some.inj h)

/-- The pack sumcheck's round encodings start at the layer's third wire. -/
theorem pack_round_reads {E : Type} [CommRing E] {p : Nat} (d : Fin 12) :
    RoundReads (layerOffset p d+2) (fun t : Transcript E p => (t.layers d).packPolys)
      (fun t => (t.layers d).packPoint) := by
  intro t i
  constructor
  · rw [show layerOffset p d+2+2*i.val = layerOffset p d+(2+2*i.val) by omega,
      transcriptMessages_get_layer _ d _ (by omega), layerMessages_get_pack _ _ (by omega),
      roundMessages_get_polynomial]
  · rw [show layerOffset p d+2+2*i.val+1 = layerOffset p d+(2+(2*i.val+1)) by omega,
      transcriptMessages_get_layer _ d _ (by omega), layerMessages_get_pack _ _ (by omega),
      roundMessages_get_challenge]

/-- The position sumcheck's round encodings follow the pack coordinates. -/
theorem position_round_reads {E : Type} [CommRing E] {p : Nat} (d : Fin 12) :
    RoundReads (layerOffset p d+(2*p+4)) (fun t : Transcript E p => (t.layers d).positionPolys)
      (fun t => (t.layers d).positionPoint) := by
  intro t i
  constructor
  · rw [Nat.add_assoc, transcriptMessages_get_layer _ d _ (by omega),
      layerMessages_get_position _ _ (by omega), roundMessages_get_polynomial]
  · rw [show layerOffset p d+(2*p+4)+2*i.val+1 = layerOffset p d+((2*p+4)+(2*i.val+1)) by omega,
      transcriptMessages_get_layer _ d _ (by omega), layerMessages_get_position _ _ (by omega),
      roundMessages_get_challenge]

/-- The middle opening uses the six quadratic round pairs at its opening offset. -/
theorem word_round_reads {E : Type} [CommRing E] {p : Nat} :
    RoundReads (wordOffset p) (fun t : Transcript E p => t.openings.outputPolys)
      (fun t => t.openings.outputPoint) := by
  intro t i
  constructor
  · rw [transcriptMessages_get_word _ _ (by omega), roundMessages_get_polynomial]
  · rw [Nat.add_assoc, transcriptMessages_get_word _ _ (by omega), roundMessages_get_challenge]

/-- The input opening uses the ten quadratic round pairs at its opening offset. -/
theorem input_round_reads {E : Type} [CommRing E] {p : Nat} :
    RoundReads (inputOffset p) (fun t : Transcript E p => t.openings.inputPolys)
      (fun t => t.openings.inputPoint) := by
  intro t i
  constructor
  · rw [transcriptMessages_get_input _ _ (by omega), roundMessages_get_polynomial]
  · rw [Nat.add_assoc, transcriptMessages_get_input _ _ (by omega), roundMessages_get_challenge]

end LeanVmSecurity.Keccak.Gkr
