/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Keccak.Gkr.ResidualBadEvents

/-! Executable true-minus-sent residuals for the four GKR sumcheck phases. -/

@[expose] public section
namespace LeanVmSecurity.Keccak.Gkr
open LeanVmSecurity.Field LeanVmSecurity.Protocol

/-- The pack round computes its bounded true-minus-sent scalar discrepancy on one candidate. -/
def packDiscrepancy {p : ℕ} (x : E) (output : Fin (2 ^ (p + 4)) → Fin 25 → E)
    (q : Witness p) (d : Fin 12) (t : Transcript E p) (i : Fin (p + 1)) : RootEvaluator 3 :=
  (residualEvaluator (Executable.packSummand q d (claimAt x output t d.castSucc) (t.layers d).point)
    ⟨⟨packPolynomial q d (claimAt x output t d.castSucc) (t.layers d).point, (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr
      (packPolynomial_degree _ _ _ _)⟩, fun z => (Executable.packSummand_eq _ _ _ _ z).trans (packPolynomial_eval _ _ _ _ z).symm⟩ i ((t.layers d).packPoint)).sub
    (sentEvaluator 3 ((packOps (claimAt x output t d.castSucc).point) i) (Erased.mk (cofactorModel ((claimAt x output t d.castSucc).point i)))
      (runningValue (packOps (claimAt x output t d.castSucc).point) ((t.layers d).packPolys) ((t.layers d).packPoint) (polyEval (t.layers d).product (t.layers d).point) i.val) (((t.layers d).packPolys) i))

/-- The position round computes its bounded true-minus-sent scalar discrepancy on one candidate. -/
def positionDiscrepancy {p : ℕ} (x : E) (output : Fin (2 ^ (p + 4)) → Fin 25 → E)
    (q : Witness p) (d : Fin 12) (t : Transcript E p) (i : Fin (11)) : RootEvaluator 3 :=
  (residualEvaluator (Executable.positionSummand q d (claimAt x output t d.castSucc) (t.layers d))
    ⟨⟨positionPolynomial q d (claimAt x output t d.castSucc) (t.layers d), (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr
      (positionPolynomial_degree _ _ _ _)⟩, fun z => (Executable.positionSummand_eq _ _ _ _ z).trans (positionPolynomial_eval _ _ _ _ z).symm⟩ i ((t.layers d).positionPoint)).sub
    (sentEvaluator 3 ((fun _ => Sumcheck.compressedOps 2) i) (Erased.mk (Sumcheck.compressedModel 2))
      (runningValue (fun _ => Sumcheck.compressedOps 2) ((t.layers d).positionPolys) ((t.layers d).positionPoint) (roundsEnd (packOps (claimAt x output t d.castSucc).point) (t.layers d).packPolys (t.layers d).packPoint (polyEval (t.layers d).product (t.layers d).point)) i.val) (((t.layers d).positionPolys) i))

/-- The word round computes its bounded true-minus-sent scalar discrepancy on one candidate. -/
def wordDiscrepancy {p : ℕ} (x : E)
    (q : Witness p) (t : Transcript E p) (i : Fin (6)) : RootEvaluator 2 :=
  (residualEvaluator (wordSummand x q t)
    ⟨⟨wordPolynomial x q t, (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr
      (wordPolynomial_degree x q t)⟩, fun z => (wordPolynomial_eval _ _ _ z).symm⟩ i (t.openings.outputPoint)).sub
    (sentEvaluator 2 ((fun _ => Sumcheck.compressedOps 1) i) (Erased.mk (Sumcheck.compressedModel 1))
      (runningValue (fun _ => Sumcheck.compressedOps 1) (t.openings.outputPolys) (t.openings.outputPoint) (t.middleValue) i.val) ((t.openings.outputPolys) i))

/-- The input round computes its bounded true-minus-sent scalar discrepancy on one candidate. -/
def inputDiscrepancy {p : ℕ} (x : E) (output : Fin (2 ^ (p + 4)) → Fin 25 → E)
    (q : Witness p) (t : Transcript E p) (i : Fin (10)) : RootEvaluator 2 :=
  (residualEvaluator (Executable.inputSummand q t)
    ⟨⟨inputPolynomial q t, (MvPolynomial.mem_restrictDegree_iff_degreeOf_le _ _).mpr
      (inputPolynomial_degree q t)⟩, fun z => (Executable.inputSummand_eq _ _ z).trans (inputPolynomial_eval _ _ z).symm⟩ i (t.openings.inputPoint)).sub
    (sentEvaluator 2 ((fun _ => Sumcheck.compressedOps 1) i) (Erased.mk (Sumcheck.compressedModel 1))
      (runningValue (fun _ => Sumcheck.compressedOps 1) (t.openings.inputPolys) (t.openings.inputPoint) ((claimAt x output t (Fin.last 12)).value) i.val) ((t.openings.inputPolys) i))

/-- An authored pack escape lies in its prefix-fixed executable discrepancy-root event. -/
theorem prefix_pack_escape_subset {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (d : Fin 12) (i : Fin (p+1)) (history : List (List E)) (after : Cut)
    (hlen : history.length = layerOffset p d+2+2*i.val+1)
    (source : (cuts p)[history.length]? = some (.pack d i.val))
    (target : (cuts p)[history.length+1]? = some after)
    (boundary : ∀ t, cutHolds x output q t after → cutHolds x output q t (.pack d (i.val+1)))
    (canonical : Transcript E p) (authored : history <+: transcriptMessages canonical)
    (r : E) (escape : ¬ prefixClaim x output history q ∧
      prefixClaim x output (history ++ [[r]]) q) :
    (packDiscrepancy x output q d canonical i).Bad r := by
  classical
  have eval (t : Transcript E p) :
      (fun r => MvPolynomial.eval r (packPolynomial q d (claimAt x output t d.castSucc) (t.layers d).point)) =
        packSummand q d (claimAt x output t d.castSucc) (t.layers d).point :=
    funext (packPolynomial_eval _ _ _ _)
  unfold packDiscrepancy
  apply prefix_encoded_residual_escape x output q history (.pack d i.val) after source target
    (fun t => packPolynomial q d (claimAt x output t d.castSucc) (t.layers d).point)
    (fun t => packOps (claimAt x output t d.castSucc).point)
    (fun t i => cofactorModel ((claimAt x output t d.castSucc).point i))
    (fun t => (t.layers d).packPolys) (fun t => (t.layers d).packPoint)
    (fun t => polyEval (t.layers d).product (t.layers d).point) (MiddleHolds x q)
    i (layerOffset p d+2) hlen (pack_round_reads d)
    _ _ _ _ _ (fun t => Executable.packSummand q d (claimAt x output t d.castSucc) (t.layers d).point)
    (fun t z => (Executable.packSummand_eq _ _ _ _ z).trans (packPolynomial_eval _ _ _ _ z).symm) canonical authored (by decide) r escape
  · intro t j
    exact packPolynomial_degree _ _ _ _ j
  · intro t
    simp only [eval]
    rfl
  · intro t good
    simpa only [cutHolds, eval] using boundary t good
  · intro t good
    exact (good.1 d).2.1
  · intro t u ht hu
    have hc := prefix_claimAt_fixed x output t u history ht hu d (by omega)
    have hs := prefix_layer_point_fixed t u history ht hu d (by omega)
    have hp := prefix_product_fixed t u history ht hu d (by omega)
    exact ⟨prefix_MiddleHolds_fixed x q t u history ht hu (by
      have : p+11 ≤ layerOffset p d := by unfold layerOffset; omega
      omega), by rw [hc, hs], by rw [hp, hs], by rw [hc]⟩


/-- An authored position escape lies in its prefix-fixed executable discrepancy-root event. -/
theorem prefix_position_escape_subset {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (d : Fin 12) (i : Fin 11) (history : List (List E))
    (hlen : history.length = layerOffset p d+(2*p+4)+2*i.val+1)
    (source : (cuts p)[history.length]? = some (.position d i.val))
    (target : (cuts p)[history.length+1]? = some (.position d (i.val+1)))
    (canonical : Transcript E p) (authored : history <+: transcriptMessages canonical)
    (r : E) (escape : ¬ prefixClaim x output history q ∧
      prefixClaim x output (history ++ [[r]]) q) :
    (positionDiscrepancy x output q d canonical i).Bad r := by
  classical
  have eval (t : Transcript E p) :
      (fun r => MvPolynomial.eval r (positionPolynomial q d (claimAt x output t d.castSucc) (t.layers d))) =
        positionSummand q d (claimAt x output t d.castSucc) (t.layers d) :=
    funext (positionPolynomial_eval _ _ _ _)
  unfold positionDiscrepancy
  apply prefix_encoded_residual_escape x output q history (.position d i.val) (.position d (i.val+1))
    source target (fun t => positionPolynomial q d (claimAt x output t d.castSucc) (t.layers d))
    (fun _ _ => Sumcheck.compressedOps 2) (fun _ _ => Sumcheck.compressedModel 2)
    (fun t => (t.layers d).positionPolys) (fun t => (t.layers d).positionPoint)
    (fun t => roundsEnd (packOps (claimAt x output t d.castSucc).point) (t.layers d).packPolys (t.layers d).packPoint
      (polyEval (t.layers d).product (t.layers d).point)) (MiddleHolds x q)
    i (layerOffset p d+(2*p+4)) hlen (position_round_reads d)
    _ _ _ _ _ (fun t => Executable.positionSummand q d (claimAt x output t d.castSucc) (t.layers d))
    (fun t z => (Executable.positionSummand_eq _ _ _ _ z).trans (positionPolynomial_eval _ _ _ _ z).symm) canonical authored (by decide) r escape
  · intro t j
    exact positionPolynomial_degree _ _ _ _ j
  · intro t
    simp only [eval]
    rfl
  · intro t good
    simpa only [cutHolds, eval] using good
  · intro t good
    exact (good.1 d).2.2.1
  · intro t u ht hu
    have hc := prefix_claimAt_fixed x output t u history ht hu d (by omega)
    have hs := prefix_layer_point_fixed t u history ht hu d (by omega)
    have hp := prefix_product_fixed t u history ht hu d (by omega)
    obtain ⟨hpolys, hpoint⟩ := prefix_pack_data_fixed t u history ht hu d (by omega)
    refine ⟨prefix_MiddleHolds_fixed x q t u history ht hu (by
      have : p+11 ≤ layerOffset p d := by unfold layerOffset; omega
      omega), ?_, ?_, rfl⟩
    · simp only [positionPolynomial, hc, hs, hpoint]
    · rw [hpolys, hpoint, hp, hs, hc]


/-- An authored word escape lies in its prefix-fixed executable discrepancy-root event. -/
theorem prefix_word_escape_subset {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (i : Fin 6) (history : List (List E)) (after : Cut)
    (hlen : history.length = wordOffset p+2*i.val+1)
    (source : (cuts p)[history.length]? = some (.word i.val))
    (target : (cuts p)[history.length+1]? = some after)
    (boundary : ∀ t, cutHolds x output q t after → cutHolds x output q t (.word (i.val+1)))
    (canonical : Transcript E p) (authored : history <+: transcriptMessages canonical)
    (r : E) (escape : ¬ prefixClaim x output history q ∧
      prefixClaim x output (history ++ [[r]]) q) :
    (wordDiscrepancy x q canonical i).Bad r := by
  classical
  have eval (t : Transcript E p) :
      (fun r => MvPolynomial.eval r (wordPolynomial x q t)) = wordSummand x q t :=
    funext (wordPolynomial_eval _ _ _)
  unfold wordDiscrepancy
  apply prefix_encoded_residual_escape x output q history (.word i.val) after source target
    (wordPolynomial x q) (fun _ _ => Sumcheck.compressedOps 1)
    (fun _ _ => Sumcheck.compressedModel 1) (fun t => t.openings.outputPolys) (fun t => t.openings.outputPoint)
    Transcript.middleValue (fun t => ClaimHolds q (Fin.last 12) (claimAt x output t (Fin.last 12)))
    i (wordOffset p) hlen word_round_reads
    _ _ _ _ _ (fun t => wordSummand x q t)
    (fun t z => (wordPolynomial_eval _ _ _ z).symm) canonical authored (by decide) r escape
  · exact wordPolynomial_degree x q
  · intro t
    simp only [eval]
    rfl
  · intro t good
    simpa only [cutHolds, eval] using boundary t good
  · intro t good
    exact good.2.1
  · intro t u ht hu
    have hc := prefix_final_claim_fixed x output t u history ht hu (by omega)
    obtain ⟨hi, hs, hl, hm⟩ := prefix_header_fixed t u history ht hu (by
      have : p+11 ≤ wordOffset p := by unfold wordOffset; omega
      omega)
    refine ⟨by rw [hc], ?_, hm, rfl⟩
    have hw : middleWord x q t = middleWord x q u := by
      funext slot
      change mle _ t.instancePoint = mle _ u.instancePoint
      rw [hi]
    simp only [wordPolynomial, hs, hl, hw]


/-- An authored input escape lies in its prefix-fixed executable discrepancy-root event. -/
theorem prefix_input_escape_subset {p : Nat}
    (x : E) (output : Fin (2^(p+4)) → Fin 25 → E) (q : Witness p)
    (i : Fin 10) (history : List (List E)) (after : Cut)
    (hlen : history.length = inputOffset p+2*i.val+1)
    (source : (cuts p)[history.length]? = some (.input i.val))
    (target : (cuts p)[history.length+1]? = some after)
    (boundary : ∀ t, cutHolds x output q t after → cutHolds x output q t (.input (i.val+1)))
    (canonical : Transcript E p) (authored : history <+: transcriptMessages canonical)
    (r : E) (escape : ¬ prefixClaim x output history q ∧
      prefixClaim x output (history ++ [[r]]) q) :
    (inputDiscrepancy x output q canonical i).Bad r := by
  classical
  have eval (t : Transcript E p) :
      (fun r => MvPolynomial.eval r (inputPolynomial q t)) = inputSummand q t :=
    funext (inputPolynomial_eval _ _)
  unfold inputDiscrepancy
  apply prefix_encoded_residual_escape x output q history (.input i.val) after source target
    (inputPolynomial q) (fun _ _ => Sumcheck.compressedOps 1)
    (fun _ _ => Sumcheck.compressedModel 1) (fun t => t.openings.inputPolys) (fun t => t.openings.inputPoint)
    (fun t => (claimAt x output t (Fin.last 12)).value)
    (fun t => t.openings.outputValue = mle (middleWord x q t) t.openings.outputPoint)
    i (inputOffset p) hlen input_round_reads
    _ _ _ _ _ (fun t => Executable.inputSummand q t)
    (fun t z => (Executable.inputSummand_eq _ _ z).trans (inputPolynomial_eval _ _ z).symm) canonical authored (by decide) r escape
  · exact inputPolynomial_degree q
  · intro t
    simp only [eval]
    rfl
  · intro t good
    simpa only [cutHolds, eval] using boundary t good
  · intro t good
    exact good.2.2.2.1
  · intro t u ht hu
    have hc := prefix_final_claim_fixed x output t u history ht hu (by unfold inputOffset at hlen; omega)
    have hl := prefix_layer_fixed t u history ht hu (Fin.last 11) (by
      dsimp only [layerOffset, inputOffset, wordOffset, Fin.val_last] at *
      omega)
    exact ⟨prefix_word_opening_fixed x q t u history ht hu (by omega),
      by simp only [inputPolynomial, hl], by rw [hc], rfl⟩


end LeanVmSecurity.Keccak.Gkr
