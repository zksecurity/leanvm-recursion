/-
  Recursion.Salted.Chain.Ideal

  Awareness at the chain reading against an ideal permutation, without advice:
  `SaltedChainEventsRpm` and `SaltedChainAwarenessRpm`, proved.
-/

import Recursion.Salted.Chain.Agree
import Recursion.Salted.Preset.Rooted

/-!
# Awareness at the chain reading without advice

When the two readings agree (`ReadingsAgree`), the chains' answers are the answers the experiment
saw (`chainAnswers_eq_seenAnswers`), and the list of the chains holds the list read off the
queries (`queriedListInChainList`), so an event at the chain reading is an event of
`saltedQueriedEvents_le` at the list of the chains. The readings disagree with probability at most
`8(Q + w)²·2^-512` (`prEvent_runAdversaryThen_disagree_le`, from `chainReadingAgrees`), which with
the bound at the extractor's reading makes `chainAwarenessBound` (`chainBound_le`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open Common (RandomPermutationOracles)
open OracleComp OracleSpec
open scoped ENNReal

/-- **The two readings agree** on a transcript: the same members under every seed and the same
answers. -/
def ReadingsAgree (T : PermutationTranscript) : Prop :=
  (∀ seed x, x ∈ chainList seed T ↔ x ∈ queriedList seed T) ∧
    lookupEvaluation (chainEvaluations T) = lookupEvaluation (keccakEvaluationsOfTranscript T)

theorem chainAnswers_eq_seenAnswers {T : PermutationTranscript} (h : ReadingsAgree T) (ℓ : Log) :
    chainAnswers ℓ T = seenAnswers ℓ T := by
  unfold chainAnswers seenAnswers
  rw [h.2]

theorem chainAgreementBound_mono {a b : ℝ≥0∞} (h : a ≤ b) :
    chainAgreementBound a ≤ chainAgreementBound b := by
  unfold chainAgreementBound
  gcongr

/-- **The readings disagree rarely in the random-permutation experiment**: for an adversary of at
most `N` calls of `π` and `π⁻¹` and any computation after it. -/
theorem prEvent_runAdversaryThen_disagree_le {α β : Type}
    (A : OracleComp RandomPermutationOracles α) (N : ℕ)
    (hA : Common.QueryCostAtMost A Common.permutationCallCost N)
    (V : α → OracleComp KeccakCalls β) :
    Pr{let z ← Rpm.runAdversaryThen A V}[¬ ReadingsAgree z.2] ≤ chainAgreementBound N := by
  unfold Rpm.runAdversaryThen
  refine (prEvent_bind_le_of_step _ _ (fun z : (α × β) × PermutationTranscript ↦
      ¬ ReadingsAgree z.2) (fun p : α × (Common.PermutationEdges KeccakState ×
        PermutationTranscript) ↦ ¬ ReadingsAgree p.2.2) (b := 0)
    (chainReadingAgrees α A N hA) fun p _ ↦ ?_).trans (by rw [add_zero])
  rcases p with ⟨z, perms, T⟩
  by_cases hT : ReadingsAgree T
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hy' ↦ ?_) bot_le
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨v, -, rfl⟩ := hy
    exact hy' hT
  · simp only [hT, not_false_eq_true, ind_of, add_zero]
    exact prEvent_le_one ..

/-- **The bound's arithmetic**: the bound at the extractor's reading and the readings'
disagreement make at most `chainAwarenessBound e`. -/
theorem chainBound_le (e : ℝ≥0∞) :
    idealAwarenessBound e + chainAgreementBound e ≤ chainAwarenessBound e := by
  unfold idealAwarenessBound chainAgreementBound chainAwarenessBound
  have h : 8 * e ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 512 ≤ e ^ 2 * 2⁻¹ ^ 508 := by
    have e1 : (2 : ℝ≥0∞)⁻¹ ^ 512 = 2⁻¹ ^ 508 * 2⁻¹ ^ 4 := by rw [← pow_add]
    rw [e1]
    calc 8 * e ^ 2 * (2⁻¹ ^ 508 * 2⁻¹ ^ 4) = e ^ 2 * 2⁻¹ ^ 508 * (8 * 2⁻¹ ^ 4) := by ring
      _ ≤ e ^ 2 * 2⁻¹ ^ 508 * 1 := by
          gcongr
          calc (8 : ℝ≥0∞) * 2⁻¹ ^ 4 ≤ 2 ^ 4 * 2⁻¹ ^ 4 := by gcongr; norm_num
            _ = 1 := two_pow_mul_two_inv_pow 4
      _ = e ^ 2 * 2⁻¹ ^ 508 := mul_one _
  calc e * proofError + 10 * e ^ 2 * 2⁻¹ ^ 256 + e ^ 2 * 2⁻¹ ^ 508 + 8 * e ^ 2 * 2⁻¹ ^ 512
      ≤ e * proofError + 10 * e ^ 2 * 2⁻¹ ^ 256 + e ^ 2 * 2⁻¹ ^ 508 + e ^ 2 * 2⁻¹ ^ 508 :=
        add_le_add le_rfl h
    _ = e * proofError + 10 * e ^ 2 * 2⁻¹ ^ 256 + 2 * e ^ 2 * 2⁻¹ ^ 508 := by ring

/-- **The events of a proof at the chain reading**, for every list that holds the chain list and
any adversary output: the chain reading's events are those at the list of the chains with the
answers the experiment saw, unless the readings disagree. -/
theorem saltedChainEventsRpm : SaltedChainEventsRpm := by
  intro G B Q hB w salt
  by_cases hw : seedBlocks G ≤ w
  swap
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ ⟨hz, _⟩ ↦ ?_) bot_le
    have := seedBlocks_le_evaluations G z.1.1
    omega
  have h1 := saltedQueriedEvents_le (fun _ T seed ↦ chainList seed T)
    (fun _ T seed x hx ↦ queriedListInChainList seed T x hx) G B Q hB w salt
  have h2 := prEvent_runAdversaryThen_disagree_le (seededAdversary G B salt) (seedBlocks G + Q)
    (cost_seededAdversary G hB salt) (checkWithin G w (proofCheck G salt))
  have h2' : chainAgreementBound ((seedBlocks G + Q : ℕ) : ℝ≥0∞) ≤
      chainAgreementBound ((Q + w : ℕ) : ℝ≥0∞) :=
    chainAgreementBound_mono (by exact_mod_cast (show seedBlocks G + Q ≤ Q + w by omega))
  calc Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
        z.1.1.evaluations G ≤ w ∧
          QueriedEventsWith (chainAnswers z.1.2.2 z.2) (lookF z.1.2.2) G salt
            (fun seed ↦ chainList seed z.2) z.1.1.proofs]
      ≤ Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
          (z.1.1.evaluations G ≤ w ∧
            QueriedEventsWith (seenAnswers z.1.2.2 z.2) (lookF z.1.2.2) G salt
              (fun seed ↦ chainList seed z.2) z.1.1.proofs) ∨ ¬ ReadingsAgree z.2] := by
        refine prEvent_mono _ _ _ fun z ⟨hz, hev⟩ ↦ ?_
        by_cases hT : ReadingsAgree z.2
        · rw [chainAnswers_eq_seenAnswers hT] at hev
          exact Or.inl ⟨hz, hev⟩
        · exact Or.inr hT
    _ ≤ idealAwarenessBound ((Q + w : ℕ) : ℝ≥0∞) +
          chainAgreementBound ((Q + w : ℕ) : ℝ≥0∞) :=
        (prEvent_or_le _ _ _).trans (add_le_add h1 (h2.trans h2'))
    _ ≤ chainAwarenessBound ((Q + w : ℕ) : ℝ≥0∞) := chainBound_le _

/-- **Awareness at the chain reading, against an ideal permutation.** -/
theorem saltedChainAwarenessRpm : SaltedChainAwarenessRpm := by
  intro G B Q hB w salt
  refine le_trans (prEvent_mono _ _ _ ?_) (saltedChainEventsRpm G B Q hB w salt)
  rintro z ⟨hz, σ, hσ, p, hp, d, hd, h⟩
  exact ⟨hz, σ, hσ, p, hp, d, hd, h.elim Or.inl fun h ↦ Or.inr (Or.inl h)⟩

end Recursion.Salted
