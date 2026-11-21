/-
  Recursion.Salted.Chain.Advice

  Awareness at the chain reading against an ideal permutation with advice:
  `ChainBoundsWithinAdvice`, `SaltedChainEventsAdvice` and `SaltedChainAwarenessAdvice`, proved.
-/

import Recursion.Salted.Chain.Preset
import Recursion.Salted.Advice

/-!
# Awareness at the chain reading with advice

**The game as one computation, with the record** (`loggedSaltedGame G w chk B`): a uniform salt,
drawn by coins, then the preset program (`presetProg`): the second stage on the salt and its seed
with its queries recorded, and the check within `w` evaluations, all over `π`. Its outcome holds
the second stage's transcript, so the chain reading is an event of the outcome. It calls `π` and
`π⁻¹` at most `Q + w` times (`cost_loggedSaltedGame`). Against the lazy permutation from a list
`E₀` it is the preset experiment with records (`prEvent_presetRun_loggedSaltedGame`), and against
a uniform permutation with advice the experiment with advice and records
(`adviceRun_loggedSaltedGame`).

**The bound** (`saltedChainEventsAdvice`): the transfer (`adviceTransfer`) at `γ = 2^-256`,
`P = 6(S + 512)e` and `q = e = Q + w`, from the bound from preset edges
(`saltedChainEventsPreset`), gives twice it plus `2·2^-256`, which `chainBoundsWithinAdvice` puts
within `chainAdviceBound S e`.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open Common (RandomPermutationOracles PermutationEdges queryPermutation
  lazyRandomPermutationOracles)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The game with the record -/

/-- **The salted game as one computation, with the second stage's record**: a uniform salt, then
the second stage on the salt and its seed, its queries recorded, and the check within `w`
evaluations of its records, over `π`. -/
def loggedSaltedGame (G : SaltedGuest) (w : ℕ)
    (chk : Salt → Records → OracleComp KeccakCalls Unit)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) :
    OracleComp RandomPermutationOracles (Salt × (Records × Unit × Log) × PermutationTranscript) := do
  let salt ← liftComp ($ᵗ Salt) RandomPermutationOracles
  let z ← presetProg G B w chk salt
  pure (salt, z)

/-- **The game's calls**: at most `Q + w` calls of `π` and `π⁻¹`. -/
theorem cost_loggedSaltedGame {G : SaltedGuest}
    {chk : Salt → Records → OracleComp KeccakCalls Unit} (hshape : CheckShape G chk) {w : ℕ}
    (hw : seedBlocks G ≤ w) {B : Salt × Digest → OracleComp RandomPermutationOracles Records}
    {Q : ℕ} (hB : ∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) :
    Common.QueryCostAtMost (loggedSaltedGame G w chk B) Common.permutationCallCost (Q + w) := by
  have hV : ∀ salt r, Common.QueryCostAtMost (checkOver G w chk salt r)
      Common.permutationCallCost (w - seedBlocks G) := fun salt r ↦ by
    refine Common.isWeightBound_simulateQ _ _ _ cost_keccakCallsOverQueryPermutation ?_
    unfold checkWithin
    split
    · exact Recursion.Rpm.cost_withLog _ ((hshape.cost salt r).mono (by omega))
    · trivial
  have h : Common.QueryCostAtMost (loggedSaltedGame G w chk B) Common.permutationCallCost
      (0 + ((seedBlocks G + Q + (w - seedBlocks G)) + 0)) := by
    refine (cost_liftComp _).bind fun salt ↦ ?_
    refine Common.QueryCostAtMost.bind ?_ fun _ ↦ trivial
    unfold presetProg
    refine (cost_withTranscript (cost_seededAdversary G hB salt)).bind fun z ↦ ?_
    exact (isQueryBound_map_iff _ _ _ _ _).mpr (hV salt z.1)
  exact h.mono (by omega)

/-- **The game against the lazy permutation from a list is the preset experiment with records.** -/
theorem run'_lazy_loggedSaltedGame (G : SaltedGuest) (w : ℕ)
    (chk : Salt → Records → OracleComp KeccakCalls Unit)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records)
    (E₀ : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (loggedSaltedGame G w chk B)).run' E₀ =
      presetLoggedExperiment G E₀ B w chk := by
  rw [presetLoggedExperiment_eq]
  unfold loggedSaltedGame
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    QueryImpl.simulateQ_liftComp_left_eq_of_apply lazyRandomPermutationOracles
      (fun n ↦ (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
        StateT (PermutationEdges KeccakState) ProbComp (Fin (n + 1)))) (fun _ ↦ rfl),
    run_simulateQ_coins, bind_map_left, map_bind]
  refine bind_congr fun salt ↦ ?_
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind,
    map_pure]

/-- **The game from preset edges is the preset experiment with records**, for a consistent list. -/
theorem prEvent_presetRun_loggedSaltedGame (G : SaltedGuest) (w : ℕ)
    (chk : Salt → Records → OracleComp KeccakCalls Unit)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records)
    {E₀ : PermutationEdges KeccakState} (hE : Common.IsPartialPerm E₀)
    (p : Salt × (Records × Unit × Log) × PermutationTranscript → Prop) :
    Pr{let z ← Advice.presetRun E₀ (loggedSaltedGame G w chk B)}[p z] =
      Pr{let z ← presetLoggedExperiment G E₀ B w chk}[p z] := by
  rw [← Advice.lazyEagerAgree_of E₀ hE, lazyPermutationOracles_keccak, run'_lazy_loggedSaltedGame]

/-- **The game with advice is the experiment with advice and records.** -/
theorem adviceRun_loggedSaltedGame (G : SaltedGuest) (w : ℕ) {S : ℕ}
    (f : Equiv.Perm KeccakState → BitVec S)
    (A : BitVec S → Salt × Digest → OracleComp RandomPermutationOracles Records)
    (chk : Salt → Records → OracleComp KeccakCalls Unit) :
    Advice.adviceRun f (fun a ↦ loggedSaltedGame G w chk (A a)) =
      adviceLoggedExperiment G f A w chk := by
  unfold Advice.adviceRun adviceLoggedExperiment
  refine bind_congr fun π ↦ ?_
  unfold loggedSaltedGame presetProg checkOver
  rw [simulateQ_bind, QueryImpl.simulateQ_liftComp_left_eq_of_apply (Advice.permutationAnswers π)
    (fun n ↦ (unifSpec.query n : ProbComp (Fin (n + 1)))) (fun _ ↦ rfl), simulateQ_coins]
  refine bind_congr fun salt ↦ ?_
  simp only [simulateQ_bind, simulateQ_map, ← QueryImpl.simulateQ_compose,
    answers_comp_keccakCallsOverQueryPermutation, map_bind, Functor.map_map, bind_pure_comp]

/-! ## The bound -/

/-- **The bound from preset edges, transferred, is within the bound with advice.** -/
theorem chainBoundsWithinAdvice : ChainBoundsWithinAdvice := by
  intro S e hSe
  have h := twice_presetBadBound_le S e hSe
  calc 2 * (chainAwarenessBound (e : ℝ≥0∞) +
          presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞)) + 2 * 2⁻¹ ^ 256
      = 2 * chainAwarenessBound (e : ℝ≥0∞) +
          (2 * presetBadBound ((6 * (S + 512) * e : ℕ) : ℝ≥0∞) (e : ℝ≥0∞) +
            2 * 2⁻¹ ^ 256) := by ring
    _ ≤ 2 * chainAwarenessBound (e : ℝ≥0∞) + adviceBound S e := add_le_add le_rfl h
    _ = chainAdviceBound S e := by
        simp only [chainAwarenessBound, chainAdviceBound, zeroTestBound]
        ring

/-- **The events of a proof at the chain reading, with advice.** -/
theorem saltedChainEventsAdvice : SaltedChainEventsAdvice := by
  intro G S f A Q hA w hcond
  set E : Salt × (Records × Unit × Log) × PermutationTranscript → Prop := fun z ↦
    z.2.1.1.evaluations G ≤ w ∧
      QueriedEventsWith (chainAnswers z.2.1.2.2 z.2.2) (lookF z.2.1.2.2) G z.1
        (fun seed ↦ chainList seed z.2.2) z.2.1.1.proofs
  by_cases hw : seedBlocks G ≤ w
  swap
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz ↦ ?_) bot_le
    have := seedBlocks_le_evaluations G z.2.1.1
    have := hz.1
    omega
  have hSe : (S + 512) * (Q + w) ≤ 2 ^ 990 := by
    have h6 : (S + 512) * (Q + w) ≤ 6 * (S + 512) * (Q + w) := by
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    exact h6.trans ((Nat.le_add_right _ _).trans
      (hcond.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  let Adv := {B : Salt × Digest → OracleComp RandomPermutationOracles Records //
    ∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q}
  have h := Advice.adviceTransfer KeccakState Adv (Salt × (Records × Unit × Log) ×
      PermutationTranscript)
    (fun B ↦ loggedSaltedGame G w (proofCheck G) B.1) E (Q + w) (6 * (S + 512) * (Q + w)) S
    (chainAwarenessBound ((Q + w : ℕ) : ℝ≥0∞) +
      presetBadBound ((6 * (S + 512) * (Q + w) : ℕ) : ℝ≥0∞) ((Q + w : ℕ) : ℝ≥0∞))
    ((2 : ℝ)⁻¹ ^ 256)
    (fun B ↦ by rw [permutationCost_keccak]; exact cost_loggedSaltedGame (checkShape_proof G) hw B.2)
    (fun E₀ hE₀ hlen B ↦
      (prEvent_presetRun_loggedSaltedGame G w (proofCheck G) B.1 hE₀ E).trans_le
        (saltedChainEventsPreset G E₀ _ hE₀ hlen B.1 Q B.2 w (by omega)))
    (by positivity) (by rw [logb_two_inv_pow]; push_cast; ring_nf; rfl) f
    (fun a ↦ ⟨A a, hA a⟩)
  rw [adviceRun_loggedSaltedGame, ofReal_two_inv_pow] at h
  exact h.trans (chainBoundsWithinAdvice S (Q + w) hSe)

/-- **Awareness at the chain reading, with advice.** -/
theorem saltedChainAwarenessAdvice : SaltedChainAwarenessAdvice := by
  intro G S f A Q hA w hcond
  refine le_trans (prEvent_mono _ _ _ ?_) (saltedChainEventsAdvice G S f A Q hA w hcond)
  rintro z ⟨hz, σ, hσ, p, hp, d, hd, h⟩
  exact ⟨hz, σ, hσ, p, hp, d, hd, h.elim Or.inl fun h ↦ Or.inr (Or.inl h)⟩

end Recursion.Salted
