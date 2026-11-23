/-
  Recursion.Bounded.IdealBounds

  The four games' ideal advantages, bounded through the transfer from stored bits.
-/

import Recursion.Bounded.Converse
import Recursion.Salted.Advice
import Recursion.Aggregation

/-!
# The ideal advantages

An adversary against a random permutation (`IdealAdversary`) is a first stage (`store`) and a
second stage (`compute`) of the experiment with stored bits (`adviceExperiment`), its queries
asked of the experiment's permutation (`secondStage`). Its calls are answered by pure values, so
the experiment is a uniform draw of the permutation and the salt followed by a determined value;
on a draw where the adversary's output wins a game at the permutation, the experiment's records
are that output, within the check's evaluations, and they win the game at the answers the check
recorded (`won_log`). So the ideal advantage is at most the experiment's probability
(`idealAdvantage_le_experiment`), which `saltedLocalGamesAdvice` bounds.

**The bounds** (`idealAdvantage_collision_le`, `idealAdvantage_challenge_le`): at most `queries`
queries and `storedBits` bits, `2 · birthday + storedData` for collisions, and
`2 · (queries · error + 7 · birthday) + storedData` for the three challenge games at their errors
`proofError`, `batchingError` and `membershipError`.
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Rpm
open Recursion Recursion.Salted Recursion.Rpm
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Pure runs -/

theorem simulateQ_pure_of {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) (g : QueryImpl spec Id)
    (h : ∀ t, impl t = pure (g t)) {α : Type} (X : OracleComp spec α) :
    simulateQ impl X = pure (simulateQ g X : Id α) := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure]
    rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, h, pure_bind, ih]
    rfl

theorem absorbWith_pure {m : Type → Type} [Monad m] [LawfulMonad m] (g : KeccakState → KeccakState) :
    ∀ (n : ℕ) (state : KeccakState) (data : List UInt8),
      absorbWith (m := m) (fun s ↦ pure (g s)) n state data =
        pure (Id.run (absorbWith (m := Id) (fun s ↦ pure (g s)) n state data))
  | 0, _, _ => rfl
  | n + 1, state, data => by
    simp only [absorbWith, absorbBlockWith, pure_bind]
    exact absorbWith_pure g n _ _

theorem keccak256With_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    (g : KeccakState → KeccakState) (d : List UInt8) :
    keccak256With (m := m) (fun s ↦ pure (g s)) d =
      pure (Id.run (keccak256With (m := Id) (fun s ↦ pure (g s)) d)) := by
  unfold keccak256With
  rw [absorbWith_pure, pure_bind]
  rfl

theorem keccakCallsOverPermutation_pure (π : Equiv.Perm KeccakState) (t : KeccakCalls.Domain) :
    keccakCallsOverPermutation π t = pure (detImpl (⇑π) t) := by
  rcases t with x | s
  · exact keccak256With_pure _ x
  · rfl

/-! ## The ideal adversary in the experiment with stored bits -/

/-- A query to the permutation, asked of the experiment's oracles. -/
def embedPermutation : QueryImpl (Common.permutationOracleSpec KeccakState)
    (OracleComp Common.RandomPermutationOracles) :=
  fun q ↦ liftM (Common.RandomPermutationOracles.query (.inr q))

/-- **The ideal adversary's second stage** in the experiment with stored bits. -/
def secondStage {G : SaltedGuest} {queries : ℝ≥0∞} {S : ℕ} (adv : IdealAdversary G queries S) :
    BitVec S → Salt × Digest → OracleComp Common.RandomPermutationOracles Records :=
  fun a x ↦ simulateQ embedPermutation (adv.compute a x)

theorem cost_embedPermutation {α : Type} :
    ∀ (X : OracleComp (Common.permutationOracleSpec KeccakState) α) (Q : ℕ),
      Common.QueryCostAtMost X (fun _ ↦ 1) Q →
        Common.QueryCostAtMost (simulateQ embedPermutation X) Common.permutationCallCost Q := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro Q _; trivial
  | query_bind t k ih =>
    intro Q h
    rw [Common.isWeightBound_query_bind_iff] at h
    have hX : simulateQ embedPermutation
        (liftM ((Common.permutationOracleSpec KeccakState).query t) >>= k) =
        liftM (Common.RandomPermutationOracles.query (.inr t)) >>= fun u ↦
          simulateQ embedPermutation (k u) := by
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query]
      rw [id_map]
      rfl
    rw [hX, Common.isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u _ (h.2 u)⟩

/-- The seed of a salt under `π`. -/
def seedOver (G : SaltedGuest) (π : Equiv.Perm KeccakState) (salt : Salt) : Digest :=
  Id.run (keccak256With (fun s ↦ pure (π s)) (digestBytes salt ++ ivInput G.program))

/-- The ideal adversary's records under `π`. -/
def recordsOver {G : SaltedGuest} {queries : ℝ≥0∞} {S : ℕ} (adv : IdealAdversary G queries S)
    (π : Equiv.Perm KeccakState) (salt : Salt) : Records :=
  Id.run (simulateQ (permutationImpl π) (adv.compute (adv.store π) (salt, seedOver G π salt)))

theorem simulateQ_secondStage {G : SaltedGuest} {queries : ℝ≥0∞} {S : ℕ}
    (adv : IdealAdversary G queries S) (π : Equiv.Perm KeccakState) (salt : Salt) :
    simulateQ (Advice.permutationAnswers π) (seededAdversary G (secondStage adv (adv.store π)) salt) =
      pure (recordsOver adv π salt) := by
  have hq : ∀ x, simulateQ (Advice.permutationAnswers π) (Common.queryPermutation x) =
      pure (π x) := fun x ↦ by
    simp [Common.queryPermutation, Advice.permutationAnswers]
  simp only [seededAdversary, simulateQ_bind, Common.simulateQ_keccak256With, hq]
  rw [keccak256With_pure, pure_bind]
  simp only [secondStage]
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := fun q ↦ pure (permutationImpl π q))
    (fun q ↦ by rcases q with x | y <;> simp [embedPermutation, Advice.permutationAnswers,
      permutationImpl] <;> rfl)]
  rw [simulateQ_pure_of _ (permutationImpl π) (fun _ ↦ rfl)]
  rfl

/-- **The experiment with stored bits for an ideal adversary is a uniform draw** of the permutation
and the salt, followed by the salt, the adversary's records and the check's run on them. -/
theorem adviceExperiment_eq {G : SaltedGuest} {queries : ℝ≥0∞} {S : ℕ}
    (adv : IdealAdversary G queries S) (w : ℕ) (check : Salt → Records → OracleComp KeccakCalls Unit) :
    adviceExperiment G adv.store (secondStage adv) w check =
      (do
        let π ← Advice.uniformPermutation KeccakState
        let salt ← $ᵗ Salt
        pure (salt, recordsOver adv π salt,
          (simulateQ (detImpl ⇑π) (checkWithin G w (check salt) (recordsOver adv π salt)) :
            Id (Unit × Log)))) := by
  unfold adviceExperiment
  refine bind_congr fun π ↦ bind_congr fun salt ↦ ?_
  rw [simulateQ_secondStage, pure_bind,
    simulateQ_pure_of _ (detImpl ⇑π) (keccakCallsOverPermutation_pure π), pure_bind]

/-! ## Probabilities -/

open Classical in
theorem uniformProbability_eq_card {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
    uniformProbability P = (Finset.univ.filter P).card / Fintype.card α := by
  unfold uniformProbability
  dsimp only
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator, Set.mem_ofPred_eq, Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- **The ideal advantage's probability is at most the experiment's.** -/
theorem idealAdvantage_le_experiment (game : LocalGame) {G : SaltedGuest} {queries : ℝ≥0∞} {S : ℕ}
    (adv : IdealAdversary G queries S) :
    Pr[draw : Equiv.Perm KeccakState × Salt |
        ∃ output ∈ adv.output draw.1 draw.2, game.WonFor G draw.1 draw.2 output] ≤
      Pr{let z ← adviceExperiment G adv.store (secondStage adv) adv.checking
          (fun salt r ↦ game.check G salt r)}[
        z.2.1.evaluations G ≤ adv.checking ∧ game.WonWith (lookH z.2.2.2) (lookF z.2.2.2) G z.1 z.2.1] := by
  classical
  let _ : SampleableType (Equiv.Perm KeccakState) := SampleableType.ofFintype _
  rw [adviceExperiment_eq, uniformProbability_eq_card,
    ← SampleableType.prEvent_uniformSample (α := Equiv.Perm KeccakState × Salt)]
  have hprod : (do
        let π ← Advice.uniformPermutation KeccakState
        let salt ← $ᵗ Salt
        pure (salt, recordsOver adv π salt,
          (simulateQ (detImpl ⇑π) (checkWithin G adv.checking (game.check G salt)
            (recordsOver adv π salt)) : Id (Unit × Log)))) =
      (fun x : Equiv.Perm KeccakState × Salt ↦ (x.2, recordsOver adv x.1 x.2,
          (simulateQ (detImpl ⇑x.1) (checkWithin G adv.checking (game.check G x.2)
            (recordsOver adv x.1 x.2)) : Id (Unit × Log)))) <$>
        ($ᵗ (Equiv.Perm KeccakState × Salt)) := by
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind, map_pure]
    rfl
  rw [hprod, prEvent_map]
  refine prEvent_mono _ _ _ fun x hx ↦ ?_
  obtain ⟨out, hout, hwin⟩ := hx
  have hout' : adv.output x.1 x.2 = some out := hout
  unfold IdealAdversary.output at hout'
  dsimp only at hout'
  split_ifs at hout' with hev
  cases hout'
  refine ⟨hev, ?_⟩
  have hl := won_log game G (⇑x.1) x.2 (recordsOver adv x.1 x.2) hwin
  have hc : checkWithin G adv.checking (fun r ↦ game.check G x.2 r) (recordsOver adv x.1 x.2) =
      withLog (game.check G x.2 (recordsOver adv x.1 x.2)) :=
    ite_eq_left (show (recordsOver adv x.1 x.2).evaluations G ≤ adv.checking from hev)
  dsimp only
  rw [hc]
  exact hl

/-! ## The bounds -/

/-- **The bound of a game's experiment with stored bits** (`SaltedLocalGamesAdvice`). -/
noncomputable def _root_.Recursion.Salted.LocalGame.experimentBound (S : ℕ) (e : ℝ≥0∞) :
    LocalGame → ℝ≥0∞
  | .collision => collisionBound S e
  | .badProofChallenge => zeroTestBound proofError S e
  | .badBatchingChallenge => zeroTestBound batchingError S e
  | .badMembershipChallenge => zeroTestBound membershipError S e

theorem experimentBound_mono (game : LocalGame) (S : ℕ) {e e' : ℝ≥0∞} (h : e ≤ e') :
    game.experimentBound S e ≤ game.experimentBound S e' := by
  cases game <;>
    simp only [LocalGame.experimentBound, collisionBound, zeroTestBound, adviceBound] <;> gcongr

/-- **A game's ideal advantage is at most its experiment's bound.** -/
theorem idealAdvantage_le_experimentBound (game : LocalGame) (G : SaltedGuest) (e S : ℕ)
    (hcond : 6 * (S + 512) * e + e ≤ 2 ^ 590) :
    game.idealAdvantage G e S ≤ game.experimentBound S e := by
  unfold LocalGame.idealAdvantage
  refine iSup_le fun adv ↦ ?_
  have hle : adv.calls + adv.checking ≤ e := by exact_mod_cast adv.queries_le
  have hcond' : 6 * (S + 512) * (adv.calls + adv.checking) + (adv.calls + adv.checking) ≤
      2 ^ 590 := le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hle) hle) hcond
  have h := saltedLocalGamesAdvice G S adv.store (secondStage adv) adv.calls
    (fun a x ↦ cost_embedPermutation _ _ (adv.calls_le a x)) adv.checking hcond'
  have hmono : game.experimentBound S ((adv.calls + adv.checking : ℕ) : ℝ≥0∞) ≤
      game.experimentBound S e := experimentBound_mono game S (by exact_mod_cast hle)
  refine (idealAdvantage_le_experiment game adv).trans (le_trans ?_ hmono)
  cases game
  · exact h.1
  · exact h.2.2.2
  · exact h.2.1
  · exact h.2.2.1

/-- **The transfer's term is within the stored-data term**, at `1 ≤ e` and `(S + 512) e ≤ 2^250`. -/
theorem adviceBound_le_storedData (S e : ℕ) (h1 : 1 ≤ e) (h2 : (S + 512) * e ≤ 2 ^ 250) :
    adviceBound S e ≤ storedData S e := by
  have key : (24 * (S + 512) * e + 6) * 2 ^ 256 + (24 * (S + 512) + 16) * e ^ 2 ≤
      25 * (S + 512) * e * 2 ^ 256 := by
    have he : e ≤ 2 ^ 241 := by nlinarith
    have hA : 512 ≤ (S + 512) * e := by nlinarith
    have h3 : (24 * (S + 512) + 16) * e ^ 2 ≤ 25 * ((S + 512) * e) * 2 ^ 241 := by
      calc (24 * (S + 512) + 16) * e ^ 2 ≤ 25 * (S + 512) * e ^ 2 := by gcongr; omega
        _ = 25 * ((S + 512) * e) * e := by ring
        _ ≤ 25 * ((S + 512) * e) * 2 ^ 241 := by gcongr
    nlinarith
  unfold adviceBound storedData
  rw [two_inv_pow_eq_mul 256 256, show 256 + 256 = 512 from rfl]
  calc (24 * ((S : ℝ≥0∞) + 512) * e + 6) * (2 ^ 256 * 2⁻¹ ^ 512) +
        (24 * ((S : ℝ≥0∞) + 512) + 16) * (e : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 512 =
      ((24 * ((S : ℝ≥0∞) + 512) * e + 6) * 2 ^ 256 + (24 * ((S : ℝ≥0∞) + 512) + 16) * e ^ 2) *
        2⁻¹ ^ 512 := by ring
    _ ≤ (25 * ((S : ℝ≥0∞) + 512) * e * 2 ^ 256) * 2⁻¹ ^ 512 := by gcongr; exact_mod_cast key
    _ = 25 * ((S : ℝ≥0∞) + 512) * e * (2 ^ 256 * 2⁻¹ ^ 512) := by ring

/-- **The collision game's ideal advantage**: at most `2 · birthday + storedData`. -/
theorem idealAdvantage_collision_le (G : SaltedGuest) (e S : ℕ) (h1 : 1 ≤ e)
    (h2 : (S + 512) * e ≤ 2 ^ 250) :
    LocalGame.collision.idealAdvantage G e S ≤ 2 * birthday e + storedData S e := by
  have hcond : 6 * (S + 512) * e + e ≤ 2 ^ 590 := by
    have : e ≤ (S + 512) * e := Nat.le_mul_of_pos_left _ (by omega)
    have h7 : 7 * 2 ^ 250 ≤ 2 ^ 253 := by norm_num
    calc 6 * (S + 512) * e + e ≤ 2 ^ 253 := by rw [mul_assoc]; omega
      _ ≤ 2 ^ 590 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  refine (idealAdvantage_le_experimentBound .collision G e S hcond).trans ?_
  have ha := adviceBound_le_storedData S e h1 h2
  simp only [LocalGame.experimentBound, collisionBound, birthday]
  calc 2 * (e : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 + 2 * (e : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 508 + adviceBound S e ≤
      2 * (e : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 + 2 * (e : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 508 + storedData S e := by
        gcongr
    _ = 2 * ((e : ℝ≥0∞) ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 508)) + storedData S e := by ring

/-- **The error of a challenge game**: `proofError`, `batchingError`, `membershipError`; nothing
for collisions. -/
noncomputable def _root_.Recursion.Salted.LocalGame.error : LocalGame → ℝ≥0∞
  | .collision => 0
  | .badProofChallenge => proofError
  | .badBatchingChallenge => batchingError
  | .badMembershipChallenge => membershipError

/-- **A challenge game's ideal advantage**: at most `2 · (e · error + 7 · birthday) + storedData`. -/
theorem idealAdvantage_challenge_le (game : LocalGame) (G : SaltedGuest) (e S : ℕ) (h1 : 1 ≤ e)
    (h2 : (S + 512) * e ≤ 2 ^ 250) (hg : game ≠ .collision) :
    game.idealAdvantage G e S ≤ 2 * (e * game.error + 7 * birthday e) + storedData S e := by
  have hcond : 6 * (S + 512) * e + e ≤ 2 ^ 590 := by
    have : e ≤ (S + 512) * e := Nat.le_mul_of_pos_left _ (by omega)
    have h7 : 7 * 2 ^ 250 ≤ 2 ^ 253 := by norm_num
    calc 6 * (S + 512) * e + e ≤ 2 ^ 253 := by rw [mul_assoc]; omega
      _ ≤ 2 ^ 590 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  refine (idealAdvantage_le_experimentBound game G e S hcond).trans ?_
  have ha := adviceBound_le_storedData S e h1 h2
  have key : ∀ δ : ℝ≥0∞, zeroTestBound δ S e ≤ 2 * (e * δ + 7 * birthday e) + storedData S e := by
    intro δ
    simp only [zeroTestBound, birthday]
    calc 2 * (e : ℝ≥0∞) * δ + 14 * (e : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 + 2 * (e : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 508 +
          adviceBound S e ≤
        2 * (e : ℝ≥0∞) * δ + 14 * (e : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 + 14 * (e : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 508 +
          storedData S e := by gcongr; norm_num
      _ = 2 * (e * δ + 7 * ((e : ℝ≥0∞) ^ 2 * (2⁻¹ ^ 256 + 2⁻¹ ^ 508))) + storedData S e := by ring
  cases game
  · exact absurd rfl hg
  · exact key _
  · exact key _
  · exact key _

end Recursion.Bounded
