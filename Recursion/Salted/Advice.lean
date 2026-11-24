/-
  Recursion.Salted.Advice

  The salted local games with advice, proved: the transfer from preset edges to advice applied to
  the four games from preset edges.
-/

import Recursion.Advice.Transfer
import Recursion.Salted.Preset.Final
import RecursionStatement.Salted.Advice

/-!
# The four salted games with advice

**The game as one computation** (`saltedGame G w check B`): a uniform salt, drawn by coins, then
the salted program of the second stage `B` on the salt and its seed and of the check within `w`
evaluations, all over `π`. It calls `π` and `π⁻¹` at most `Q + w` times for a second stage of at
most `Q` calls and `seedBlocks G ≤ w` (`cost_saltedGame`): the seed's hash, `Q`, and the check's
remaining `w - seedBlocks G`.

**Its two runs.** Against the lazy permutation from a list `E₀` it is the preset experiment
(`prEvent_presetRun_saltedGame`, with the agreement of the lazy and the eager permutation), and
against a uniform permutation with advice it is the experiment with advice
(`adviceRun_saltedGame`).

**The bounds** (`saltedLocalGamesAdvice`): the transfer (`adviceTransfer`) at `γ = 2^-256`,
`P = 6(S + 512)e` and `q = e`, from the four bounds from preset edges
(`saltedLocalGamesPreset`), gives twice each bound plus `2·2^-256`, which the comparison
(`presetBoundsWithinHypothesis`) puts within the hypothesis's bound. The game as one computation
calls `π` and `π⁻¹` at most `e` times (`cost_saltedGame`): the second stage and the check together,
on every run.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open Common (RandomPermutationOracles PermutationEdges queryPermutation
  lazyRandomPermutationOracles)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The game as one computation -/

/-- **The salted game as one computation**: a uniform salt, then the second stage on the salt and
its seed and the check within `w` evaluations of its records, over `π`. -/
def saltedGame (G : SaltedGuest) (w : ℕ) (check : Salt → Records → OracleComp KeccakCalls Unit)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) :
    OracleComp RandomPermutationOracles (Salt × Records × Unit × Log) := do
  let salt ← liftComp ($ᵗ Salt) RandomPermutationOracles
  let z ← saltedProgram G (seededAdversary G B salt) w (check salt)
  pure (salt, z)

theorem permutationCost_keccak :
    Advice.permutationCost KeccakState = Common.permutationCallCost := by
  funext t
  rcases t with n | q <;> rfl

theorem lazyPermutationOracles_keccak :
    (Advice.lazyPermutationOracles : QueryImpl (Advice.PermutationOracles KeccakState)
      (StateT (PermutationEdges KeccakState) ProbComp)) = lazyRandomPermutationOracles := by
  funext t
  rcases t with n | q <;> rfl

/-- Coins cost nothing: every computation over coins weighs `0` with the free weight. -/
theorem cost_zero {α : Type} (X : ProbComp α) :
    Common.QueryCostAtMost X (fun _ ↦ 0) 0 := by
  induction X using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff]
    exact ⟨le_rfl, ih⟩

/-- A salt drawn by coins costs no call of `π`. -/
theorem cost_liftComp {α : Type} (X : ProbComp α) :
    Common.QueryCostAtMost (liftComp X RandomPermutationOracles) Common.permutationCallCost 0 :=
  Common.isWeightBound_simulateQ _ (fun _ ↦ 0) _
    (fun t ↦ Common.isWeightBound_query (spec := RandomPermutationOracles)
      Common.permutationCallCost (.inl t)) (cost_zero X)

/-- **The game's calls**: at most `e` calls of `π` and `π⁻¹`, for a second stage whose calls and
the evaluations of checking its records are together at most `e` on every run, on every salt and
seed, and a check of the four games' shape. -/
theorem cost_saltedGame {G : SaltedGuest} {check : Salt → Records → OracleComp KeccakCalls Unit}
    (hshape : CheckShape G check) (w : ℕ)
    {B : Salt × Digest → OracleComp RandomPermutationOracles Records} {e : ℕ}
    (hB : ∀ x, QueryCostThenAtMost (B x) Common.permutationCallCost (fun r ↦ r.evaluations G) e) :
    Common.QueryCostAtMost (saltedGame G w check B) Common.permutationCallCost e := by
  have hV : ∀ salt r, Common.QueryCostAtMost
      (simulateQ keccakCallsOverQueryPermutation (checkWithin G w (check salt) r))
      Common.permutationCallCost (checkCalls G w r) := fun salt r ↦ by
    refine Common.isWeightBound_simulateQ _ _ _ cost_keccakCallsOverQueryPermutation ?_
    unfold checkWithin checkCalls
    split
    · exact Recursion.Rpm.cost_withLog _ (hshape.cost salt r)
    · trivial
  have h : Common.QueryCostAtMost (saltedGame G w check B) Common.permutationCallCost
      (0 + (e + 0)) := by
    refine (cost_liftComp _).bind fun salt ↦ ?_
    refine Common.QueryCostAtMost.bind ?_ fun _ ↦ trivial
    unfold saltedProgram
    exact (then_seededAdversary G hB w salt).bind fun r ↦
      (isQueryBound_map_iff _ _ _ _ _).mpr (hV salt r)
  simpa using h

/-! ## Its two runs -/

/-- Coins in a state monad leave the state as it is. -/
theorem run_simulateQ_coins {σ α : Type} (X : ProbComp α) (s : σ) :
    (simulateQ (fun n ↦ (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      StateT σ ProbComp (Fin (n + 1)))) X).run s = (fun a ↦ (a, s)) <$> X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, map_bind]
    simp [ih]

/-- Coins answered by coins are the computation. -/
theorem simulateQ_coins {α : Type} (X : ProbComp α) :
    simulateQ (fun n ↦ (unifSpec.query n : ProbComp (Fin (n + 1)))) X = X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, ih]
    rfl

/-- **The game against the lazy permutation from a list is the preset experiment.** -/
theorem run'_lazy_saltedGame (G : SaltedGuest) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records)
    (E₀ : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (saltedGame G w check B)).run' E₀ =
      presetExperiment G E₀ B w check := by
  rw [presetExperiment_eq]
  unfold saltedGame
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    QueryImpl.simulateQ_liftComp_left_eq_of_apply lazyRandomPermutationOracles
      (fun n ↦ (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
        StateT (PermutationEdges KeccakState) ProbComp (Fin (n + 1)))) (fun _ ↦ rfl),
    run_simulateQ_coins, bind_map_left, map_bind]
  refine bind_congr fun salt ↦ ?_
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind,
    map_pure]

/-- **The game from preset edges is the preset experiment**, for a consistent list. -/
theorem prEvent_presetRun_saltedGame (G : SaltedGuest) (w : ℕ)
    (check : Salt → Records → OracleComp KeccakCalls Unit)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records)
    {E₀ : PermutationEdges KeccakState} (hE : Common.IsPartialPerm E₀)
    (p : Salt × Records × Unit × Log → Prop) :
    Pr{let z ← Advice.presetRun E₀ (saltedGame G w check B)}[p z] =
      Pr{let z ← presetExperiment G E₀ B w check}[p z] := by
  rw [← Advice.lazyEagerAgree_of E₀ hE, lazyPermutationOracles_keccak, run'_lazy_saltedGame]

/-- Over a fixed permutation, the two calls over `π` are the calls over that permutation. -/
theorem answers_comp_keccakCallsOverQueryPermutation (π : Equiv.Perm KeccakState) :
    Advice.permutationAnswers π ∘ₛ keccakCallsOverQueryPermutation =
      keccakCallsOverPermutation π := by
  funext t
  rcases t with x | s
  · show simulateQ (Advice.permutationAnswers π) (keccak256With queryPermutation x) =
      keccak256With (fun s ↦ pure (π s)) x
    rw [Common.simulateQ_keccak256With]
    rfl
  · show simulateQ (Advice.permutationAnswers π) (queryPermutation s) = pure (π s)
    simp only [queryPermutation, simulateQ_spec_query]
    rfl

/-- **The game with advice is the experiment with advice.** -/
theorem adviceRun_saltedGame (G : SaltedGuest) (w : ℕ) {S : ℕ}
    (f : Equiv.Perm KeccakState → BitVec S)
    (A : BitVec S → Salt × Digest → OracleComp RandomPermutationOracles Records)
    (check : Salt → Records → OracleComp KeccakCalls Unit) :
    Advice.adviceRun f (fun a ↦ saltedGame G w check (A a)) = adviceExperiment G f A w check := by
  unfold Advice.adviceRun adviceExperiment
  refine bind_congr fun π ↦ ?_
  unfold saltedGame saltedProgram
  rw [simulateQ_bind, QueryImpl.simulateQ_liftComp_left_eq_of_apply (Advice.permutationAnswers π)
    (fun n ↦ (unifSpec.query n : ProbComp (Fin (n + 1)))) (fun _ ↦ rfl), simulateQ_coins]
  refine bind_congr fun salt ↦ ?_
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, bind_map_left,
    ← QueryImpl.simulateQ_compose, answers_comp_keccakCallsOverQueryPermutation]


/-! ## The bounds -/

theorem logb_two_inv_pow : Real.logb 2 (((2 : ℝ)⁻¹ ^ 256)⁻¹) = 256 := by
  rw [inv_pow, inv_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  norm_num

theorem ofReal_two_inv_pow : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ 256) = (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- **A game with advice from its bound from preset edges**: for a check of the four games' shape
and a bound `ε'` of an event in the preset experiment from every consistent list of at most
`6(S + 512)e` edges and every second stage whose calls and the evaluations of checking its records
are together at most `e` on every run, the event has probability at most `2ε' + 2·2^-256` in the
experiment with `S` bits of advice. -/
theorem prEvent_adviceExperiment_le {G : SaltedGuest}
    {check : Salt → Records → OracleComp KeccakCalls Unit} (hshape : CheckShape G check) {S : ℕ}
    (f : Equiv.Perm KeccakState → BitVec S)
    (A : BitVec S → Salt × Digest → OracleComp RandomPermutationOracles Records) {e : ℕ}
    (hA : ∀ a x, QueryCostThenAtMost (A a x) Common.permutationCallCost
      (fun r ↦ r.evaluations G) e) (w : ℕ)
    (E : Salt × Records × Unit × Log → Prop) (ε' : ℝ≥0∞)
    (hpre : ∀ E₀ : PermutationEdges KeccakState, Common.IsPartialPerm E₀ →
      E₀.length ≤ 6 * (S + 512) * e →
      ∀ B : Salt × Digest → OracleComp RandomPermutationOracles Records,
        (∀ x, QueryCostThenAtMost (B x) Common.permutationCallCost (fun r ↦ r.evaluations G) e) →
        Pr{let z ← presetExperiment G E₀ B w check}[E z] ≤ ε') :
    Pr{let z ← adviceExperiment G f A w check}[E z] ≤ 2 * ε' + 2 * 2⁻¹ ^ 256 := by
  let Adv := {B : Salt × Digest → OracleComp RandomPermutationOracles Records //
    ∀ x, QueryCostThenAtMost (B x) Common.permutationCallCost (fun r ↦ r.evaluations G) e}
  have h := Advice.adviceTransfer KeccakState Adv (Salt × Records × Unit × Log)
    (fun B ↦ saltedGame G w check B.1) E e (6 * (S + 512) * e) S ε'
    ((2 : ℝ)⁻¹ ^ 256)
    (fun B ↦ by rw [permutationCost_keccak]; exact cost_saltedGame hshape w B.2)
    (fun E₀ hE₀ hlen B ↦
      (prEvent_presetRun_saltedGame G w check B.1 hE₀ E).trans_le (hpre E₀ hE₀ hlen B.1 B.2))
    (by positivity) (by rw [logb_two_inv_pow]; push_cast; ring_nf; rfl) f
    (fun a ↦ ⟨A a, hA a⟩)
  rwa [adviceRun_saltedGame, ofReal_two_inv_pow] at h

/-- **Four local games with advice.** -/
theorem saltedLocalGamesAdvice : SaltedLocalGamesAdvice := by
  intro G S f A e hA w hcond
  have hSe : (S + 512) * e ≤ 2 ^ 990 := by
    have h6 : (S + 512) * e ≤ 6 * (S + 512) * e := by
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    exact h6.trans ((Nat.le_add_right _ _).trans
      (hcond.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have hcmp := presetBoundsWithinHypothesis S e hSe
  have hpre := fun E₀ hE₀ hlen B hB ↦
    saltedLocalGamesPreset G E₀ (6 * (S + 512) * e) hE₀ hlen B e hB w hcond
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (prEvent_adviceExperiment_le (checkShape_collision G) f A hA w _ _
      fun E₀ hE₀ hlen B hB ↦ (hpre E₀ hE₀ hlen B hB).1).trans hcmp.1
  · exact (prEvent_adviceExperiment_le (checkShape_batching G) f A hA w _ _
      fun E₀ hE₀ hlen B hB ↦ (hpre E₀ hE₀ hlen B hB).2.1).trans (hcmp.2 _)
  · exact (prEvent_adviceExperiment_le (checkShape_matrix G) f A hA w _ _
      fun E₀ hE₀ hlen B hB ↦ (hpre E₀ hE₀ hlen B hB).2.2.1).trans (hcmp.2 _)
  · exact (prEvent_adviceExperiment_le (checkShape_proof G) f A hA w _ _
      fun E₀ hE₀ hlen B hB ↦ (hpre E₀ hE₀ hlen B hB).2.2.2).trans (hcmp.2 _)

end Recursion.Salted
