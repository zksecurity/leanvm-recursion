/-
  Recursion.Rpm.Joint

  leanVM's transfer from the random-permutation model to the two random oracles, for an adversary
  and a computation after it whose calls are bounded together on every run.
-/

import Recursion.Rpm.Bridge
import Recursion.QueryCost

/-!
# The transfer with one bound on every run

leanVM's `Rpm.rpmRun_le_det` and `Rpm.detRun_le_rom` take a bound `Q` on the adversary's queries
and a bound `QV` on the computation's permutation calls, each over all runs, and give the error
`rpmError (Q + QV)`. Here the adversary's queries and the computation's calls are bounded together
on every run (`QueryCostThenAtMost`, with `final a` a bound on the computation's calls on the
adversary's output `a`), and the error is `rpmError e` for that one bound `e`:

* `exists_det_of_then`: coins do not help, the joint bound kept (leanVM's `exists_det_of`, with the
  last charge); its two instances against the random oracles (`exists_det_then`) and the random
  permutation (`exists_det_rpm_then`);
* `rpmRun_le_det_then`: an adversary with coins is bounded by a deterministic one of the same joint
  bound;
* `isWeightBound_gameG_then`: the transfer game's permutation calls are at most `e`, for the
  adversary and the computation together; `isWeightBound_romAdvG_then`: the random-oracle
  adversary keeps the joint bound;
* `detRun_le_rom_then`: the transfer, leanVM's proof with these bounds.
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.Verifier
open LeanVM.Rpm Recursion
open OracleComp OracleSpec
open scoped ENNReal

variable {α β : Type}

/-! ## Coins do not help -/

/-- **Derandomization with a joint bound**: leanVM's `exists_det_of`, where the adversary's
queries and the last charge of its output are bounded together on every path. -/
theorem exists_det_of_then {ι σ γ : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl (unifSpec + spec) (StateT σ ProbComp)) (next : σ → (t : ι) → spec t → σ)
    (hcoin : ∀ n s, ∀ z ∈ support ((impl (.inl n)).run s), z.2 = s)
    (hnext : ∀ t s, ∀ z ∈ support ((impl (.inr t)).run s), z.2 = next s t z.1)
    (w : (unifSpec + spec).Domain → ℕ) (hw0 : ∀ n, w (.inl n) = 0) (hw1 : ∀ t, w (.inr t) = 1)
    (f : α → ℕ) (g : α × σ → ProbComp γ) (E : γ → Prop) (X : OracleComp (unifSpec + spec) α) :
    ∀ (Q : ℕ), QueryCostThenAtMost X w f Q → ∀ s : σ,
      ∃ A : OracleComp spec α, QueryCostThenAtMost A (fun _ ↦ 1) f Q ∧
        Pr{let y ← (simulateQ impl X).run s >>= g}[E y] ≤
          Pr{let y ← (simulateQ (fun t ↦ impl (.inr t)) A).run s >>= g}[E y] := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro Q h s
    exact ⟨pure a, h, by simp⟩
  | query_bind t k ih =>
    intro Q hX s
    rw [queryCostThen_query_bind_iff] at hX
    obtain ⟨ht, hk⟩ := hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
    rcases t with n | t
    · -- a coin: average below the best continuation
      have hk' : ∀ u, QueryCostThenAtMost (k u) w f Q := fun u ↦ by
        simpa [hw0] using hk u
      choose A hA hle using fun u ↦ ih u Q (hk' u) s
      let F : Fin (n + 1) → ℝ≥0∞ := fun u ↦
        Pr{let y ← (simulateQ (fun t ↦ impl (.inr t)) (A u)).run s >>= g}[E y]
      obtain ⟨u₀, hu₀⟩ := Finite.exists_max F
      refine ⟨A u₀, hA u₀, ?_⟩
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦ ?_
      rw [hcoin n s z hz]
      exact (hle z.1).trans (hu₀ z.1)
    · -- an oracle query: query it, then follow the best continuation at each answer
      have hQ : 1 ≤ Q := hw1 t ▸ ht
      have hk' : ∀ u, QueryCostThenAtMost (k u) w f (Q - 1) := fun u ↦ hw1 t ▸ hk u
      choose A hA hle using fun u ↦ ih u (Q - 1) (hk' u) (next s t u)
      refine ⟨liftM (spec.query t) >>= A, ?_, ?_⟩
      · exact (queryCostThen_query_bind_iff _ _ _ _ _).mpr ⟨hQ, hA⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
        refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
        rw [hnext t s z hz]
        exact hle z.1

/-- **Derandomization against the random oracles, with a joint bound.** -/
theorem exists_det_then {γ : Type} (f : α → ℕ) (g : α × KeccakCalls.QueryCache → ProbComp γ)
    (E : γ → Prop) (X : OracleComp (unifSpec + KeccakCalls) α) :
    ∀ (Q : ℕ), QueryCostThenAtMost X hashCalls f Q → ∀ c : KeccakCalls.QueryCache,
      ∃ A : OracleComp KeccakCalls α, QueryCostThenAtMost A (fun _ ↦ 1) f Q ∧
        Pr{let y ← (simulateQ KeccakCalls.romImpl X).run c >>= g}[E y] ≤
          Pr{let y ← (simulateQ KeccakCalls.randomOracle A).run c >>= g}[E y] :=
  exists_det_of_then KeccakCalls.romImpl stepCache
    (fun n c z hz ↦ by
      rw [romImpl_inl_run, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rfl)
    (fun _ _ _ hz ↦ snd_eq_stepCache hz) hashCalls (fun _ ↦ rfl) (fun _ ↦ rfl) f g E X

/-- **Derandomization against the random permutation, with a joint bound.** -/
theorem exists_det_rpm_then {γ : Type} (f : α → ℕ)
    (g : α × (Common.PermutationEdges KeccakState × PermutationTranscript) → ProbComp γ)
    (E : γ → Prop) {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) α}
    {Q : ℕ} (hB : QueryCostThenAtMost B Common.permutationCallCost f Q) :
    ∃ A : OracleComp (Common.permutationOracleSpec KeccakState) α,
      QueryCostThenAtMost A (fun _ ↦ 1) f Q ∧
        Pr{let y ← (simulateQ loggedRandomPermutationOracles B).run ([], []) >>= g}[E y] ≤
          Pr{let y ← (simulateQ loggedPermDet A).run ([], []) >>= g}[E y] :=
  exists_det_of_then loggedRandomPermutationOracles (fun s q a ↦ (stepLog s.1 q a, s.2 ++ [(q, a)]))
    (fun n s z hz ↦ by
      simp only [loggedRandomPermutationOracles, liftM, monadLift, MonadLift.monadLift,
        StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rfl)
    (fun _ _ _ hz ↦ snd_eq_stepLog hz) Common.permutationCallCost (fun _ ↦ rfl) (fun _ ↦ rfl)
    f g E B Q hB ([], [])

/-- **An adversary with coins is bounded by a deterministic one of the same joint bound**, for
every event of the outputs. -/
theorem rpmRun_le_det_then
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) α} (f : α → ℕ)
    {Q : ℕ} (hB : QueryCostThenAtMost B Common.permutationCallCost f Q)
    (V : α → OracleComp KeccakCalls β) (E : α × β → Prop) :
    ∃ A : OracleComp (Common.permutationOracleSpec KeccakState) α,
      QueryCostThenAtMost A (fun _ ↦ 1) f Q ∧
        Pr{let z ← runAdversaryThen B V}[E z.1] ≤ Pr{let z ← detRun A V}[E z] := by
  obtain ⟨A, hA, hle⟩ := exists_det_rpm_then f (fun p ↦ do
      let v ← (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1
      return ((p.1, v), p.2.2)) (fun z ↦ E z.1) hB
  refine ⟨A, hA, hle.trans (le_of_eq ?_)⟩
  have h : detRun A V = (fun z ↦ z.1) <$> ((simulateQ loggedPermDet A).run ([], []) >>= fun p ↦ do
      let v ← (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1
      return ((p.1, v), p.2.2)) := by
    simp only [detRun, map_bind, map_pure]
  rw [h, prEvent_map]

/-! ## The transfer game's calls -/

/-- **The adversary on bytes keeps the joint bound.** -/
theorem advRG_then {A : OracleComp (Common.permutationOracleSpec KeccakState) α} {f : α → ℕ}
    {e : ℕ} (hA : QueryCostThenAtMost A (fun _ ↦ 1) f e) (w : RSpec.Domain → ℕ)
    (hw : ∀ q, Common.QueryCostAtMost (liftM (RSpec.query (.inr (.inr (permQueryToRpm q)))) :
      OracleComp RSpec Common.KState) w 1) :
    QueryCostThenAtMost (advRG A) w (fun z ↦ f z.1) e := by
  refine QueryCostThenAtMost.run_simulateQ logRel (fun q T ↦ ?_) hA []
  simp only [logRel, StateT.run_mk, relP]
  exact Common.isWeightBound_map _ (Common.isWeightBound_map _ (hw q))

/-- **The permutation calls of the transfer game**: at most `e` for the adversary and the
computation together, where `f a` bounds the computation's calls on the adversary's output `a`. -/
theorem isWeightBound_gameG_then {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    {V : α → OracleComp KeccakCalls β} {f : α → ℕ} {e : ℕ}
    (hA : QueryCostThenAtMost A (fun _ ↦ 1) f e)
    (hV : ∀ a, Common.QueryCostAtMost (V a) hashBlocks (f a)) :
    Common.QueryCostAtMost (gameG A V) gameCost e := by
  rw [gameG, Common.rpmGame2, simulateQ_pure, pure_bind]
  have h1 := advRG_then hA advCost fun q ↦ Common.isWeightBound_query advCost (.inr (.inr _))
  have h2 : QueryCostThenAtMost (simulateQ Common.advEmbed (advRG A)) gameCost
      (fun z ↦ f z.1) e := by
    refine QueryCostThenAtMost.simulateQ _ (fun t ↦ ?_) h1
    rcases t with k | m | q
    · exact Common.isWeightBound_query (spec := D2Spec) gameCost (.inl k)
    · exact Common.isWeightBound_query (spec := D2Spec) gameCost (.inr (.inl m))
    · exact Common.isWeightBound_query (spec := D2Spec) gameCost (.inr (.inr (.inl q)))
  refine h2.bind fun z ↦ ?_
  rw [postG, simulateQ_map]
  exact Common.isWeightBound_map _ (isWeightBound_hfEmbed_toRHF (hV _))

/-- **The random-oracle adversary of the transfer keeps the joint bound.** -/
theorem isWeightBound_romAdvG_then {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    {f : α → ℕ} {e : ℕ} (hA : QueryCostThenAtMost A (fun _ ↦ 1) f e) :
    QueryCostThenAtMost (romAdvG A) hashCalls f e := by
  have h1 := advRG_then hA wR fun q ↦ Common.isWeightBound_query wR (.inr (.inr _))
  have h2 := QueryCostThenAtMost.run_simulateQ _ isWeightBound_advImpl2 h1
    (Common.SimState.init Common.KState.zero)
  have h3 : QueryCostThenAtMost (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))
      wHF (fun z ↦ f z.1) e := by
    rw [Common.advS2, StateT.run'_eq]
    exact (QueryCostThenAtMost.map_iff _).mpr h2
  have h4 : QueryCostThenAtMost (simulateQ ofRHF
      (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))) hashCalls
      (fun z ↦ f z.1) e := by
    refine QueryCostThenAtMost.simulateQ _ (fun t ↦ ?_) h3
    rcases t with n | m | x
    · exact Common.isWeightBound_query hashCalls (.inl n)
    · exact Common.isWeightBound_map _ (Common.isWeightBound_query hashCalls (.inr (.inl m)))
    · exact Common.isWeightBound_map _
        (Common.isWeightBound_query hashCalls (.inr (.inr (KState.ofRpm x))))
  rw [romAdvG]
  exact (QueryCostThenAtMost.map_iff _).mpr h4

/-! ## The transfer -/

/-- **From the random-permutation model to the two-oracle random-oracle model, with one bound on
every run.** For an adversary `A` and a computation `V` that follows the duplex discipline, where
on every run `A`'s queries to `π` and `π⁻¹` and `f a`, a bound on `V`'s permutation calls on `A`'s
output `a`, are together at most `e`, every event of `detRun A V` has probability at most that of
the random-oracle experiment of some adversary `A'` of the same joint bound, plus `rpmError e`. -/
theorem detRun_le_rom_then (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) (hV : ∀ a, DuplexVm (V a) []) (f : α → ℕ) {e : ℕ}
    (hA : QueryCostThenAtMost A (fun _ ↦ 1) f e)
    (hVw : ∀ a, Common.QueryCostAtMost (V a) hashBlocks (f a)) (E : α × β → Prop) :
    ∃ A' : OracleComp KeccakCalls α, QueryCostThenAtMost A' (fun _ ↦ 1) f e ∧
      Pr{let z ← detRun A V}[E z] ≤
        Pr{let z ← (simulateQ KeccakCalls.randomOracle A').run ∅ >>= romStep V}[E z] +
          rpmError e := by
  obtain ⟨A', hA', hle⟩ := exists_det_then f (romStep V) E (romAdvG A) e
    (isWeightBound_romAdvG_then hA) ∅
  refine ⟨A', hA', ?_⟩
  rw [(detRun_evalDistEq A V).prEvent_eq, gameG]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advRG A)
    (fun _ z ↦ postG V z) (fun _ z ↦ duplex_postG V hV z) e (isWeightBound_gameG_then hA hVw) E
  exact h1.trans (add_le_add ((romGameG_le A V E).trans hle) le_rfl)

end Recursion.Rpm
