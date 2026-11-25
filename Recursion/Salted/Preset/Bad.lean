/-
  Recursion.Salted.Preset.Bad

  The bad event of lemma S1: in the run without preset edges of the simulation of the list, the
  edges meet the list with probability at most the specification's bound.
-/

import Recursion.Salted.Preset.Discipline
import Recursion.Salted.Ideal.Transfer

/-!
# The edges of the simulation's run meet the list rarely

The run without preset edges of the simulation of the list (`simulatedRun`) has three phases: the
hash of the seed, the adversary with the list's points answered by the list (`presetLazy`), and the
check. Its final edges meet the list (`Meets`) only if they are not good (`Good`). For an adversary
whose calls of `π` and `π⁻¹` and the evaluations of checking its records are together at most `e`
on every run, and `δ = stepBound P₀ e`:

* **the salt**: an input of the list lies in the salt's root set with probability at most
  `|E₀| · 2^-256` over the salt (`prEvent_rootHit_le`);
* **the seed's hash** (`k` calls) ends at the chain's end except with probability at most
  `k · δ + P₀ · 2^-256 · fresh e` (`prEvent_chain_le`);
* **the check** (`CheckShape`): its seed's hash replays the first (`replay_keccak256`), and the
  rest is rooted at the root sets of the salt and the seed (`rootedR_of_seedP`), so on records of
  `n` evaluations it leaves the good states with probability at most `(n - 2k) · δ`
  (`prEvent_check_not_good_le`);
* **the adversary and the check** (`e - k` calls together on every run) leave the good states with
  probability at most `(e - k) · δ` (`prEvent_run_bad_then_le`: leanVM's bad-event budget
  `Common.prEvent_run_bad_le`, with the check after the adversary charged on every run).

**`prEvent_simulatedRun_meets_le`**: for every check of that shape, the final edges meet the list
with probability at most `|E₀| · 2^-256 + e · δ + |E₀| · 2^-256 · fresh e`. The four checks have the
shape (`checkShape_collision`, `checkShape_batching`,
`checkShape_matrix`, `checkShape_proof`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Rpm Recursion.Rpm Recursion.Rom
open Recursion.Split (cap8 zero8)
open Common (PermutationEdges RandomPermutationOracles queryPermutation
  lazyRandomPermutationOracles)
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The shape of a check -/

/-- **The shape of a check**: the seed's hash, then a remainder under the discipline of the seed,
within the records' evaluations less the seed's hash. -/
structure CheckShape (G : SaltedGuest) (check : Salt → Records → OracleComp KeccakCalls Unit) :
    Prop where
  rest : ∃ k : Digest → Records → OracleComp KeccakCalls Unit,
    (∀ salt r, check salt r = callKeccak256 (digestBytes salt ++ ivInput G.program) >>=
      fun seed ↦ k seed r) ∧ ∀ seed r, SeedP (keyedPrefix seed) seed (k seed r) [] fun _ _ ↦ True
  cost : ∀ salt r, Common.QueryCostAtMost (check salt r) Recursion.Salted.hashBlocks
    (r.evaluations G - seedBlocks G)

theorem checkShape_collision (G : SaltedGuest) : CheckShape G (collisionCheck G) :=
  ⟨⟨fun seed r ↦ do
      let _ ← r.collisions.mapM (CollisionRecord.check seed)
      pure (), fun _ _ ↦ rfl, fun seed _ ↦
      (seedP_mapM _ (seedP_collisionRecordCheck seed) _ []).bind fun _ _ _ ↦ trivial⟩,
    cost_collisionCheck' G⟩

theorem checkShape_batching (G : SaltedGuest) : CheckShape G (batchingCheck G) :=
  ⟨⟨fun seed r ↦ do
      let _ ← r.batchings.mapM (BatchingRecord.check seed)
      pure (), fun _ _ ↦ rfl, fun seed _ ↦
      (seedP_mapM _ (seedP_batchingRecordCheck seed) _ []).bind fun _ _ _ ↦ trivial⟩,
    cost_batchingCheck' G⟩

theorem checkShape_matrix (G : SaltedGuest) : CheckShape G (matrixCheck G) :=
  ⟨⟨fun seed r ↦ do
      let _ ← r.matrices.mapM (MatrixRecord.check seed)
      pure (), fun _ _ ↦ rfl, fun seed _ ↦
      (seedP_mapM _ (seedP_matrixRecordCheck seed) _ []).bind fun _ _ _ ↦ trivial⟩,
    cost_matrixCheck' G⟩

theorem checkShape_proof (G : SaltedGuest) : CheckShape G (proofCheck G) :=
  ⟨⟨fun seed r ↦ do
      let _ ← ProofRecords.check G.program seed r.proofs
      pure (), fun _ _ ↦ rfl, fun seed r ↦
      (seedP_proofRecordsCheck G.program seed r.proofs []).bind fun _ _ _ ↦ trivial⟩,
    cost_proofCheck' G⟩

/-! ## The salt -/

/-- **An input of the list in the salt's root set** has probability at most `|E₀| · 2^-256` over
the salt. -/
theorem prEvent_rootHit_le (E₀ : PermutationEdges KeccakState) :
    Pr{let salt ← $ᵗ Salt}[∃ e₀ ∈ E₀, InRoot salt e₀.1] ≤ E₀.length * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample, card_digest]
  have hc : (Finset.univ.filter fun salt : Salt ↦ ∃ e₀ ∈ E₀, InRoot salt e₀.1).card ≤
      E₀.length := by
    refine (Finset.card_le_card fun salt hs ↦ ?_).trans ((List.toFinset_card_le
      (E₀.map fun e ↦ laneDigest e.1)).trans_eq (List.length_map _))
    obtain ⟨e₀, he₀, hr⟩ := (Finset.mem_filter.mp hs).2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e₀, he₀, hr.2⟩)
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul' (by exact_mod_cast hc) le_rfl

/-! ## Along the runs -/

theorem preservesInv_isPartialPerm_lazy :
    QueryImpl.PreservesInv lazyRandomPermutationOracles Common.IsPartialPerm := by
  intro t L hL z hz
  rcases t with n | q
  · rw [lazy_coin_support hz]
    exact hL
  · exact lazyOracles_isPartialPerm hL hz

theorem preservesInv_isPartialPerm_preset (E₀ : PermutationEdges KeccakState) :
    QueryImpl.PreservesInv (presetLazy E₀) Common.IsPartialPerm := by
  intro t L hL z hz
  rcases t with n | q
  · rw [presetLazy_coin] at hz
    exact preservesInv_isPartialPerm_lazy _ L hL z hz
  · cases q with
    | forward x =>
      rcases hx : Common.forwardLookup E₀ x with _ | y
      · rw [presetLazy_forward_none hx] at hz
        exact preservesInv_isPartialPerm_lazy _ L hL z hz
      · rw [presetLazy_forward_some hx, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact hL
    | inverse y =>
      rcases hy : Common.inverseLookup E₀ y with _ | x
      · rw [presetLazy_inverse_none hy] at hz
        exact preservesInv_isPartialPerm_lazy _ L hL z hz
      · rw [presetLazy_inverse_some hy, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact hL

/-- **The edges before a step of the run from preset edges are a suffix of the edges after it.** -/
theorem preservesInv_suffix_preset (E₀ L : PermutationEdges KeccakState) :
    QueryImpl.PreservesInv (presetLazy E₀) (fun L' ↦ L <:+ L') := by
  intro t s hs w hw
  rcases t with n | q
  · rw [presetLazy_coin] at hw
    rw [lazy_coin_support hw]
    exact hs
  · cases q with
    | forward x =>
      rcases hx : Common.forwardLookup E₀ x with _ | y
      · rw [presetLazy_forward_none hx] at hw
        exact hs.trans (lazyOracles_suffix hw)
      · rw [presetLazy_forward_some hx, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hw
        subst hw
        exact hs
    | inverse y =>
      rcases hy : Common.inverseLookup E₀ y with _ | x
      · rw [presetLazy_inverse_none hy] at hw
        exact hs.trans (lazyOracles_suffix hw)
      · rw [presetLazy_inverse_some hy, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hw
        subst hw
        exact hs

theorem suffix_of_mem_support_preset {α : Type} (E₀ : PermutationEdges KeccakState)
    (oa : OracleComp RandomPermutationOracles α) {L : PermutationEdges KeccakState}
    {z : α × PermutationEdges KeccakState}
    (hz : z ∈ support ((simulateQ (presetLazy E₀) oa).run L)) : L <:+ z.2 :=
  simulateQ_run_preservesInv (presetLazy E₀) (fun L' ↦ L <:+ L') (preservesInv_suffix_preset E₀ L)
    oa L (List.suffix_refl _) z hz

/-! ## The check -/

/-- **The replay of a hash.** -/
theorem replay_keccak256 {data : List UInt8} {L₀ L₁ L : PermutationEdges KeccakState}
    {σ : Digest}
    (h : (σ, L₁) ∈ support ((simulateQ lazyRandomPermutationOracles
      (keccak256With queryPermutation data)).run L₀))
    (hs : L₁ <:+ L) (hL : Common.IsPartialPerm L) :
    (simulateQ lazyRandomPermutationOracles (keccak256With queryPermutation data)).run L =
      pure (σ, L) := by
  simp only [keccak256With, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
  obtain ⟨z, hz, hσ, hL₁⟩ := h
  subst hL₁
  rw [replay_absorbWith _ _ _ L₀ L z hz hs hL, pure_bind, hσ]

theorem cost_keccakCallsOverQueryPermutation (t : KeccakCalls.Domain) :
    Common.QueryCostAtMost (keccakCallsOverQueryPermutation t) Common.permutationCallCost
      (Recursion.Salted.hashBlocks t) := by
  rcases t with x | s
  · exact Common.keccak256With_cost x
  · exact Common.isWeightBound_query (spec := RandomPermutationOracles) Common.permutationCallCost
      (.inr (.forward s))

theorem length_seedString (G : SaltedGuest) (salt : Salt) :
    (digestBytes salt ++ ivInput G.program).length = 32 + (ivInput G.program).length := by
  rw [List.length_append, digestBytes_length]

/-- **The check from good edges**: its seed's hash replays the first, the rest is rooted, so the
check leaves the good states with probability at most `(w - 2k) · δ`. -/
theorem prEvent_check_not_good_le {G : SaltedGuest}
    {check : Salt → Records → OracleComp KeccakCalls Unit} (hshape : CheckShape G check)
    {E₀ : PermutationEdges KeccakState} (P₀ e : ℕ) (hE : E₀.length ≤ P₀) (w : ℕ) (salt : Salt)
    (r : Records) (n : ℕ) (hn : r.evaluations G ≤ w → r.evaluations G - 2 * seedBlocks G ≤ n)
    {σ : Digest} {L₁ L₂ : PermutationEdges KeccakState}
    (hph : (σ, L₁) ∈ support ((simulateQ lazyRandomPermutationOracles
      (keccak256With queryPermutation (digestBytes salt ++ ivInput G.program))).run []))
    (hs : L₁ <:+ L₂) (hL : Common.IsPartialPerm L₂) (hg : Good salt (some σ) E₀ L₂)
    (hlen : L₂.length + n ≤ e) :
    Pr{let z ← (simulateQ lazyRandomPermutationOracles ((fun v ↦ (r, v)) <$>
        simulateQ keccakCallsOverQueryPermutation (checkWithin G w (check salt) r))).run L₂}[
        ¬ Good salt (some σ) E₀ z.2] ≤
      (n : ℝ≥0∞) * stepBound P₀ e := by
  obtain ⟨k, hk, hkd⟩ := hshape.rest
  rw [simulateQ_map, StateT.run_map, prEvent_map]
  unfold checkWithin
  split_ifs with hev
  · have hcost := hshape.cost salt r
    have hn' := hn hev
    rw [hk salt r] at hcost ⊢
    unfold callKeccak256 at hcost
    rw [Common.isWeightBound_query_bind_iff] at hcost
    unfold withLog callKeccak256
    rw [run_logImpl_query_bind]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rw [show keccakCallsOverQueryPermutation (.inl (digestBytes salt ++ ivInput G.program)) =
      keccak256With queryPermutation (digestBytes salt ++ ivInput G.program) from rfl,
      replay_keccak256 hph hs hL, pure_bind]
    have hc : Common.QueryCostAtMost (simulateQ keccakCallsOverQueryPermutation
        ((simulateQ logImpl (k σ r)).run
          [toEntry (.inl (digestBytes salt ++ ivInput G.program)) σ]))
        Common.permutationCallCost n := by
      refine Common.isWeightBound_simulateQ _ _ _ cost_keccakCallsOverQueryPermutation
        (cost_run_logImpl _ _ _ _ ((hcost.2 σ).mono ?_))
      simp only [Recursion.Salted.hashBlocks, length_seedString, seedBlocks] at hcost hn' ⊢
      omega
    refine (prEvent_rooted_not_good_le P₀ e hE _ [] _ L₂
      (rootedR_of_seedP salt _ [] [] _ (seedP_logImpl (hkd σ r) _) (List.Subset.refl _)) hc hlen
      fun _ y hy ↦ absurd hy List.not_mem_nil).trans ?_
    rw [ind_of_not (not_not.mpr hg), zero_add]
  · simp only [simulateQ_pure, StateT.run_pure]
    rw [prEvent_pure_not_good _ hg]
    exact zero_le

/-! ## The adversary, then the check -/

/-- **The bad-event budget with a continuation**: leanVM's `Common.prEvent_run_bad_le`, where the
computation's steps and a continuation on its result `a` are bounded together on every path, the
continuation weighing `f a` and reaching a bad state from a good one with probability at most
`f a · δ`. -/
theorem prEvent_run_bad_then_le {ι σ α γ : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (bad inv : σ → Prop) [DecidablePred bad]
    (w : ι → ℕ) (size : σ → ℕ) (N : ℕ) (δ : ℝ≥0∞)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hsize : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), size z.2 ≤ size s + w t)
    (hstep : ∀ t s, inv s → ¬bad s → size s + w t ≤ N →
      Pr{let z ← (impl t).run s}[bad z.2] ≤ w t * δ)
    (f : α → ℕ) (K : α → σ → ProbComp (γ × σ))
    (hK : ∀ a s, inv s → ¬bad s → size s + f a ≤ N → Pr{let z ← K a s}[bad z.2] ≤ f a * δ)
    (oa : OracleComp spec α) (Q : ℕ) (hQ : QueryCostThenAtMost oa w f Q) (s₀ : σ) (hs₀ : inv s₀)
    (hN : size s₀ + Q ≤ N) :
    Pr{let z ← (simulateQ impl oa).run s₀ >>= fun y ↦ K y.1 y.2}[bad z.2] ≤
      (if bad s₀ then 1 else 0) + Q * δ := by
  induction oa using OracleComp.inductionOn generalizing Q s₀ with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    by_cases hb : bad s₀
    · simp only [hb, ite_true]
      exact (prEvent_le_one _).trans le_self_add
    · simp only [hb, ite_false, zero_add]
      have hf : f a ≤ Q := hQ
      exact (hK a s₀ hs₀ hb (by omega)).trans (mul_le_mul' (by exact_mod_cast hf) le_rfl)
  | query_bind t k ih =>
    rw [queryCostThen_query_bind_iff] at hQ
    obtain ⟨hwt, hk⟩ := hQ
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
    let : MeasurableSpace (spec t × σ) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete]
    have hbound : ∀ z ∈ support ((impl t).run s₀),
        Pr{let y ← (simulateQ impl (k z.1)).run z.2 >>= fun y ↦ K y.1 y.2}[bad y.2] ≤
          (if bad z.2 then 1 else 0) + (Q - w t : ℕ) * δ := fun z hz ↦
      ih z.1 (Q - w t) (hk z.1) z.2 (hinv t s₀ hs₀ z hz)
        (by have := hsize t s₀ hs₀ z hz; omega)
    calc ∫⁻ z, Pr{let y ← (simulateQ impl (k z.1)).run z.2 >>= fun y ↦ K y.1 y.2}[bad y.2]
          ∂𝒟[(impl t).run s₀]
        ≤ ∫⁻ z, ((if bad z.2 then 1 else 0) + (Q - w t : ℕ) * δ) ∂𝒟[(impl t).run s₀] := by
          apply lintegral_mono_ae
          filter_upwards [ae_evalDist_of_forall_mem_support _ hbound] with z hz using hz
      _ ≤ Pr{let z ← (impl t).run s₀}[bad z.2] + (Q - w t : ℕ) * δ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
          refine add_le_add (le_of_eq ?_)
            (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
          rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
          exact lintegral_congr fun z ↦ by by_cases h : bad z.2 <;> simp [h, Set.indicator]
      _ ≤ ((if bad s₀ then 1 else 0) + w t * δ) + (Q - w t : ℕ) * δ := by
          gcongr
          by_cases hb : bad s₀
          · simp only [hb, ite_true]
            exact (prEvent_le_one _).trans le_self_add
          · simp only [hb, ite_false, zero_add]
            exact hstep t s₀ hs₀ hb (by omega)
      _ = (if bad s₀ then 1 else 0) + Q * δ := by
          rw [add_assoc, ← add_mul]
          congr 2
          exact_mod_cast Nat.add_sub_cancel' hwt

/-! ## The whole run -/

theorem good_nil {ρ : Digest} {E₀ : PermutationEdges KeccakState}
    (hρ : ¬ ∃ e₀ ∈ E₀, InRoot ρ e₀.1) : Good ρ none E₀ [] :=
  ⟨fun h ↦ by
      rcases h with ⟨x, hx, -⟩ | ⟨y, hy, -⟩
      · simp at hx
      · simp at hy,
    fun e₀ he₀ hr ↦ by
      rcases hr with hr | ⟨σ, hσ, -⟩
      · exact hρ ⟨e₀, he₀, hr⟩
      · simp at hσ,
    fun e he ↦ by simp at he⟩

/-- **The end of the seed's hash is a good start for the seed**: good edges with every input
reached, and a seed whose root set holds no input of the list. -/
theorem good_some_of_chainEnd {ρ σ : Digest} {E₀ L : PermutationEdges KeccakState}
    (hρ : ¬ ∃ e₀ ∈ E₀, InRoot ρ e₀.1)
    (h : Good ρ none E₀ L ∧ AllReach ρ none L ∧ ∀ e₀ ∈ E₀, ¬ InRoot σ e₀.1) :
    Good ρ (some σ) E₀ L :=
  ⟨h.1.disj, fun e₀ he₀ hr ↦ by
      rcases hr with hr | ⟨σ', hσ', hr⟩
      · exact hρ ⟨e₀, he₀, hr⟩
      · cases hσ'
        exact h.2.2 e₀ he₀ hr,
    fun e he _ ↦ h.1.capsOff e he (h.2.1 e he)⟩

theorem length_lazy_run_le {α : Type} (oa : OracleComp RandomPermutationOracles α) (Q : ℕ)
    (hQ : Common.QueryCostAtMost oa Common.permutationCallCost Q)
    {L : PermutationEdges KeccakState} {z : α × PermutationEdges KeccakState}
    (hz : z ∈ support ((simulateQ lazyRandomPermutationOracles oa).run L)) :
    z.2.length ≤ L.length + Q :=
  Common.size_le_of_mem_support_run lazyRandomPermutationOracles (fun _ ↦ True)
    Common.permutationCallCost List.length (fun _ _ _ _ _ ↦ trivial)
    (fun t _ _ _ hz ↦ length_lazy_le t hz) oa Q hQ trivial z hz

theorem length_preset_run_le {α : Type} (E₀ : PermutationEdges KeccakState)
    (oa : OracleComp RandomPermutationOracles α) (Q : ℕ)
    (hQ : Common.QueryCostAtMost oa Common.permutationCallCost Q)
    {L : PermutationEdges KeccakState} {z : α × PermutationEdges KeccakState}
    (hz : z ∈ support ((simulateQ (presetLazy E₀) oa).run L)) :
    z.2.length ≤ L.length + Q :=
  Common.size_le_of_mem_support_run (presetLazy E₀) (fun _ ↦ True)
    Common.permutationCallCost List.length (fun _ _ _ _ _ ↦ trivial)
    (fun t _ _ _ hz ↦ length_presetLazy_le t hz) oa Q hQ trivial z hz

theorem seedBlocks_eq (G : SaltedGuest) (salt : Salt) :
    (digestBytes salt ++ ivInput G.program).length / 136 + 1 = seedBlocks G := by
  rw [length_seedString]
  rfl

/-- **The bad event's probability**: for an adversary whose calls of `π` and `π⁻¹` and the
evaluations of checking its records are together at most `e` on every run, and a check of the shape
of the four checks', the final edges of the run without preset edges of the simulation of the list
meet the list with probability at most `|E₀| · 2^-256 + e · stepBound P₀ e +
|E₀| · 2^-256 · fresh e`. -/
theorem prEvent_simulatedRun_meets_le (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (P₀ : ℕ) (hE : E₀.length ≤ P₀)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (e : ℕ)
    (hB : ∀ x, QueryCostThenAtMost (B x) Common.permutationCallCost (fun r ↦ r.evaluations G) e)
    (w : ℕ) {check : Salt → Records → OracleComp KeccakCalls Unit}
    (hshape : CheckShape G check) :
    Pr{let z ← simulatedRun G E₀ B w check}[Meets E₀ z.2.2] ≤
      P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ + (e : ℝ≥0∞) * stepBound P₀ e +
        P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh e := by
  classical
  set k := seedBlocks G with hkdef
  set δ := stepBound P₀ e
  set E3 := (P₀ : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh e
  have hk2 : ∀ r : Records, 2 * k ≤ r.evaluations G := seedBlocks_le_evaluations G
  have hke : k ≤ e := QueryCostThenAtMost.le_budget nonempty_answer (hB default)
    fun r ↦ by have := hk2 r; omega
  -- the adversary's calls and the check's, `e - k` together on every run
  set f : Records → ℕ := fun r ↦ if r.evaluations G ≤ w then r.evaluations G - 2 * k else 0
  have hB' : ∀ x, QueryCostThenAtMost (B x) Common.permutationCallCost f (e - k) := fun x ↦
    (QueryCostThenAtMost.sub_final nonempty_answer (hB x) fun r ↦ by
      have := hk2 r; omega).mono_final fun r ↦ by
      simp only [f]
      split <;> omega
  unfold simulatedRun
  rw [add_assoc]
  refine prEvent_bind_le_of_step ($ᵗ Salt) _ _ (fun salt ↦ ∃ e₀ ∈ E₀, InRoot salt e₀.1)
    ((prEvent_rootHit_le E₀).trans (mul_le_mul' (by exact_mod_cast hE) le_rfl))
    fun salt _ ↦ ?_
  by_cases hρ : ∃ e₀ ∈ E₀, InRoot salt e₀.1
  · rw [ind_of hρ]
    exact (prEvent_le_one ..).trans le_self_add
  rw [ind_of_not hρ, zero_add, bind_pure_comp, prEvent_map]
  set str := digestBytes salt ++ ivInput G.program
  have e2 : (simulateQ lazyRandomPermutationOracles (saltedProgram G
      (seededAdversary G (presetSimulator E₀ B) salt) w (check salt))).run [] =
      ((simulateQ lazyRandomPermutationOracles (keccak256With queryPermutation str)).run [] >>=
        fun z₁ ↦ (simulateQ (presetLazy E₀) (B (salt, z₁.1))).run z₁.2 >>= fun z₂ ↦
          (simulateQ lazyRandomPermutationOracles ((fun v ↦ (z₂.1, v)) <$>
            simulateQ keccakCallsOverQueryPermutation (checkWithin G w (check salt) z₂.1))).run
            z₂.2) := by
    simp only [saltedProgram, seededAdversary, presetSimulator, presetLazy, simulateQ_bind,
      QueryImpl.simulateQ_compose, StateT.run_bind, bind_assoc]
    rfl
  rw [e2]
  calc _ ≤ ((k : ℝ≥0∞) * δ + E3) + ((e - k : ℕ) : ℝ≥0∞) * δ := ?_
    _ = ((e : ℕ) : ℝ≥0∞) * δ + E3 := by
        have hsum : (k : ℝ≥0∞) + ((e - k : ℕ) : ℝ≥0∞) = e := by
          exact_mod_cast Nat.add_sub_cancel' hke
        calc ((k : ℝ≥0∞) * δ + E3) + ((e - k : ℕ) : ℝ≥0∞) * δ
            = ((k : ℝ≥0∞) + ((e - k : ℕ) : ℝ≥0∞)) * δ + E3 := by ring
          _ = _ := by rw [hsum]
  refine prEvent_bind_le_of_step _ _ _
    (fun z₁ : Digest × PermutationEdges KeccakState ↦
      ¬ (Good salt none E₀ z₁.2 ∧ AllReach salt none z₁.2 ∧ ∀ e₀ ∈ E₀, ¬ InRoot z₁.1 e₀.1))
    ?_ fun z₁ hz₁ ↦ ?_
  · -- the seed's hash
    simp only [keccak256With, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
    rw [bind_pure_comp, prEvent_map]
    have hn' : str.length / 136 + 1 = k := seedBlocks_eq G salt
    have h := prEvent_chain_le (ρ := salt) P₀ e hE (str.length / rate) (Vector.replicate 25 0)
      str []
      (Or.inl ⟨rfl, rfl, by rw [length_seedString]; omega, fun j hj ↦ by
        simp only [str, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show j < (digestBytes salt).length by
            rw [digestBytes_length]; omega)]⟩)
      (good_nil hρ) (fun e he ↦ by simp at he)
      (by simp only [rate, List.length_nil]; omega)
    have hn : ((str.length / rate : ℕ) : ℝ≥0∞) + 1 = k := by
      simp only [rate]
      exact_mod_cast hn'
    rw [hn] at h
    exact h
  · -- the adversary, then the check
    by_cases hb₁ : Good salt none E₀ z₁.2 ∧ AllReach salt none z₁.2 ∧ ∀ e₀ ∈ E₀, ¬ InRoot z₁.1 e₀.1
    swap
    · rw [ind_of hb₁]
      exact (prEvent_le_one ..).trans le_self_add
    rw [ind_of_not (not_not.mpr hb₁), zero_add]
    have hg₁ := good_some_of_chainEnd hρ hb₁
    have hlen₁ : z₁.2.length ≤ k := by
      have := length_lazy_run_le _ _ (Common.keccak256With_cost str) hz₁
      rw [seedBlocks_eq] at this
      simpa using this
    have hpp₁ : Common.IsPartialPerm z₁.2 :=
      simulateQ_run_preservesInv _ _ preservesInv_isPartialPerm_lazy _ [] Common.isPartialPerm_nil
        z₁ hz₁
    refine (prEvent_mono _ _
      (fun z : (Records × Unit × Log) × PermutationEdges KeccakState ↦
        ¬ Good salt (some z₁.1) E₀ z.2)
      fun z hm hg ↦ hg.disj hm).trans ?_
    have h := prEvent_run_bad_then_le (presetLazy E₀) (fun L ↦ ¬ Good salt (some z₁.1) E₀ L)
      (fun L ↦ Common.IsPartialPerm L ∧ z₁.2 <:+ L) Common.permutationCallCost List.length e δ
      (fun t L hL z hz ↦ ⟨preservesInv_isPartialPerm_preset E₀ t L hL.1 z hz,
        preservesInv_suffix_preset E₀ z₁.2 t L hL.2 z hz⟩)
      (fun t _ _ _ hz ↦ length_presetLazy_le t hz)
      (fun t L _ hg hs ↦ (presetLazy_good_le (not_not.mp hg) t).trans
        (mul_le_mul' le_rfl (stepBound_mono hE (by
          have : Common.permutationCallCost t ≤ 1 := by
            rcases t <;> simp [Common.permutationCallCost]
          omega))))
      f (fun r L ↦ (simulateQ lazyRandomPermutationOracles ((fun v ↦ (r, v)) <$>
            simulateQ keccakCallsOverQueryPermutation (checkWithin G w (check salt) r))).run L)
      (fun r L hL hg hs ↦ prEvent_check_not_good_le hshape P₀ e hE w salt r (f r)
        (fun hev ↦ by simp only [f, hev, ↓reduceIte]; exact le_rfl) hz₁ hL.2 hL.1
        (not_not.mp hg) hs)
      (B (salt, z₁.1)) (e - k) (hB' _) z₁.2 ⟨hpp₁, List.suffix_refl _⟩ (by omega)
    simpa [hg₁] using h

end Recursion.Salted
