/-
  Recursion.Salted.Preset.Bad

  The bad event of lemma S1: in the run without preset edges of the simulation of the list, the
  edges meet the list with probability at most the specification's bound.
-/

import Recursion.Salted.Preset.Discipline

/-!
# The edges of the simulation's run meet the list rarely

The run without preset edges of the simulation of the list (`simulatedRun`) has three phases: the
hash of the seed, the adversary with the list's points answered by the list (`presetLazy`), and the
check. Its final edges meet the list (`Meets`) only if they are not good (`Good`). With `e = Q + w`
and `δ = stepBound P₀ e`:

* **the salt**: an input of the list lies in the salt's root set with probability at most
  `|E₀| · 2^-256` over the salt (`prEvent_rootHit_le`);
* **the seed's hash** (`k` calls) ends at the chain's end except with probability at most
  `k · δ + P₀ · 2^-256 · fresh e` (`prEvent_chain_le`);
* **the adversary** (`Q` calls) leaves the good states with probability at most `Q · δ`
  (`prEvent_presetLazy_not_good_le`);
* **the check** (`CheckShape`): its seed's hash replays the first (`replay_keccak256`), and the
  rest is rooted at the root sets of the salt and the seed (`rootedR_of_seedP`), so it leaves the
  good states with probability at most `(w - 2k) · δ` (`prEvent_check_not_good_le`).

**`prEvent_simulatedRun_meets_le`**: for every check of that shape and `seedBlocks G ≤ w`, the final
edges meet the list with probability at most `|E₀| · 2^-256 + (Q + w) · δ + |E₀| · 2^-256 ·
fresh e`. The four checks have the shape (`checkShape_collision`, `checkShape_batching`,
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
      fun seed ↦ k seed r) ∧ ∀ seed r, SeedP seed (k seed r) [] fun _ _ ↦ True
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

theorem suffix_of_mem_support_preset {α : Type} (E₀ : PermutationEdges KeccakState)
    (oa : OracleComp RandomPermutationOracles α) {L : PermutationEdges KeccakState}
    {z : α × PermutationEdges KeccakState}
    (hz : z ∈ support ((simulateQ (presetLazy E₀) oa).run L)) : L <:+ z.2 := by
  refine simulateQ_run_preservesInv (presetLazy E₀) (fun L' ↦ L <:+ L') (fun t s hs w hw ↦ ?_)
    oa L (List.suffix_refl _) z hz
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
    (r : Records) {σ : Digest} {L₁ L₂ : PermutationEdges KeccakState}
    (hph : (σ, L₁) ∈ support ((simulateQ lazyRandomPermutationOracles
      (keccak256With queryPermutation (digestBytes salt ++ ivInput G.program))).run []))
    (hs : L₁ <:+ L₂) (hL : Common.IsPartialPerm L₂) (hg : Good salt (some σ) E₀ L₂)
    (hlen : L₂.length + (w - 2 * seedBlocks G) ≤ e) :
    Pr{let z ← (simulateQ lazyRandomPermutationOracles ((fun v ↦ (r, v)) <$>
        simulateQ keccakCallsOverQueryPermutation (checkWithin G w (check salt) r))).run L₂}[
        ¬ Good salt (some σ) E₀ z.2] ≤
      ((w - 2 * seedBlocks G : ℕ) : ℝ≥0∞) * stepBound P₀ e := by
  obtain ⟨k, hk, hkd⟩ := hshape.rest
  rw [simulateQ_map, StateT.run_map, prEvent_map]
  unfold checkWithin
  split_ifs with hev
  · have hcost := hshape.cost salt r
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
        Common.permutationCallCost (w - 2 * seedBlocks G) := by
      refine Common.isWeightBound_simulateQ _ _ _ cost_keccakCallsOverQueryPermutation
        (cost_run_logImpl _ _ _ _ ((hcost.2 σ).mono ?_))
      simp only [Recursion.Salted.hashBlocks, length_seedString, seedBlocks] at hcost ⊢
      omega
    refine (prEvent_rooted_not_good_le P₀ e hE _ [] _ L₂
      (rootedR_of_seedP salt _ [] [] _ (seedP_logImpl (hkd σ r) _) (List.Subset.refl _)) hc hlen
      fun _ y hy ↦ absurd hy List.not_mem_nil).trans ?_
    rw [ind_of_not (not_not.mpr hg), zero_add]
  · simp only [simulateQ_pure, StateT.run_pure]
    rw [prEvent_pure_not_good _ hg]
    exact zero_le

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

/-- **The bad event's probability**: for a check of the shape of the four games' and
`seedBlocks G ≤ w`, the final edges of the run without preset edges of the simulation of the list
meet the list with probability at most `|E₀| · 2^-256 + (Q + w) · stepBound P₀ (Q + w) +
|E₀| · 2^-256 · fresh (Q + w)`. -/
theorem prEvent_simulatedRun_meets_le (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (P₀ : ℕ) (hE : E₀.length ≤ P₀)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (Q : ℕ)
    (hB : ∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) (w : ℕ)
    (hw : seedBlocks G ≤ w) {check : Salt → Records → OracleComp KeccakCalls Unit}
    (hshape : CheckShape G check) :
    Pr{let z ← simulatedRun G E₀ B w check}[Meets E₀ z.2.2] ≤
      P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ + ((Q + w : ℕ) : ℝ≥0∞) * stepBound P₀ (Q + w) +
        P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh (Q + w) := by
  set e := Q + w with he
  set k := seedBlocks G with hkdef
  set δ := stepBound P₀ e
  set E3 := (P₀ : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh e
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
  have hk : (k : ℝ≥0∞) + Q + (w - 2 * k : ℕ) ≤ e := by
    have : k + Q + (w - 2 * k) ≤ e := by omega
    exact_mod_cast this
  calc _ ≤ ((k : ℝ≥0∞) * δ + E3) + ((Q : ℝ≥0∞) * δ + ((w - 2 * k : ℕ) : ℝ≥0∞) * δ) := ?_
    _ ≤ ((e : ℕ) : ℝ≥0∞) * δ + E3 := by
        calc ((k : ℝ≥0∞) * δ + E3) + ((Q : ℝ≥0∞) * δ + ((w - 2 * k : ℕ) : ℝ≥0∞) * δ)
            = ((k : ℝ≥0∞) + Q + (w - 2 * k : ℕ)) * δ + E3 := by ring
          _ ≤ _ := add_le_add (mul_le_mul' hk le_rfl) le_rfl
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
    refine prEvent_bind_le_of_step _ _ _
      (fun z₂ : Records × PermutationEdges KeccakState ↦ ¬ Good salt (some z₁.1) E₀ z₂.2)
      ?_ fun z₂ hz₂ ↦ ?_
    · have h := prEvent_presetLazy_not_good_le (ρ := salt) (σo := some z₁.1) P₀ e hE
        (B (salt, z₁.1)) Q (hB _) z₁.2 (by omega)
      simpa [hg₁] using h
    · by_cases hb₂ : Good salt (some z₁.1) E₀ z₂.2
      swap
      · rw [ind_of hb₂]
        exact (prEvent_le_one ..).trans le_self_add
      rw [ind_of_not (not_not.mpr hb₂), zero_add]
      have hlen₂ := length_preset_run_le E₀ _ Q (hB _) hz₂
      refine (prEvent_mono _ _ _ fun z hm hg ↦ hg.disj hm).trans
        (prEvent_check_not_good_le hshape P₀ e hE w salt z₂.1 (L₁ := z₁.2) hz₁
          (suffix_of_mem_support_preset E₀ _ hz₂)
          (simulateQ_run_preservesInv _ _ (preservesInv_isPartialPerm_preset E₀) _ _ hpp₁ z₂ hz₂)
          hb₂ (by omega))

end Recursion.Salted
