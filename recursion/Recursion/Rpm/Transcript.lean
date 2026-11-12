/-
  Recursion.Rpm.Transcript

  leanVM's transfer from the random-permutation model to the two random oracles, for any
  adversary output and any computation after it, keeping the adversary's transcript: its
  Keccak-256 evaluations become the random oracle's answers to the adversary.
-/

import Recursion.Rpm.Bridge
import LeanVM.Protocol.Rpm.Extract

/-!
# The transfer with the transcript

leanVM's `Rpm.detRun_le_rom` transfers an event of the adversary's output and of the computation
after it; the knowledge-soundness proof (`LeanVMRpm.romGame_le`) also reads the adversary's
transcript, through `transcriptHashes_eq_of_mem_support`, stated for its single-record adversary
type. Here both are generic in the adversary's output type:

* `transcriptHashes_eq_generic`: in the transfer's random-oracle world, the Keccak-256 evaluations
  of the adversary's transcript are the oracle's cached hash answers, for any output type (the
  proof is leanVM's, with `advRG` for `advR`);
* `rpmT_le_rom`: for an adversary with coins of `Q` queries to `π` and `π⁻¹`, and a computation
  following the duplex discipline with at most `QV` permutation calls, an event of the output, the
  computation's result and the transcript's evaluations has probability at most that of the same
  event in the random-oracle experiment of some adversary of `Q` queries, the evaluations replaced
  by the adversary's cached hash answers, plus `rpmError (Q + QV)`.
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Rpm
open OracleComp OracleSpec
open scoped ENNReal

variable {α β : Type}

/-! ## The transcript's hashes, for any output -/

/-- The transfer's adversary is the adversary with the simulator logging the byte queries, its
log read on lanes. -/
theorem advS2_advRG (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    Common.advS2 Common.keccakPadding Common.KState.zero (advRG A) =
      (fun y ↦ (y.1, y.2.2.map entryOfRpm)) <$>
        (simulateQ (Common.advImplLog2 Common.keccakPadding) (simulateQ relP A)).run
          (Common.SimState.init Common.KState.zero, []) := by
  have h := advImpl2_logRel A [] (Common.SimState.init Common.KState.zero)
  rw [List.map_nil] at h
  rw [← h, Functor.map_map, Common.advS2, advRG, StateT.run'_eq]
  congr 1
  funext x
  simp only [List.map_map]
  have e : entryOfRpm ∘ entryToRpm = id := funext entryOfRpm_toRpm
  rw [e, List.map_id]

/-- **The transcript's hashes are the adversary's cache**, for any output type. -/
theorem transcriptHashes_eq_generic (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    {z : (α × PermutationTranscript) ×
      (Common.hfSpec Bytes Common.DigestBytes Common.KState).QueryCache}
    (hz : z ∈ support ((simulateQ (Common.hfSpec Bytes Common.DigestBytes Common.KState).romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))).run ∅)) :
    lookupEvaluation (keccakEvaluationsOfTranscript z.1.2) = fun m ↦ (z.2 (.inl m)).map Digest.ofRpm := by
  rw [advS2_advRG, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO, Functor.map_map,
    support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hfwd := Common.pathsOf_ideal2 Common.keccakPadding Common.KState.zero
    (simulateQ relP A) hw
  have hinv := cacheInv_run A _ (fun m d hd ↦ by simp at hd) w hw
  have hrep : w.2.1.1 = Common.replay Common.KState.zero w.2.1.2 := by
    have h1 := Common.run_simulateQ_foldRO
      (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding) (simulateQ relP A)
      (Common.SimState.init Common.KState.zero, []) (∅ : HFS.QueryCache)
    have hz' : ((w.1, w.2.1), w.2.2) ∈ support ((simulateQ HFS.romImpl
        ((simulateQ (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding)
          (simulateQ relP A)).run (Common.SimState.init Common.KState.zero, []))).run ∅) := by
      rw [h1, support_map]
      exact ⟨w, hw, rfl⟩
    exact Common.simulator2_state_eq_replay _ _ _
      (Common.fst_mem_support_of_mem_support_ro2 hz')
  have hrev : ∀ m d, w.2.2 (.inl m) = some d →
      (m, d) ∈ Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2 := by
    intro m d hd
    rw [Common.pathsOf, ← hrep]
    exact hinv m d hd
  have eT : (w.2.1.2.map entryOfRpm).map (fun e ↦ (permQueryToRpm e.1, KState.toRpm e.2)) =
      w.2.1.2 := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w.2.1.2]
    exact List.map_congr_left fun e _ ↦ entryToRpm_ofRpm e
  rw [hashesOf_transcriptPaths]
  funext m
  simp only [hashesOfB, transcriptPathsB, eT]
  rcases hc : w.2.2 (.inl m) with _ | d
  · have hn : (Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2).find?
        (·.1 = m) = none := by
      refine List.find?_eq_none.mpr fun p hp hpm ↦ ?_
      have h' := hfwd p hp
      simp only [decide_eq_true_eq] at hpm
      rw [hpm, hc] at h'
      cases h'
    rw [hn]
    rfl
  · obtain ⟨p, hp⟩ : ∃ p, (Common.pathsOf Common.keccakPadding Common.KState.zero
        w.2.1.2).find? (·.1 = m) = some p :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(m, d), hrev m d hc, by simp⟩)
    have hp1 := List.find?_some hp
    have h' := hfwd p (List.mem_of_find?_eq_some hp)
    simp only [decide_eq_true_eq] at hp1
    rw [hp1, hc, Option.some_inj] at h'
    rw [hp, h']
    rfl

/-! ## The game keeping the transcript -/

/-- The computation on the adversary's output, its queries read on bytes, with the transcript. -/
def postT (V : α → OracleComp KeccakCalls β) (z : α × PermutationTranscript) :
    OracleComp HFSpec ((α × β) × PermutationTranscript) :=
  (fun v ↦ ((z.1, v), z.2)) <$> simulateQ toRHF (V z.1)

/-- **The transfer game** keeping the transcript. -/
def gameT (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) : OracleComp D2Spec ((α × β) × PermutationTranscript) :=
  Common.rpmGame2 (pure ()) (fun _ ↦ advRG A) (fun _ z ↦ postT V z)

/-- The deterministic adversary's experiment, with the transcript. -/
noncomputable def detRunT (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) : ProbComp ((α × β) × PermutationTranscript) := do
  let (z, perms, transcript) ← (simulateQ loggedPermDet A).run ([], [])
  let v ← (simulateQ keccakCallsOverRandomPermutation (V z)).run' perms
  return ((z, v), transcript)

theorem detRunT_evalDistEq (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) :
    detRunT A V =ᵈ Common.realGame2 Common.keccakPadding Common.KState.zero (gameT A V) := by
  rw [realGame2_eq, gameT, Common.rpmGame2]
  simp only [simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  simp only [postT, simulateQ_map, StateT.run_map, Functor.map_map, RR,
    QueryImpl.simulateQ_compose]
  have hadv := (adv_relabel A [] []).symm
  simp only [projLog, logMap, List.map_nil, QueryImpl.simulateQ_compose] at hadv
  rw [detRunT, advRG]
  refine EvalDistEq.trans (EvalDistEq.bind_left hadv _) ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun p ↦ ?_
  have h := (post_relabel' (V p.1.1) p.2).symm.map fun v ↦ ((p.1.1, v), p.1.2)
  simp only [StateT.run'_eq, Functor.map_map, QueryImpl.simulateQ_compose, projLog, logMap] at h
  simp only [StateT.run'_eq, bind_pure_comp, Functor.map_map]
  exact h

theorem isWeightBound_gameT {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    {V : α → OracleComp KeccakCalls β} {Q QV : ℕ} (hA : A.IsTotalQueryBound Q)
    (hV : ∀ a, Common.QueryCostAtMost (V a) hashBlocks QV) :
    Common.QueryCostAtMost (gameT A V) gameCost (Q + QV) := by
  rw [gameT, Common.rpmGame2, simulateQ_pure, pure_bind]
  refine (isWeightBound_advEmbed (isWeightBound_advRG_cost hA)).bind fun z ↦ ?_
  rw [postT, simulateQ_map]
  exact Common.isWeightBound_map _ (isWeightBound_hfEmbed_toRHF (hV _))

/-! ## The random-oracle side -/

/-- The random-oracle adversary of the transfer, keeping the transcript. -/
noncomputable def romAdvT (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    OracleComp CSpec (α × PermutationTranscript) :=
  simulateQ ofRHF (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))

theorem isWeightBound_romAdvT {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    {Q : ℕ} (hA : A.IsTotalQueryBound Q) :
    Common.QueryCostAtMost (romAdvT A) hashCalls Q := by
  refine isWeightBound_simulateQ_ofRHF ?_
  rw [Common.advS2, StateT.run'_eq]
  exact Common.isWeightBound_map _ (Common.isWeightBound_run_simulateQ _ wR wHF
    isWeightBound_advImpl2 (isWeightBound_advRG hA) _)

/-- The computation's phase, from the adversary's output with its transcript and the cache; the
adversary's cache kept. -/
noncomputable def stepT (V : α → OracleComp KeccakCalls β)
    (p : (α × PermutationTranscript) × KeccakCalls.QueryCache) :
    ProbComp (α × β × KeccakCalls.QueryCache) :=
  (fun v ↦ (p.1.1, v, p.2)) <$> (simulateQ KeccakCalls.randomOracle (V p.1.1)).run' p.2

/-- **The transfer game's random-oracle world**, its transcript's evaluations read as the
adversary's cached hash answers. -/
theorem romGameT_le (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) (E : α → β → (Bytes → Option Digest) → Prop) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advRG A) x) >>= fun a ↦
          (fun _ z ↦ postT V z) x a)}[
        E a.1.1 a.1.2 (lookupEvaluation (keccakEvaluationsOfTranscript a.2))] ≤
      Pr{let y ← (simulateQ KeccakCalls.romImpl (romAdvT A)).run ∅ >>= stepT V}[
        E y.1 y.2.1 (fun m ↦ y.2.2 (.inl m))] := by
  set X := Common.advS2 Common.keccakPadding Common.KState.zero (advRG A)
  set J := (simulateQ HFS.romImpl X).run ∅ with hJ
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advRG A) x) >>= fun a ↦
        (fun _ z ↦ postT V z) x a) =
      J >>= fun p ↦ (simulateQ HFS.romImpl (postT V p.1)).run' p.2 := by
    simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, hJ, X]
  rw [e1]
  have e2 : (simulateQ KeccakCalls.romImpl (romAdvT A)).run ∅ >>= stepT V =ᵈ
      J >>= fun p ↦ stepT V (p.1, cmap p.2) := by
    rw [romAdvT]
    have h := run_ofRHF X ∅
    rw [cmap_empty] at h
    refine (EvalDistEq.bind_left h _).trans ?_
    rw [bind_map_left]
    exact EvalDistEq.rfl
  rw [e2.prEvent_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ le_of_eq ?_
  have ht := transcriptHashes_eq_generic A hp
  rw [postT, simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map, prEvent_map, stepT,
    prEvent_map]
  have h := (run'_toRHF (V p.1.1) p.2).prEvent_eq
    (fun v ↦ E p.1.1 v (lookupEvaluation (keccakEvaluationsOfTranscript p.1.2)))
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
  refine h.trans ?_
  rw [ht, StateT.run'_eq, prEvent_map]
  rfl

/-- **The transfer, keeping the transcript's evaluations.** -/
theorem rpmT_le_rom
    (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) α) (Q : ℕ)
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q)
    (V : α → OracleComp KeccakCalls β) (hV : ∀ a, DuplexVm (V a) []) (QV : ℕ)
    (hVw : ∀ a, Common.QueryCostAtMost (V a) hashBlocks QV)
    (E : α → β → (Bytes → Option Digest) → Prop) :
    ∃ A' : OracleComp KeccakCalls α, IsTotalQueryBound A' Q ∧
      Pr{let z ← runAdversaryThen B V}[
          E z.1.1 z.1.2 (lookupEvaluation (keccakEvaluationsOfTranscript z.2))] ≤
        Pr{let y ← (simulateQ KeccakCalls.randomOracle A').run ∅ >>= fun p ↦
            (fun v ↦ (p.1, v, p.2)) <$> (simulateQ KeccakCalls.randomOracle (V p.1)).run' p.2}[
          E y.1 y.2.1 (fun m ↦ y.2.2 (.inl m))] + rpmError (Q + QV) := by
  -- coins do not help in the random-permutation model
  obtain ⟨A, hA, h1⟩ := exists_det_rpm (fun p ↦ do
      let v ← (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1
      return ((p.1, v), p.2.2))
    (fun y : (α × β) × PermutationTranscript ↦
      E y.1.1 y.1.2 (lookupEvaluation (keccakEvaluationsOfTranscript y.2))) hB
  -- the transfer
  have hD : Pr{let y ← (simulateQ loggedPermDet A).run ([], []) >>= fun p ↦ do
      let v ← (simulateQ keccakCallsOverRandomPermutation (V p.1)).run' p.2.1
      return ((p.1, v), p.2.2)}[E y.1.1 y.1.2 (lookupEvaluation (keccakEvaluationsOfTranscript y.2))] =
      Pr{let y ← detRunT A V}[E y.1.1 y.1.2 (lookupEvaluation (keccakEvaluationsOfTranscript y.2))] :=
    rfl
  rw [hD, (detRunT_evalDistEq A V).prEvent_eq] at h1
  obtain ⟨h2, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advRG A)
    (fun _ z ↦ postT V z) (fun _ z ↦ duplex_map _ _ [] (duplex_toRHF _ [] (hV z.1))) (Q + QV)
    (isWeightBound_gameT hA hVw)
    (fun y ↦ E y.1.1 y.1.2 (lookupEvaluation (keccakEvaluationsOfTranscript y.2)))
  -- the random-oracle world, then no coins
  obtain ⟨A'', hA'', h3⟩ := exists_det (stepT V) (fun y ↦ E y.1 y.2.1 (fun m ↦ y.2.2 (.inl m)))
    (romAdvT A) Q (isWeightBound_romAdvT hA) ∅
  refine ⟨Prod.fst <$> A'', (isQueryBound_map_iff A'' _ Q _ _).mpr hA'', ?_⟩
  refine h1.trans (h2.trans (add_le_add ((romGameT_le A V E).trans (h3.trans (le_of_eq ?_)))
    le_rfl))
  rw [simulateQ_map, StateT.run_map, bind_map_left]
  rfl

end Recursion.Rpm
