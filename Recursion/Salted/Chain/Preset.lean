/-
  Recursion.Salted.Chain.Preset

  Awareness at the chain reading against an ideal permutation from preset edges:
  `SaltedChainEventsPreset` and `SaltedChainAwarenessPreset`, proved.
-/

import Recursion.Salted.Chain.Good

/-!
# Awareness at the chain reading from preset edges

The argument is lemma S1's. In the preset experiment with the adversary's queries recorded, every
event is at most the same event, or meeting the list, in the run without preset edges of the
simulation's program (`presetLoggedExperiment_le`), which forgets the simulation recorded
(`simProg_eq_map`). In a run of the simulation recorded (`richProg`), with the adversary's view
`V = T₁ ++ T₂` (the seed's queries, then the second stage's as the list answers them) and the
queries the simulation asks of `π`, `T = T₁ ++ T₂.filter (presetKept E₀)`
(`richProg_support_record`), whose forward queries are edges of the final edges `L`
(`richProg_support_edges`), and the check's answer at the salt's string the seed
(`richProg_support_seed`):

* if `L` is good for the list, the salt and the seed (`Good`), the chains of `V` of messages
  starting with the seed are chains of `T` (`chainEvaluations_transfer`), and `T` holds no other
  of them, so the chain reading of `V` answers those messages as the chain reading of `T`;
* if the readings of `T` agree (`ReadingsAgree`), the chain reading of `T` answers them as the
  extractor's reading of `T`, the answers the run of the simulation saw.

Then the events of a proof read their answers at the salt's string and at inputs starting with the
seed (`queriedEventsWith_congr`), so an event at the chain reading of `V` is an event at the
answers the run of the simulation saw and the list of the chains of `V`, which holds the list read
off `T` (`T` is a sublist of `V`). That is an event of `queriedEvents_le_of_run` for the
simulation with the views (`simAdversary`), whose random-permutation experiment the run of the
simulation recorded is (`runAdversaryThen_simAdversary`). So the probability is at most
`idealAwarenessBound e`, plus the readings' disagreement on `T` (`chainAgreementBound`), plus the
edges not good (`prEvent_goodRun_not_good_le`, through `richProg_map_good`, within
`presetBadBound`).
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

/-! ## The check's log starts with the seed -/

theorem run_logImpl_append {β : Type} (X : OracleComp KeccakCalls β) (ℓ₀ ℓ₁ : Log) :
    (simulateQ logImpl X).run (ℓ₀ ++ ℓ₁) =
      (fun p ↦ (p.1, ℓ₀ ++ p.2)) <$> (simulateQ logImpl X).run ℓ₁ := by
  induction X using OracleComp.inductionOn generalizing ℓ₁ with
  | pure a => simp
  | query_bind t k ih =>
    rw [run_logImpl_query_bind, run_logImpl_query_bind]
    simp [List.append_assoc, ih]

/-- **The check answers the salt's string with the seed**, when its first call replays the seed's
hash. -/
theorem check_log_seed {G : SaltedGuest} {w : ℕ}
    {chk : Salt → Records → OracleComp KeccakCalls Unit} (hshape : CheckShape G chk)
    {salt : Salt} {σ : Digest} {L₁ L : PermutationEdges KeccakState}
    (hph : (σ, L₁) ∈ support ((simulateQ lazyRandomPermutationOracles
      (keccak256With queryPermutation (digestBytes salt ++ ivInput G.program))).run []))
    (hs : L₁ <:+ L) (hL : Common.IsPartialPerm L) {r : Records} (hev : r.evaluations G ≤ w) :
    ∀ y ∈ support ((simulateQ lazyRandomPermutationOracles (checkOver G w chk salt r)).run L),
      lookH y.1.2 (digestBytes salt ++ ivInput G.program) = some σ := by
  obtain ⟨k, hk, -⟩ := hshape.rest
  intro y hy
  unfold checkOver checkWithin at hy
  simp only [hev, ↓reduceIte] at hy
  rw [hk salt r] at hy
  unfold withLog callKeccak256 at hy
  rw [run_logImpl_query_bind] at hy
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run_bind] at hy
  rw [show keccakCallsOverQueryPermutation (.inl (digestBytes salt ++ ivInput G.program)) =
    keccak256With queryPermutation (digestBytes salt ++ ivInput G.program) from rfl,
    replay_keccak256 hph hs hL, pure_bind] at hy
  dsimp only at hy
  rw [List.nil_append] at hy
  have e := run_logImpl_append (k σ r) [toEntry (.inl (digestBytes salt ++ ivInput G.program)) σ] []
  rw [List.append_nil] at e
  rw [e, simulateQ_map, simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨u, -, rfl⟩ := hy
  exact lookH_append_of_some (by simp [toEntry, lookH, lookL, leftOf, pairLookup]) _

/-! ## The run of the simulation recorded -/

variable {G : SaltedGuest} {E₀ : PermutationEdges KeccakState}
  {B : Salt × Digest → OracleComp RandomPermutationOracles Records} {w : ℕ}
  {chk : Salt → Records → OracleComp KeccakCalls Unit}

theorem richProg_eq (salt : Salt) :
    richProg G E₀ B w chk salt = simAdversary G E₀ B salt >>= fun a ↦
      (fun v ↦ ((a, v), a.2.1 ++ a.2.2.1.filter (presetKept E₀))) <$> checkOver G w chk salt a.1 := by
  unfold richProg
  rw [withTranscript_simAdversary, bind_map_left]

/-- **The simulation's record** is the seed's queries and the second stage's that the list does not
answer. -/
theorem richProg_support_record {salt : Salt} {y}
    (hy : y ∈ support ((simulateQ lazyRandomPermutationOracles (richProg G E₀ B w chk salt)).run [])) :
    y.1.2 = y.1.1.1.2.1 ++ y.1.1.1.2.2.1.filter (presetKept E₀) := by
  rw [richProg_eq, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨p, -, hy⟩ := hy
  rw [simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨q, -, rfl⟩ := hy
  rfl

/-- **The simulation's record has its forward queries among the final edges**, a partial
bijection. -/
theorem richProg_support_edges {salt : Salt} {y}
    (hy : y ∈ support ((simulateQ lazyRandomPermutationOracles (richProg G E₀ B w chk salt)).run [])) :
    Common.IsPartialPerm y.2 ∧ ∀ x u, (.forward x, u) ∈ y.1.2 → (x, u) ∈ y.2 := by
  unfold richProg at hy
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨p, hp, hy⟩ := hy
  obtain ⟨hpp, hfw⟩ := fwd_mem_of_lazy_withTranscript _ hp
  rw [simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  have hs := suffix_of_mem_support_lazy _ hq
  have hpp' := simulateQ_run_preservesInv _ _ preservesInv_isPartialPerm_lazy _ _ hpp q hq
  exact ⟨hpp', fun x u h ↦ hs.subset (hfw x u h)⟩

/-- **The check answers the salt's string with the simulation's seed.** -/
theorem richProg_support_seed (hshape : CheckShape G chk) {salt : Salt} {y}
    (hy : y ∈ support ((simulateQ lazyRandomPermutationOracles (richProg G E₀ B w chk salt)).run []))
    (hev : y.1.1.1.1.evaluations G ≤ w) :
    lookH y.1.1.2.2 (digestBytes salt ++ ivInput G.program) = some y.1.1.1.2.2.2 := by
  rw [richProg_eq, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hy
  obtain ⟨p, hp, hy⟩ := hy
  rw [simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  unfold simAdversary at hp
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hp
  obtain ⟨s, hs, hp⟩ := hp
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hp
  obtain ⟨b, hb, hp⟩ := hp
  rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  have hs' : (s.1.1, s.2) ∈ support ((simulateQ lazyRandomPermutationOracles
      (keccak256With queryPermutation (digestBytes salt ++ ivInput G.program))).run []) := by
    rw [← lazy_withTranscript_map, support_map]
    exact ⟨s, hs, rfl⟩
  rw [← QueryImpl.simulateQ_compose] at hb
  have hsuf := suffix_of_mem_support_preset E₀ _ hb
  have hpp₁ : Common.IsPartialPerm s.2 :=
    simulateQ_run_preservesInv _ _ preservesInv_isPartialPerm_lazy _ [] Common.isPartialPerm_nil
      (s.1.1, s.2) hs'
  have hpp₂ := simulateQ_run_preservesInv _ _ (preservesInv_isPartialPerm_preset E₀) _ _ hpp₁ b hb
  exact check_log_seed hshape hs' hsuf hpp₂ hev q hq

/-! ## The event at the chain reading of the view -/

/-- Two lists of evaluations that hold a message's answers alike, with one answer in the second,
answer it alike. -/
theorem lookupEvaluation_eq_at {A B : List (Bytes × Digest)} {m : Bytes}
    (hAB : ∀ d, (m, d) ∈ A → (m, d) ∈ B) (hBA : ∀ d, (m, d) ∈ B → (m, d) ∈ A)
    (hu : ∀ d d', (m, d) ∈ B → (m, d') ∈ B → d = d') :
    lookupEvaluation A m = lookupEvaluation B m := by
  simp only [lookupEvaluation]
  rcases hA : A.find? (·.1 = m) with _ | ⟨m₁, d⟩
  · rcases hB : B.find? (·.1 = m) with _ | ⟨m₂, d'⟩
    · rw [hA, hB]
    · have hm := List.find?_some hB
      simp only [decide_eq_true_eq] at hm
      subst hm
      have := List.find?_eq_none.mp hA _ (hBA _ (List.mem_of_find?_eq_some hB))
      simp at this
  · have hm := List.find?_some hA
    simp only [decide_eq_true_eq] at hm
    subst hm
    have hmem := hAB _ (List.mem_of_find?_eq_some hA)
    obtain ⟨⟨m₂, d'⟩, hB⟩ : ∃ p, B.find? (·.1 = m₁) = some p :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hmem, by simp⟩)
    have hm := List.find?_some hB
    simp only [decide_eq_true_eq] at hm
    subst hm
    rw [hA, hB]
    simp only [Option.map_some]
    exact congrArg some (hu _ _ hmem (List.mem_of_find?_eq_some hB))

/-- The list of the event at the simulation's queries: the chains of the view, when the record is
the view's queries the simulation asks, and the list read off the record otherwise. -/
def viewList (E₀ : PermutationEdges KeccakState)
    (a : Records × PermutationTranscript × PermutationTranscript × Digest)
    (T : PermutationTranscript) (seed : Digest) : List Bytes :=
  if T = a.2.1 ++ a.2.2.1.filter (presetKept E₀) then chainList seed (a.2.1 ++ a.2.2.1)
  else queriedList seed T

theorem queriedList_sub_viewList (a : Records × PermutationTranscript × PermutationTranscript × Digest)
    (T : PermutationTranscript) (seed : Digest) (x : Bytes) (hx : x ∈ queriedList seed T) :
    x ∈ viewList E₀ a T seed := by
  unfold viewList
  split
  · rename_i hT
    refine chainListMonotone seed T _ ?_ x (queriedListInChainList seed T x hx)
    rw [hT]
    exact (List.Sublist.refl _).append List.filter_sublist
  · exact hx

/-- **An event at the chain reading of the view is an event at the simulation's answers**, when the
edges are good and the readings of the simulation's record agree. -/
theorem view_event_imp {salt σ : Digest} {T₁ T₂ T : PermutationTranscript}
    {L : PermutationEdges KeccakState} {ℓ : Log} {F : KeccakState → Option KeccakState}
    {records : ProofRecords}
    (hT : T = T₁ ++ T₂.filter (presetKept E₀)) (hpp : Common.IsPartialPerm L)
    (hfw : ∀ x u, (.forward x, u) ∈ T → (x, u) ∈ L)
    (hσ : lookH ℓ (digestBytes salt ++ ivInput G.program) = some σ)
    (hg : Good salt (some σ) E₀ L) (hag : ReadingsAgree T)
    (hev : QueriedEventsWith (chainAnswers ℓ (T₁ ++ T₂)) F G salt
      (fun seed ↦ chainList seed (T₁ ++ T₂)) records) :
    QueriedEventsWith (seenAnswers ℓ T) F G salt (fun seed ↦ chainList seed (T₁ ++ T₂))
      records := by
  have hsub : T.Sublist (T₁ ++ T₂) := by
    rw [hT]
    exact (List.Sublist.refl _).append List.filter_sublist
  have hfun : FwdFunctional T := fun x u u' h h' ↦ by
    have e1 := forwardLookup_of_mem hpp (hfw x u h)
    have e2 := forwardLookup_of_mem hpp (hfw x u' h')
    rw [e1] at e2
    exact Option.some_inj.mp e2
  have hlook : ∀ m, digestBytes σ <+: m →
      lookupEvaluation (chainEvaluations (T₁ ++ T₂)) m =
        lookupEvaluation (keccakEvaluationsOfTranscript T) m := by
    intro m hm
    rw [← hag.2]
    refine lookupEvaluation_eq_at (fun d h ↦ ?_) (fun d h ↦ chainEvaluations_mono hsub h)
      fun d d' h h' ↦ chainEvaluations_unique hfun h h'
    rw [hT]
    exact chainEvaluations_transfer hg (hT ▸ hfw) hm h
  refine queriedEventsWith_congr (σ' := σ) ?_ ?_ (fun x hx ↦ ?_) hev
  · simp only [chainAnswers, coreViewHash, hσ, Option.some_or]
  · simp only [seenAnswers, coreViewHash, hσ, Option.some_or]
  · simp only [chainAnswers, seenAnswers, coreViewHash, hlook x hx]

/-! ## The bound -/

/-- **The run of the simulation recorded**: a uniform salt, then the simulation recorded from no
edge. -/
noncomputable def richRun (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (chk : Salt → Records → OracleComp KeccakCalls Unit) :
    ProbComp (Salt × (((Records × PermutationTranscript × PermutationTranscript × Digest) ×
      Unit × Log) × PermutationTranscript) × PermutationEdges KeccakState) := do
  let salt ← $ᵗ Salt
  let z ← (simulateQ lazyRandomPermutationOracles (richProg G E₀ B w chk salt)).run []
  pure (salt, z)

theorem simLoggedRun_eq :
    simLoggedRun G E₀ B w chk = (fun z ↦ (z.1, ((z.2.1.1.1.1, z.2.1.1.2),
      z.2.1.1.1.2.1 ++ z.2.1.1.1.2.2.1), z.2.2)) <$> richRun G E₀ B w chk := by
  unfold simLoggedRun richRun
  rw [map_bind]
  refine bind_congr fun salt ↦ ?_
  rw [simProg_eq_map, simulateQ_map, StateT.run_map, bind_map_left, map_bind]
  simp only [map_pure]

theorem goodRun_eq :
    goodRun G E₀ B w chk = (fun z ↦ (z.1, (z.2.1.1.1.2.2.2, z.2.1.1.1.1, z.2.1.1.2), z.2.2)) <$>
      richRun G E₀ B w chk := by
  unfold goodRun richRun
  rw [map_bind]
  refine bind_congr fun salt ↦ ?_
  rw [← richProg_map_good, simulateQ_map, StateT.run_map, bind_map_left, map_bind]
  simp only [map_pure]

/-- The random-permutation experiment of the simulation with the views and the check. -/
noncomputable def richExperiment (G : SaltedGuest) (E₀ : PermutationEdges KeccakState)
    (B : Salt × Digest → OracleComp RandomPermutationOracles Records) (w : ℕ)
    (chk : Salt → Records → OracleComp KeccakCalls Unit) (salt : Salt) :
    ProbComp (((Records × PermutationTranscript × PermutationTranscript × Digest) × Unit × Log) ×
      PermutationTranscript) :=
  Rpm.runAdversaryThen (simAdversary G E₀ B salt) fun a ↦ checkWithin G w (chk salt) a.1

theorem prEvent_richRun_le (bound : ℝ≥0∞)
    (p : Salt → ((Records × PermutationTranscript × PermutationTranscript × Digest) ×
      Unit × Log) × PermutationTranscript → Prop)
    (h : ∀ salt, Pr{let z ← richExperiment G E₀ B w chk salt}[p salt z] ≤ bound) :
    Pr{let z ← richRun G E₀ B w chk}[p z.1 z.2.1] ≤ bound := by
  unfold richRun
  refine prEvent_bind_le_of_forall_le _ _ _ fun salt ↦ ?_
  rw [bind_pure_comp, prEvent_map]
  have := h salt
  rw [richExperiment, runAdversaryThen_simAdversary, StateT.run'_eq, prEvent_map] at this
  exact this

theorem prEvent_richRun_not_good_le (P₀ : ℕ) (hE : E₀.length ≤ P₀) (Q : ℕ)
    (hB : ∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q)
    (hw : seedBlocks G ≤ w) (hshape : CheckShape G chk) :
    Pr{let z ← richRun G E₀ B w chk}[¬ Good z.1 (some z.2.1.1.1.2.2.2) E₀ z.2.2] ≤
      P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ + ((Q + w : ℕ) : ℝ≥0∞) * stepBound P₀ (Q + w) +
        P₀ * (2 ^ 256 : ℝ≥0∞)⁻¹ * fresh (Q + w) := by
  have h := prEvent_goodRun_not_good_le G E₀ P₀ hE B Q hB w hw hshape
  rw [goodRun_eq, prEvent_map] at h
  exact h

theorem cost_withTranscript {α : Type} {A : OracleComp RandomPermutationOracles α} {n : ℕ}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost n) :
    Common.QueryCostAtMost (withTranscript A) Common.permutationCallCost n :=
  Common.isWeightBound_run_simulateQ transcriptImpl _ _ (fun t s ↦ by
    rcases t with n | q
    · have : (transcriptImpl (.inl n)).run s = (fun a ↦ (a, s)) <$>
          (liftM (RandomPermutationOracles.query (.inl n)) :
            OracleComp RandomPermutationOracles (RandomPermutationOracles.Range (.inl n))) := by
        simp [transcriptImpl]
      rw [this]
      exact Common.isWeightBound_map _ (Common.isWeightBound_query
        (spec := RandomPermutationOracles) _ (.inl n))
    · exact Common.isWeightBound_map _ (Common.isWeightBound_query
        (spec := RandomPermutationOracles) _ (.inr q))) hA []

/-- **The simulation of the list calls `π` and `π⁻¹` at most as often as the computation.** -/
theorem cost_presetAnswers {α : Type} {A : OracleComp RandomPermutationOracles α} {n : ℕ}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost n) :
    Common.QueryCostAtMost (simulateQ (presetAnswers E₀) A) Common.permutationCallCost n := by
  refine Common.isWeightBound_simulateQ (presetAnswers E₀) _ _ (fun t ↦ ?_) hA
  rcases t with n | q
  · exact Common.isWeightBound_query (spec := RandomPermutationOracles) _ (.inl n)
  · cases q with
    | forward y =>
      simp only [presetAnswers]
      split
      · exact Common.isWeightBound_pure _ _ _
      · exact Common.isWeightBound_query (spec := RandomPermutationOracles) _ (.inr (.forward y))
    | inverse y =>
      simp only [presetAnswers]
      split
      · exact Common.isWeightBound_pure _ _ _
      · exact Common.isWeightBound_query (spec := RandomPermutationOracles) _ (.inr (.inverse y))

/-- **The simulation with the views calls `π` and `π⁻¹` at most `seedBlocks G + Q` times.** -/
theorem cost_simAdversary {Q : ℕ}
    (hB : ∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) (salt : Salt) :
    Common.QueryCostAtMost (simAdversary G E₀ B salt) Common.permutationCallCost
      (seedBlocks G + Q) := by
  have hs := Common.keccak256With_cost (digestBytes salt ++ ivInput G.program)
  rw [seedBlocks_eq] at hs
  have h : Common.QueryCostAtMost (simAdversary G E₀ B salt) Common.permutationCallCost
      (seedBlocks G + (Q + 0)) := by
    unfold simAdversary
    exact (cost_withTranscript hs).bind fun s ↦
      (cost_presetAnswers (cost_withTranscript (hB _))).bind fun _ ↦ trivial
  exact h.mono (by omega)

/-- **The events of a proof at the chain reading, from preset edges.** -/
theorem saltedChainEventsPreset : SaltedChainEventsPreset := by
  intro G E₀ P₀ _ hE B Q hB w hrange
  by_cases hw : seedBlocks G ≤ w
  swap
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz ↦ ?_) bot_le
    have := seedBlocks_le_evaluations G z.2.1.1
    have := hz.1
    omega
  have hshape := checkShape_proof G
  set e : ℕ := Q + w
  -- the event of the simulation's run
  set evR : Salt → ((Records × PermutationTranscript × PermutationTranscript × Digest) ×
      Unit × Log) × PermutationTranscript → Prop := fun salt y ↦
    y.1.1.1.evaluations G ≤ w ∧
      QueriedEventsWith (seenAnswers y.1.2.2 y.2) (lookF y.1.2.2) G salt
        (viewList E₀ y.1.1 y.2) y.1.1.1.proofs
  have h1 : Pr{let z ← richRun G E₀ B w (proofCheck G)}[evR z.1 z.2.1] ≤
      idealAwarenessBound (e : ℝ≥0∞) :=
    prEvent_richRun_le _ _ fun salt ↦
      queriedEvents_le_of_run G salt (simAdversary G E₀ B salt) (·.1) Q (cost_simAdversary hB salt)
        w (viewList E₀) queriedList_sub_viewList
  have h2 : Pr{let z ← richRun G E₀ B w (proofCheck G)}[¬ ReadingsAgree z.2.1.2] ≤
      chainAgreementBound (e : ℝ≥0∞) :=
    prEvent_richRun_le _ (fun _ z ↦ ¬ ReadingsAgree z.2) fun salt ↦
      (prEvent_runAdversaryThen_disagree_le _ _ (cost_simAdversary hB salt) _).trans
        (chainAgreementBound_mono (by exact_mod_cast (show seedBlocks G + Q ≤ Q + w by omega)))
  have h3 := (prEvent_richRun_not_good_le P₀ hE Q hB hw hshape (chk := proofCheck G)).trans
    (by exact_mod_cast badSum_le P₀ e (by omega))
  refine (presetLoggedExperiment_le G E₀ B w (proofCheck G) fun salt z ↦
    z.1.1.evaluations G ≤ w ∧ QueriedEventsWith (chainAnswers z.1.2.2 z.2) (lookF z.1.2.2) G salt
      (fun seed ↦ chainList seed z.2) z.1.1.proofs).trans ?_
  rw [simLoggedRun_eq, prEvent_map]
  calc _ ≤ Pr{let z ← richRun G E₀ B w (proofCheck G)}[(evR z.1 z.2.1 ∨
          ¬ ReadingsAgree z.2.1.2) ∨ ¬ Good z.1 (some z.2.1.1.1.2.2.2) E₀ z.2.2] := by
        unfold richRun
        refine prEvent_mono_of_support _ _ _ fun z hz hev ↦ ?_
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨salt, -, y, hy, rfl⟩ := hz
        by_cases hg : Good salt (some y.1.1.1.2.2.2) E₀ y.2
        swap
        · exact Or.inr hg
        by_cases hag : ReadingsAgree y.1.2
        swap
        · exact Or.inl (Or.inr hag)
        refine Or.inl (Or.inl ?_)
        rcases hev with ⟨hwe, hev⟩ | hm
        swap
        · exact absurd hm hg.disj
        have hT := richProg_support_record hy
        obtain ⟨hpp, hfw⟩ := richProg_support_edges hy
        have hσ := richProg_support_seed hshape hy hwe
        refine ⟨hwe, ?_⟩
        have hlist : viewList E₀ y.1.1.1 y.1.2 = fun seed ↦ chainList seed
            (y.1.1.1.2.1 ++ y.1.1.1.2.2.1) := by
          funext seed
          simp only [viewList, hT, ↓reduceIte]
        rw [hlist]
        exact view_event_imp hT hpp hfw hσ hg hag hev
    _ ≤ Pr{let z ← richRun G E₀ B w (proofCheck G)}[evR z.1 z.2.1 ∨ ¬ ReadingsAgree z.2.1.2] +
          Pr{let z ← richRun G E₀ B w (proofCheck G)}[
            ¬ Good z.1 (some z.2.1.1.1.2.2.2) E₀ z.2.2] := prEvent_or_le _ _ _
    _ ≤ (idealAwarenessBound (e : ℝ≥0∞) + chainAgreementBound (e : ℝ≥0∞)) +
          presetBadBound P₀ (e : ℝ≥0∞) :=
        add_le_add ((prEvent_or_le _ _ _).trans (add_le_add h1 h2)) h3
    _ ≤ chainAwarenessBound (e : ℝ≥0∞) + presetBadBound P₀ (e : ℝ≥0∞) :=
        add_le_add (chainBound_le _) le_rfl

/-- **Awareness at the chain reading, from preset edges.** -/
theorem saltedChainAwarenessPreset : SaltedChainAwarenessPreset := by
  intro G E₀ P₀ hpp hE B Q hB w hrange
  refine le_trans (prEvent_mono _ _ _ ?_) (saltedChainEventsPreset G E₀ P₀ hpp hE B Q hB w hrange)
  rintro z ⟨hz, σ, hσ, p, hp, d, hd, h⟩
  exact ⟨hz, σ, hσ, p, hp, d, hd, h.elim Or.inl fun h ↦ Or.inr (Or.inl h)⟩

end Recursion.Salted
