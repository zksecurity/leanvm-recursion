/-
  Recursion.Salted.Ideal.Awareness

  Awareness against an ideal permutation, with the list the adversary's queries: the end
  statements `SaltedQueriedEventsRpm` and `SaltedAwarenessRpm`, proved.
-/

import Recursion.Salted.Ideal.Rpm
import Recursion.Rpm.Core

/-!
# Awareness with the list read off the queries

The experiment is the proof game's (`saltedExperiment` at `proofCheck`); the list under a seed `σ`
is read off the adversary's transcript (`queriedList σ T`), the answers are those the experiment
saw (`seenAnswers`).

**The transfer keeping the transcript** (`rpmT_le_rom`): in the world of two random functions the
transcript's Keccak-256 evaluations are the adversary's cached hash answers, so the list under `σ`
is the payloads of the keyed inputs under `σ` that the adversary's log answers
(`mem_queriedList`). On the ordered log `ℓ`, with the adversary's prefix `ℓA`:

* **The derived log** (`derive`, `Recursion/Salted/Proof/Derived.lean`) under the log's own seed `σ`
  reads a keyed input under `σ` at its payload; the list's table at the answers under `σ` is the
  table of the hash inputs of the derived prefix (`listedTable_queried`).
* **The listed run is the run of the log** (`listed_eq₂`, leanVM's word stability through
  `Recursion.Rom.listed_eq`'s argument at the verifier with a second public digest): without a
  failure of the derived log, and with no hash answer of the check past the adversary's log equal to
  a root of the proof (`Hits`), the verifier accepts through the derived prefix's inputs, with the
  history of the whole derived log. So `Unlisted` does not hold, and every other event of
  `QueriedEventsWith` is an event on the history read through all of the derived log's hash inputs:
  the potential on the derived log is one (`one_le_pot_of_event`).
* **The words the list leaves incomplete** need no event of their own: an unsupported member or
  residual that passes a query group is an escape of the doom of a proof's challenge groups on the
  derived log, whether or not the level's word is complete, and the potential rises by at most
  `2^-128` per query in expectation (`derivedPot_logStepBelow`): the query group's positions are
  fresh answers, drawn after the word is fixed.

`queried_hits_or_pot` is this on one log. The probability (`saltedQueriedEventsRpm`) adds the
potential's bound on at most `N = Q + w` queries, `N · (2^-128 + 6N/2^256)` (`prob_derivedPot_le`),
the hits of the at most `4w` roots of the checked proofs by the at most `w` answers of the check,
`w · 4w/2^256` (`prEvent_logged2T_hits_le`, `length_proofRecordRoots_le`), and the transfer's term.
`saltedAwarenessRpm` is its part for the two events of awareness.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Rpm Recursion.Rpm Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The list read off the transcript -/

theorem mem_queriedList (seed : Digest) (T : PermutationTranscript) (x : Bytes) :
    x ∈ queriedList seed T ↔ keyedInput seed x ∈ transcriptInputs T := by
  have hl : (digestBytes seed ++ List.replicate 240 (0 : UInt8)).length = 272 := by
    rw [List.length_append, digestBytes_length, List.length_replicate]
  unfold queriedList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, h⟩
    split at h
    · rename_i hpre
      cases h
      have : y = keyedInput seed (y.drop 272) := by
        rw [keyedInput, ← hpre, List.take_append_drop]
      rw [← this]
      exact hy
    · cases h
  · intro h
    refine ⟨_, h, ?_⟩
    rw [keyedInput, List.take_left' hl, ite_eq_left rfl, List.drop_left' hl]

/-! ## The listed run at the verifier with a second public digest -/

/-- The roots of an accepted run of the verifier with a second public digest are among the proof's
roots: its cost is `leanVmCost`. -/
theorem roots_mem_proofRoots₂ {H : Bytes → Option Digest} {F : KeccakState → Option KeccakState}
    {bytecode : List K} {publicInput second : Digest} {π : Proof} {seed : KeccakState} {b : Bool}
    {s' : VerifierProgramState} {hist : List Ev}
    (hx : xrun H F (SecondDigest.leanVmVerifierProgram₂ bytecode publicInput second)
      ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] = some (b, s', hist)) :
    ∀ r ∈ s'.roots, r.1 ∈ proofRoots π := by
  obtain ⟨t, ht, hl, hr⟩ := xrun_consumes H F _ _ _
    (SecondDigest.costLE_leanVmProgram₂ bytecode publicInput second) hx
  intro r hr'
  rcases hr r hr' with h1 | h1
  · simp at h1
  · refine pairDigests_prefix ?_ _ h1
    have hpre : t <+: π.stream := ⟨_, ht.symm⟩
    exact List.prefix_take_iff.mpr ⟨hpre, hl⟩

/-- The seeding with a second public digest reads only the IV input, which the list explains. -/
theorem seedRun_listed₂ (prog : LeanIsaProgram) (input : SecondDigest.PublicInput₂)
    (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState) (L : List Bytes) :
    (SecondDigest.seedOf₂ prog input).run (listedTable prog H L) F =
      (SecondDigest.seedOf₂ prog input).run H F := by
  simp [Seed.run, Seed.hsRun, SecondDigest.seedOf₂, SecondDigest.leanVmSeed₂, listedTable,
    listedAnswers, ivInput]

/-- **The listed run is the run of the log**, at the verifier with a second public digest: without
failure, if no entry past the `k`-th answers a root of the proof, a proof accepted with the log's
hash answers, and any permutation answers, is accepted with the hash answers the list of the first
`k` entries' inputs explains, with the same history. -/
theorem listed_eq₂ {Y : Type} {σs : Seeds Y} {prog : LeanIsaProgram}
    {input : SecondDigest.PublicInput₂} {π : Proof} {ℓ : Log} {k : ℕ}
    {F : KeccakState → Option KeccakState}
    (hf : ¬ Fail σs ℓ) (hb : RootsBefore π ℓ k)
    (hacc : Rom.verify (lookH ℓ) F (SecondDigest.seedOf₂ prog input)
      (SecondDigest.programOf₂ prog input) π = some true) :
    Rom.verify (listedTable prog (lookH ℓ) (hIns (ℓ.take k))) F (SecondDigest.seedOf₂ prog input)
        (SecondDigest.programOf₂ prog input) π = some true ∧
      listedHistory (SecondDigest.seededSecondDigest prog input) (lookH ℓ) F (hIns (ℓ.take k)) π =
        extractedHistory (lookH ℓ) F (SecondDigest.seedOf₂ prog input)
          (SecondDigest.programOf₂ prog input) π := by
  set Hl := listedTable prog (lookH ℓ) (hIns (ℓ.take k))
  have hmoves : ∀ {b : Bool} {s' : VerifierProgramState} {hist : List Ev} {seed : KeccakState},
      xrun (lookH ℓ) F (SecondDigest.programOf₂ prog input)
        ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] = some (b, s', hist) →
      ∀ r ∈ s'.roots, Moves (lookH ℓ) Hl r := fun hx r hr ↦
    moves_listed prog hf (hEntriesBefore_of (hb r.1 (roots_mem_proofRoots₂ hx r hr)))
  have hseed : (SecondDigest.seedOf₂ prog input).run Hl F =
      (SecondDigest.seedOf₂ prog input).run (lookH ℓ) F := seedRun_listed₂ _ _ _ _ _
  refine ⟨?_, ?_⟩
  · simp only [Rom.verify, bind, Option.bind_eq_some_iff] at hacc ⊢
    obtain ⟨seed, hs, hacc⟩ := hacc
    refine ⟨seed, hseed.trans hs, ?_⟩
    simp only [runProofWithHash, bind, Option.bind_eq_some_iff] at hacc ⊢
    obtain ⟨o, ho, hacc⟩ := hacc
    rcases o with _ | ⟨b, s'⟩
    · simp [pure] at hacc
    · obtain ⟨hist, hx⟩ := xrun_of_run (lookH ℓ) F _ _ [] ho
      exact ⟨some (b, s'), runWithHash_transfer F _ _ ho (hmoves hx), hacc⟩
  · obtain ⟨seed, s, hs, hx⟩ := xrun_of_verify hacc
    have hx' : xrun Hl F (SecondDigest.programOf₂ prog input)
        ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] = some (true, s,
          extractedHistory (lookH ℓ) F (SecondDigest.seedOf₂ prog input)
            (SecondDigest.programOf₂ prog input) π) :=
      xrun_transfer F _ _ _ hx (hmoves hx)
    have hseed' : (SecondDigest.seedOf₂ prog input).run Hl F = some seed := hseed.trans hs
    have hx2 := hx
    unfold extractedHistory at hx2
    simp only [Hl] at hx' hseed'
    unfold listedHistory extractedHistory extractedFrom
    rw [hseed', hs]
    simp only [hx', hx2]
    rfl

/-! ## The derived log of a prefix -/

section Derive

variable {s₀ iv : Bytes}

theorem derive_prefix (σ? : Option Digest) {ℓA ℓ : Log} (h : ℓA <+: ℓ) :
    derive s₀ iv σ? ℓA <+: derive s₀ iv σ? ℓ := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨derive s₀ iv σ? rest, by simp [derive, List.filterMap_append]⟩

/-- A hash entry of the derived log past the derived prefix comes from a hash entry of the log past
the prefix, with the same answer. -/
theorem mem_drop_derive (σ? : Option Digest) {ℓA ℓ : Log} (h : ℓA <+: ℓ) {y : Bytes} {r : Digest}
    (hy : .inl (y, r) ∈ (derive s₀ iv σ? ℓ).drop (derive s₀ iv σ? ℓA).length) :
    ∃ y₀, .inl (y₀, r) ∈ ℓ.drop ℓA.length := by
  obtain ⟨rest, rfl⟩ := h
  have e : derive s₀ iv σ? (ℓA ++ rest) = derive s₀ iv σ? ℓA ++ derive s₀ iv σ? rest := by
    simp [derive, List.filterMap_append]
  rw [e, List.drop_left] at hy
  rw [List.drop_left]
  obtain ⟨e₀, he₀, hd⟩ := List.mem_filterMap.1 hy
  rcases e₀ with ⟨y₀, d⟩ | p
  · simp only [deriveEntry, Option.map_eq_some_iff] at hd
    obtain ⟨x, -, hx⟩ := hd
    cases hx
    exact ⟨y₀, he₀⟩
  · simp [deriveEntry] at hd

end Derive

/-! ## The roots of the checked proofs -/

/-- **The roots the checked proofs can carry**: for records of at most `w` evaluations, the roots
of every proof of their proof records; none otherwise. -/
def proofRecordRoots (G : SaltedGuest) (w : ℕ) (a : Records) : List Digest :=
  if a.evaluations G ≤ w then a.proofs.proofs.flatMap fun p ↦ proofRoots p.2 else []

theorem mem_proofRecordRoots {G : SaltedGuest} {w : ℕ} {a : Records} (hw : a.evaluations G ≤ w)
    {p : NodeStatement × Proof} (hp : p ∈ a.proofs.proofs) {r : Digest} (hr : r ∈ proofRoots p.2) :
    r ∈ proofRecordRoots G w a := by
  rw [proofRecordRoots, ite_eq_left hw]
  exact List.mem_flatMap.2 ⟨p, hp, hr⟩

theorem leanVmCost_le : leanVmCost ≤ 4 * 12674 := by
  have h := leanVmQueryBound_eq
  unfold leanVmQueryBound at h
  omega

/-- **At most `4w` roots**: a checked proof takes at least `12674` evaluations and carries at most
`leanVmCost ≤ 4 · 12674` roots. -/
theorem length_proofRecordRoots_le (G : SaltedGuest) (w : ℕ) (a : Records) :
    (proofRecordRoots G w a).length ≤ 4 * w := by
  unfold proofRecordRoots
  split
  · rename_i hw
    rw [List.length_flatMap]
    have h1 : ((a.proofs.proofs.map fun p ↦ (proofRoots p.2).length)).sum ≤
        (a.proofs.proofs.map fun p ↦ 4 * (statementEvaluations p.1 + proofEvaluations p.2)).sum :=
      List.sum_le_sum fun p _ ↦ (length_proofRoots_le p.2).trans
        (leanVmCost_le.trans (by unfold proofEvaluations; omega))
    have h2 : (a.proofs.proofs.map fun p ↦ 4 * (statementEvaluations p.1 + proofEvaluations p.2)).sum =
        4 * (a.proofs.proofs.map fun p ↦ statementEvaluations p.1 + proofEvaluations p.2).sum := by
      rw [List.sum_map_mul_left]
    have h3 : (a.proofs.proofs.map fun p ↦ statementEvaluations p.1 + proofEvaluations p.2).sum ≤
        a.evaluations G := by
      unfold Records.evaluations
      dsimp only
      omega
    omega
  · simp

/-! ## One log -/

/-- **An event of a proof on one log**: on the log `ℓ` that extends the adversary's log `ℓA` and
the answers `ℓV` of the check, with the list under each seed the payloads of the keyed inputs the
adversary's log answers, an event of `QueriedEventsWith` at the answers the experiment saw is a hit
of a root of a checked proof by a hash answer past the adversary's log, or makes the potential on
the derived log one. -/
theorem queried_hits_or_pot (G : SaltedGuest) (salt : Salt) (w : ℕ) (a : Records)
    {ℓA ℓ ℓV : Log} (hpre : ℓA <+: ℓ)
    (hH : ∀ x d, lookH ℓV x = some d → lookH ℓ x = some d)
    (hF : ∀ s u, lookF ℓV s = some u → lookF ℓ s = some u)
    (L : Digest → List Bytes) (hL : ∀ σ x, x ∈ L σ ↔ lookH ℓA (keyedInput σ x) ≠ none)
    (hw : a.evaluations G ≤ w)
    (hev : QueriedEventsWith (coreViewHash ℓV fun x ↦ lookH ℓA x) (lookF ℓV) G salt L a.proofs) :
    Hits (proofRecordRoots G w a) ℓA ℓ ∨
      1 ≤ derivedPot (digestBytes salt ++ ivInput G.program) (ivInput G.program) ℓ := by
  set s₀ := digestBytes salt ++ ivInput G.program
  set iv := ivInput G.program
  set H := coreViewHash ℓV fun x ↦ lookH ℓA x
  have hle : ∀ x d, H x = some d → lookH ℓ x = some d := by
    intro x d h
    simp only [H, coreViewHash] at h
    rcases hV : lookH ℓV x with _ | d'
    · rw [hV] at h
      exact lookH_of_prefix hpre h
    · rw [hV] at h
      cases h
      exact hH x _ hV
  have hHA : ∀ x, lookH ℓA x ≠ none → H x ≠ none := by
    intro x hx
    simp only [H, coreViewHash]
    rcases lookH ℓV x with _ | d'
    · exact hx
    · simp
  obtain ⟨σ, hσ, p, hp, d, hd, hev⟩ := hev
  have hσ' : lookH ℓ s₀ = some σ := hle _ _ hσ
  set ℓ' := derive s₀ iv (some σ) ℓ
  have hpot : derivedPot s₀ iv ℓ =
      pot anyProofDoom SecondDigest.leanVmSeeds₂ SecondDigest.anyProgram₂ ℓ' := by
    unfold derivedPot; rw [hσ']
  rw [hpot]
  by_cases hf : Fail SecondDigest.leanVmSeeds₂ ℓ'
  · right
    simp only [pot, hf, ↓reduceIte, le_refl]
  by_cases hhit : Hits (proofRecordRoots G w a) ℓA ℓ
  · exact Or.inl hhit
  right
  have hs : ∀ σ x, s₀ ≠ keyedInput σ x := fun σ x ↦ saltString_ne_keyedInput _ salt σ x
  set input : SecondDigest.PublicInput₂ := ⟨PublicInput.ofDigest d, PublicInput.ofDigest σ⟩
  set prog := G.program
  set V := SecondDigest.seededSecondDigest prog input
  set answers := keyedAnswersWith H G σ
  have hiv' : lookH ℓ' iv = some σ := by rw [lookH_derive_iv, hσ']
  have hans : ∀ x v, answers x = some v → lookH ℓ' x = some v := by
    intro x v h
    simp only [answers, keyedAnswersWith, keyedHashWith] at h
    split at h
    · rename_i hx
      cases h
      rw [hx]
      exact hiv'
    · rename_i hx
      rw [lookH_derive_keyed hs σ ℓ hx]
      exact hle _ _ h
  have hFl : ∀ s u, lookF ℓV s = some u → lookF ℓ' s = some u := by
    rw [lookF_derive]
    exact hF
  have hacc0 : Accepted V answers (lookF ℓV) p.2 := by
    rcases hev with h | ⟨i, ⟨h, -⟩, -⟩ | h | ⟨i, ⟨h, -⟩, -⟩
    · exact h.1
    · exact h
    · exact h.1
    · exact h
  have hmid : Accepted V (lookH ℓ') (lookF ℓV) p.2 := accepted_mono hans (fun _ _ h ↦ h) hacc0
  have hacc : Accepted V (lookH ℓ') (lookF ℓ') p.2 := accepted_mono hans hFl hacc0
  set ℓA' := derive s₀ iv (some σ) ℓA
  have hpre' : ℓA' <+: ℓ' := derive_prefix _ hpre
  have htake : ℓ'.take ℓA'.length = ℓA' := (List.prefix_iff_eq_take.mp hpre').symm
  have hb : RootsBefore p.2 ℓ' ℓA'.length := by
    intro r hr y hy
    obtain ⟨y₀, hy₀⟩ := mem_drop_derive _ hpre hy
    exact hhit ⟨y₀, r, mem_proofRecordRoots hw hp hr, hy₀⟩
  obtain ⟨hl, hhist⟩ := listed_eq₂ (σs := SecondDigest.leanVmSeeds₂) hf hb hmid
  rw [htake] at hl hhist
  have htab : listedTable prog answers (L σ) = listedTable prog (lookH ℓ') (hIns ℓA') := by
    funext x
    simp only [listedTable, listedAnswers]
    by_cases hx : x = iv
    · rw [ite_eq_left (hx ▸ List.mem_cons_self), ite_eq_left (hx ▸ List.mem_cons_self), hx, hiv']
      simp [answers, keyedAnswersWith, iv]
    · have hmem : x ∈ iv :: L σ ↔ x ∈ iv :: hIns ℓA' := by
        simp only [List.mem_cons, hx, false_or, hL, mem_hIns_iff', ℓA',
          lookH_derive_keyed hs σ ℓA hx]
      by_cases hm : x ∈ iv :: L σ
      · rw [ite_eq_left hm, ite_eq_left (hmem.1 hm)]
        have hk : lookH ℓA (keyedInput σ x) ≠ none := by
          simpa only [List.mem_cons, hx, false_or, hL] using hm
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hHA _ hk)
        have hax : answers x = H (keyedInput σ x) := by
          simp only [answers, keyedAnswersWith, keyedHashWith]
          split
          · rename_i h
            exact absurd h hx
          · rfl
        rw [hax, hv, lookH_derive_keyed hs σ ℓ hx, hle _ _ hv]
      · rw [ite_eq_right hm, ite_eq_right (fun h ↦ hm (hmem.2 h))]
  have hhist' : listedHistory V answers (lookF ℓV) (L σ) p.2 =
      listedHistory V (lookH ℓ') (lookF ℓ') (hIns ℓ') p.2 := by
    have e1 : listedHistory V answers (lookF ℓV) (L σ) p.2 =
        listedHistory V (lookH ℓ') (lookF ℓV) (hIns ℓA') p.2 := by
      unfold listedHistory
      rw [htab]
    have e2 : listedHistory V (lookH ℓ') (lookF ℓ') (hIns ℓ') p.2 =
        extractedHistory (lookH ℓ') (lookF ℓ') (SecondDigest.seedOf₂ prog input)
          (SecondDigest.programOf₂ prog input) p.2 := by
      unfold listedHistory
      rw [listedTable_hIns]
    rw [e1, hhist, e2]
    exact extractedHistory_mono hFl hmid
  have hev' : BadGroup V (lookH ℓ') (lookF ℓ') (hIns ℓ') p.2 ∨
      ∃ i, QueryPassAt V (lookH ℓ') (lookF ℓ') (hIns ℓ') p.2 i := by
    rcases hev with ⟨-, hnot⟩ | ⟨i, ⟨-, o, ho, hq⟩, -⟩ | ⟨-, h₁, h₂, hp₂, hb₁, hg, hbad⟩ |
        ⟨i, ⟨-, o, ho, hq⟩, -⟩
    · exact absurd (by rw [htab]; exact hl) hnot
    · rw [hhist'] at ho hq
      exact Or.inr ⟨i, hacc, o, ho, hq⟩
    · rw [hhist'] at hp₂
      exact Or.inl ⟨hacc, h₁, h₂, hp₂, hb₁, hg, hbad⟩
    · rw [hhist'] at ho hq
      exact Or.inr ⟨i, hacc, o, ho, hq⟩
  exact one_le_pot_of_event prog input hf hacc hev'

/-! ## The probability -/

/-- **The potential on the final log is rarely one**: on the final log of a run of at most `N`
queries, the potential on the derived log is one with probability at most
`N · (2^-128 + 6N/2^256)`. -/
theorem prob_derivedPot_le {α : Type} (G : SaltedGuest) (salt : Salt)
    (Y : OracleComp KeccakCalls α) (N : ℕ) (hY : IsTotalQueryBound Y N) :
    Pr{let z ← (simulateQ loggedRO Y).run []}[
      1 ≤ derivedPot (digestBytes salt ++ ivInput G.program) (ivInput G.program) z.2] ≤
      N * ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((6 * N : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hb := prEvent_run_loggedRO_le_of_freshStepBelow N
    (derivedPot_logStepBelow (s₀ := digestBytes salt ++ ivInput G.program) (iv := ivInput G.program)
      (fun σ x ↦ saltString_ne_keyedInput _ salt σ x) N) Y N hY [] (by simp)
    (fun _ ℓ ↦ 1 ≤ derivedPot (digestBytes salt ++ ivInput G.program) (ivInput G.program) ℓ)
    (fun _ _ h ↦ h)
  rw [derivedPot_nil, zero_add] at hb
  exact hb

/-- **The bound's arithmetic**: the hits, the potential and the transfer's term make at most
`idealAwarenessBound N`. -/
theorem awarenessBound_le (w N : ℕ) (hw : w ≤ N) :
    (w : ℝ≥0∞) * (((4 * w : ℕ) : ℝ≥0∞) / 2 ^ 256) +
        N * ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((6 * N : ℕ) : ℝ≥0∞) / 2 ^ 256) + rpmError N ≤
      idealAwarenessBound N := by
  have hw' : (w : ℝ≥0∞) ≤ N := by exact_mod_cast hw
  have h1 : (w : ℝ≥0∞) * (((4 * w : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤ 4 * (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 := by
    rw [Nat.cast_mul, mul_div_assoc, ← mul_assoc, mul_comm (w : ℝ≥0∞), mul_assoc, natCast_mul_div,
      ← mul_assoc]
    gcongr
    norm_num
  have h2 : (N : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((6 * N : ℕ) : ℝ≥0∞) / 2 ^ 256) =
      N * proofError + 6 * (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 := by
    have h6 : ((6 * N : ℕ) : ℝ≥0∞) / 2 ^ 256 = 6 * ((N : ℝ≥0∞) / 2 ^ 256) := by
      push_cast
      rw [mul_div_assoc]
    rw [mul_add, h6, mul_left_comm, natCast_mul_div, proofError, ← mul_assoc]
  rw [h2, rpmError_eq, idealAwarenessBound]
  calc (w : ℝ≥0∞) * (((4 * w : ℕ) : ℝ≥0∞) / 2 ^ 256) +
          (N * proofError + 6 * (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256) + (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 508
      ≤ 4 * (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 +
          (N * proofError + 6 * (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256) + (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 508 := by
        gcongr
    _ = N * proofError + 10 * (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 + (N : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 508 := by
        ring

/-- **The events of a proof at the list read off the queries, against an ideal permutation.** -/
theorem saltedQueriedEventsRpm : SaltedQueriedEventsRpm := by
  intro G B Q hB w salt
  by_cases hw : seedBlocks G ≤ w
  swap
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ ⟨hz, _⟩ ↦ ?_) bot_le
    have := seedBlocks_le_evaluations G z.1.1
    omega
  set V := checkWithin G w (proofCheck G salt)
  have hVd : ∀ r, DuplexVm (V r) [] := fun r ↦ by
    simp only [V, checkWithin]
    split
    · exact duplexVm_withLog (duplexVm_proofCheck G salt r)
    · trivial
  have hVc : ∀ r, Common.QueryCostAtMost (V r) Recursion.Salted.hashBlocks (w - seedBlocks G) :=
    fun r ↦ by
      simp only [V, checkWithin]
      split
      · exact cost_withLog _ ((cost_proofCheck' G salt r).mono (by omega))
      · trivial
  set E := fun (a : Records) (v : Unit × Log) (t : Bytes → Option Digest) ↦
    a.evaluations G ≤ w ∧ ∃ L : Digest → List Bytes,
      (∀ σ x, x ∈ L σ ↔ t (keyedInput σ x) ≠ none) ∧
        QueriedEventsWith (coreViewHash v.2 t) (lookF v.2) G salt L a.proofs
  obtain ⟨A', hA', h1⟩ := rpmT_le_rom (seededAdversary G B salt) (seedBlocks G + Q)
    (cost_seededAdversary G hB salt) V hVd (w - seedBlocks G) (fun r ↦ hashBlocks_eq ▸ hVc r) E
  have e : seedBlocks G + Q + (w - seedBlocks G) = Q + w := by omega
  rw [e] at h1
  have hV : ∀ r, IsTotalQueryBound (V r) (w - seedBlocks G) := fun r ↦
    isTotalQueryBound_of_hashBlocks (hVc r)
  have hH := prEvent_logged2T_hits_le A' V _ hV (proofRecordRoots G w) (4 * w)
    (length_proofRecordRoots_le G w)
  have hY : IsTotalQueryBound (A' >>= fun a ↦ (fun b ↦ (a, b)) <$> V a) (Q + w) :=
    (isTotalQueryBound_logged hA' hV).mono (by omega)
  have hP := prob_derivedPot_le G salt _ (Q + w) hY
  have eP := congrArg (fun d ↦ Pr{let y ← d}[
      1 ≤ derivedPot (digestBytes salt ++ ivInput G.program) (ivInput G.program) y.2])
    (logged2T_final A' V)
  simp only [prEvent_map] at eP
  rw [← eP] at hP
  have hrom : Pr{let y ← (simulateQ KeccakCalls.randomOracle A').run ∅ >>= fun p ↦
        (fun v ↦ (p.1, v, p.2)) <$> (simulateQ KeccakCalls.randomOracle (V p.1)).run' p.2}[
        E y.1 y.2.1 (fun m ↦ y.2.2 (.inl m))] ≤
      ((w - seedBlocks G : ℕ) : ℝ≥0∞) * (((4 * w : ℕ) : ℝ≥0∞) / 2 ^ 256) +
        ((Q + w : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((6 * (Q + w) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
    rw [roExpT_eq_logged, prEvent_map]
    refine (prEvent_mono_of_support _ _ _ fun y hy hEy ↦ ?_).trans
      ((prEvent_or_le _ _ _).trans (add_le_add hH hP))
    rw [logged2T, mem_support_bind_iff] at hy
    obtain ⟨p, -, hy⟩ := hy
    rw [support_map] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    obtain ⟨hpre, hlook⟩ := simulateQ_look_of_mem_support (V p.1) p.2 r hr
    obtain ⟨hwe, L, hL, hev⟩ := hEy
    have hl := hlook r.2 (List.prefix_refl _)
    simp only [V, checkWithin, hwe, ↓reduceIte] at hl
    rcases queried_hits_or_pot G salt w p.1 hpre (fun x d h ↦ recorded_lookH hl h)
        (fun s u h ↦ recorded_lookF hl h) L (fun σ x ↦ hL σ x) hwe hev with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hwle : ((w - seedBlocks G : ℕ) : ℝ≥0∞) * (((4 * w : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
      (w : ℝ≥0∞) * (((4 * w : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
    gcongr
    exact_mod_cast Nat.sub_le w (seedBlocks G)
  have hstep : Pr{let z ← saltedExperiment G B salt w (proofCheck G salt)}[
      z.1.1.evaluations G ≤ w ∧ QueriedEventsWith (seenAnswers z.1.2.2 z.2) (lookF z.1.2.2) G salt
        (fun seed ↦ queriedList seed z.2) z.1.1.proofs] ≤
      Pr{let z ← runAdversaryThen (seededAdversary G B salt) V}[
        E z.1.1 z.1.2 (lookupEvaluation (keccakEvaluationsOfTranscript z.2))] :=
    prEvent_mono _ _ _ fun z hz ↦ ⟨hz.1, fun σ ↦ queriedList σ z.2,
      fun σ x ↦ (mem_queriedList σ z.2 x).trans (mem_inputs_iff _ _), hz.2⟩
  refine hstep.trans ?_
  refine (h1.trans (add_le_add (hrom.trans (add_le_add hwle le_rfl)) le_rfl)).trans ?_
  exact awarenessBound_le w (Q + w) (by omega)

/-- **Awareness against an ideal permutation, with the list the adversary's queries.** -/
theorem saltedAwarenessRpm : SaltedAwarenessRpm := by
  intro G B Q hB w salt
  refine le_trans (prEvent_mono _ _ _ ?_) (saltedQueriedEventsRpm G B Q hB w salt)
  rintro z ⟨hz, σ, hσ, p, hp, d, hd, h⟩
  exact ⟨hz, σ, hσ, p, hp, d, hd, h.elim Or.inl fun h ↦ Or.inr (Or.inl h)⟩

end Recursion.Salted
