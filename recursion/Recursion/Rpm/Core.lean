/-
  Recursion.Rpm.Core

  The core's events in the random-permutation model, for a list of records, the list of hash
  inputs the Keccak-256 evaluations of the adversary's own transcript.
-/

import Recursion.Rpm.WithLog
import Recursion.Rpm.ListCollision
import Recursion.Rom.Core
import Recursion.Rom.Mono

/-!
# Awareness and escape in the random-permutation model

An adversary with coins, querying `π` and `π⁻¹` at most `Q` times, outputs a list of records
(statements and proofs). The experiment (`Rpm.runAdversaryThen`: Keccak-256 the sponge over `π`,
Keccak-f[1600] `π`) verifies the first `N` records and records the answers it got (`withLog`). The
answers the events read are those the experiment saw: its answers, then the Keccak-256 evaluations
of the adversary's transcript (`viewAnswers`-style, `coreViewHash`); the permutation's are the
experiment's; the list is the transcript's evaluations' inputs (`transcriptInputs`), as leanVM's
extractor reads it. **`coreEvents_rpm`**: the probability that some record of the first `N` is
`Unlisted`, an `IncompleteEscape` or a `CompleteEscape` at those answers is at most

  `(Q + 12674 N) · (2^-128 + failBound (Q + 12674 N)) + 12674 N · N · leanVmCost / 2^256`
  `+ rpmError (Q + N · 12674 · 2^30)`.

The proof: the transfer keeping the transcript (`rpmT_le_rom`), whose evaluations become the
adversary's cached hash answers; then, on the ordered log, the answers seen are answers of the
final log (`recorded_lookH`, `recorded_lookF`), the list's table at the seen hash answers is the
table at the log's (`listedTable_view_eq`), and more answers keep the accepted run and its history
(`accepted_mono`, `extractedHistory_mono`), so the events are those of `coreEvents_rom`'s
argument: a failure of the log, a fresh verifier answer equal to a root a proof carries, or doom
on an accepted record.
-/

namespace Recursion.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Rpm Recursion.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open OracleComp OracleSpec
open scoped ENNReal

/-- A core event at a record, at the hash answers `H`, the permutation answers `F` and the list
`L`. -/
def CoreEventAt (z : Statement × Proof) (H : Bytes → Option Digest)
    (F : KeccakState → Option KeccakState) (L : List Bytes) : Prop :=
  Unlisted z.1.1 z.1.2 H F L z.2 ∨ IncompleteEscape z.1.1 z.1.2 H F L z.2 ∨
    CompleteEscape z.1.1 z.1.2 H F L z.2

/-- The hash answers the experiment saw: its own, then the adversary's table. -/
def coreViewHash (ℓV : Log) (t : Bytes → Option Digest) : Bytes → Option Digest :=
  fun x ↦ (lookH ℓV x).or (t x)

/-- The experiment: verify the first `N` records, recording the answers. -/
def coreCheck (N : ℕ) (zs : List (Statement × Proof)) : OracleComp KeccakCalls (Bool × Log) :=
  withLog (verifyAll leanVmSeeds anyProgram (zs.take N))

/-! ## The verifier's discipline and cost -/

theorem duplexVm_verifierFam (z : Statement × Proof) :
    DuplexVm (verifierFam leanVmSeeds anyProgram z) [] := by
  rw [verifierFam_leanVm, verifierComp_leanVm]
  exact duplexVm_verifier z.1.1 z.1.2 z.2

theorem cost_verifierFam (z : Statement × Proof) :
    Common.QueryCostAtMost (verifierFam leanVmSeeds anyProgram z) hashBlocks verifierPermCalls := by
  rw [verifierFam_leanVm, verifierComp_leanVm]
  exact isWeightBound_verifier z.1.1 z.1.2 z.2

theorem duplexVm_verifyAll : ∀ zs : List (Statement × Proof),
    DuplexVm (verifyAll leanVmSeeds anyProgram zs) []
  | [] => trivial
  | z :: zs => (duplexVm_verifierFam z).bind fun _ ↦ duplexVm_verifyAll zs

theorem cost_verifyAll : ∀ zs : List (Statement × Proof),
    Common.QueryCostAtMost (verifyAll leanVmSeeds anyProgram zs) hashBlocks
      (zs.length * verifierPermCalls)
  | [] => trivial
  | z :: zs => by
    rw [verifyAll, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (cost_verifierFam z).bind fun _ ↦ cost_verifyAll zs

/-! ## The hits on the two-stage log -/

theorem prEvent_logged2T_hits_le {α β : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls β) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (T : α → List Digest) (M : ℕ) (hT : ∀ a, (T a).length ≤ M) :
    Pr{let w ← logged2T A V}[¬ w.1.2 <+: w.2.2 ∨ Hits (T w.1.1) w.1.2 w.2.2] ≤
      QV * ((M : ℝ≥0∞) / 2 ^ 256) := by
  unfold logged2T
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ ind (Hits (T p.1) p.2 ℓ)
  have hdrop : ∀ (ℓ : Log) (e : Entry), (ℓ ++ [e]).drop p.2.length ⊆ ℓ.drop p.2.length ++ [e] := by
    intro ℓ e x hx
    rw [List.drop_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_of_mem_drop hx)
  have hΦ : LogFreshStepBound Φ ((M : ℝ≥0∞) / 2 ^ 256) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ t _ ↦ ?_, fun ℓ t _ ↦ ?_⟩
    · have hstep : ∀ u, Φ (ℓ ++ [.inl (t, u)]) ≤ ind (u ∈ T p.1) + Φ ℓ := fun u ↦ by
        refine (ind_mono ?_).trans ((ind_or_le _ _).trans (le_of_eq (add_comm _ _)))
        rintro ⟨y, r, hr, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact Or.inl ⟨y, r, hr, hx⟩
        · rw [List.mem_singleton] at hx
          cases hx
          exact Or.inr hr
      have h1 : (∑ u, Φ (ℓ ++ [.inl (t, u)])) / Fintype.card Digest ≤
          (∑ u, (ind (u ∈ T p.1) + Φ ℓ)) / Fintype.card Digest :=
        ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hstep u) _
      rw [avg_add_const] at h1
      refine h1.trans ?_
      have h2 : (∑ u, ind (u ∈ T p.1)) / Fintype.card Digest ≤ (M : ℝ≥0∞) / 2 ^ 256 := by
        rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
        exact ENNReal.div_le_div_right ((sum_ind_mem_le _).trans (by exact_mod_cast hT p.1)) _
      rw [add_comm]
      exact add_le_add le_rfl h2
    · have hstep : ∀ u, Φ (ℓ ++ [.inr (t, u)]) ≤ Φ ℓ := fun u ↦ by
        refine ind_mono ?_
        rintro ⟨y, r, hr, hx⟩
        rcases List.mem_append.mp (hdrop ℓ _ hx) with hx | hx
        · exact ⟨y, r, hr, hx⟩
        · simp at hx
      exact (avg_le_of_le hstep).trans le_self_add
  dsimp only
  refine (prEvent_run_loggedRO_le_of_freshStepBound hΦ (V p.1) QV (hV p.1) p.2
    (fun _ ℓ ↦ ¬ p.2 <+: ℓ ∨ Hits (T p.1) p.2 ℓ) ?_).trans ?_
  · intro z hz hev
    have hpre := (simulateQ_look_of_mem_support _ p.2 z hz).1
    rcases hev with hn | hr
    · exact absurd hpre hn
    · exact (ind_of hr).ge
  · simp [Φ, Hits, ind]

/-! ## The seen answers and the log's -/

theorem mem_hIns_iff (ℓ : Log) (x : Bytes) : x ∈ hIns ℓ ↔ lookH ℓ x ≠ none := by
  rw [Ne, lookL_eq_none_iff, not_not]
  rfl

/-- The IV input of an accepted proof is answered. -/
theorem ivInput_answered {H : Bytes → Option Digest} {F : KeccakState → Option KeccakState}
    {prog : LeanIsaProgram} {input : PublicInput} {π : Proof}
    (h : Rom.verify H F (Recursion.seedOf prog input) (Recursion.programOf prog input) π = some true) :
    H (ivInput prog) ≠ none := by
  simp only [Rom.verify, bind, Option.bind_eq_some_iff] at h
  obtain ⟨seed, hs, -⟩ := h
  simp only [Seed.run, Seed.hsRun, Recursion.seedOf, leanVmSeed, bind, Option.bind_eq_some_iff,
    pure] at hs
  obtain ⟨ds, ⟨d, hd, -⟩, -⟩ := hs
  rw [ivInput, hd]
  simp

/-- **The list's table at the seen answers is the table at the log's.** -/
theorem listedTable_view_eq {prog : LeanIsaProgram} {Hv : Bytes → Option Digest} {ℓA ℓ : Log}
    {L : List Bytes} (hL : ∀ x, x ∈ L ↔ lookH ℓA x ≠ none)
    (hle : ∀ x d, Hv x = some d → lookH ℓ x = some d)
    (hA : ∀ x, lookH ℓA x ≠ none → Hv x ≠ none) (hiv : Hv (ivInput prog) ≠ none) :
    listedTable prog Hv L = listedTable prog (lookH ℓ) (hIns ℓA) := by
  funext x
  have hmem : x ∈ ivInput prog :: L ↔ x ∈ ivInput prog :: hIns ℓA := by
    simp only [List.mem_cons, hL, mem_hIns_iff]
  simp only [listedTable, listedAnswers, hmem]
  split
  · rename_i hx
    have hne : Hv x ≠ none := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hiv
      · exact hA x ((mem_hIns_iff _ _).mp hx)
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
    rw [hd, hle x d hd]
  · rfl

/-- **The events at the seen answers are the log's**: without failure and with no fresh verifier
answer equal to a root of the proof, a core event at the seen answers is doom on a record accepted
with the log's answers. -/
theorem doomed_of_view {z : Statement × Proof} {ℓA ℓ ℓV : Log} {L : List Bytes}
    (hL : ∀ x, x ∈ L ↔ lookH ℓA x ≠ none) (hpre : ℓA <+: ℓ)
    (hH : ∀ x d, lookH ℓV x = some d → lookH ℓ x = some d)
    (hF : ∀ s u, lookF ℓV s = some u → lookF ℓ s = some u)
    (hf : ¬ Fail leanVmSeeds ℓ) (hb : RootsBefore z.2 ℓ ℓA.length)
    (hev : CoreEventAt z (coreViewHash ℓV fun x ↦ lookH ℓA x) (lookF ℓV) L) :
    Doomed anyCert leanVmSeeds z (cacheOf ℓ) := by
  set Hv := coreViewHash ℓV fun x ↦ lookH ℓA x
  have hle : ∀ x d, Hv x = some d → lookH ℓ x = some d := by
    intro x d h
    simp only [Hv, coreViewHash] at h
    rcases hV : lookH ℓV x with _ | d'
    · rw [hV] at h
      exact lookH_of_prefix hpre h
    · rw [hV] at h
      cases h
      exact hH x _ hV
  have hA : ∀ x, lookH ℓA x ≠ none → Hv x ≠ none := by
    intro x hx
    simp only [Hv, coreViewHash]
    rcases lookH ℓV x with _ | d'
    · exact hx
    · simp
  have hacc : Accepted z.1.1 z.1.2 Hv (lookF ℓV) z.2 := by
    rcases hev with h | h | h
    · exact h.1
    · exact h.1
    · exact h.1
  have hmid : Rom.verify (lookH ℓ) (lookF ℓV) (Recursion.seedOf z.1.1 z.1.2)
      (Recursion.programOf z.1.1 z.1.2) z.2 = some true := accepted_mono hle (fun _ _ h ↦ h) hacc
  have hfull : Rom.verify (lookH ℓ) (lookF ℓ) (Recursion.seedOf z.1.1 z.1.2)
      (Recursion.programOf z.1.1 z.1.2) z.2 = some true := accepted_mono hle hF hacc
  have htable := listedTable_view_eq (prog := z.1.1) hL hle hA (ivInput_answered hacc)
  have htake : ℓA = ℓ.take ℓA.length := List.prefix_iff_eq_take.mp hpre
  rw [htake] at htable
  obtain ⟨hl, hhist⟩ := listed_eq (x := z.1) (F := lookF ℓV) hf hb hmid
  have hdoom : ∀ {h h_e : List Ev}, LeavesDoom z.1.1 z.1.2 Hv (lookF ℓV) L z.2 h h_e →
      Doomed anyCert leanVmSeeds z (cacheOf ℓ) := by
    rintro h h_e ⟨hpe, hbh, hg, hD, -⟩
    have e1 : listedHistory z.1.1 z.1.2 Hv (lookF ℓV) L z.2 =
        listedHistory z.1.1 z.1.2 (lookH ℓ) (lookF ℓV) (hIns (ℓ.take ℓA.length)) z.2 := by
      unfold listedHistory
      rw [htable]
    rw [e1, hhist, extractedHistory_mono (H := lookH ℓ) hF hmid] at hpe
    exact doomed_of_doomedRun (x := z.1) hfull ⟨h, hg.1.trans hpe, hbh, hD⟩
  rcases hev with ⟨-, hnot⟩ | ⟨-, h, h_e, hld, -⟩ | ⟨-, h, h_e, hld, -⟩
  · refine absurd ?_ hnot
    show Rom.verify (listedTable z.1.1 Hv L) (lookF ℓV) _ _ _ = some true
    rw [htable]
    exact hl
  · exact hdoom hld
  · exact hdoom hld

/-! ## The core in the random-permutation model -/

theorem εLean_lt_one : εLean < 1 := by
  rw [εLean]
  exact pow_lt_one₀ (by simp) (ENNReal.inv_lt_one.mpr (by norm_num)) (by norm_num)

/-- **The core's events for a list of records in the random-permutation model.** -/
theorem coreEvents_rpm
    (B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (List (Statement × Proof)))
    (Q : ℕ) (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) (N : ℕ) :
    Pr{let z ← runAdversaryThen B (coreCheck N)}[
      ∃ r ∈ z.1.1.take N, CoreEventAt r
        (coreViewHash z.1.2.2 (lookupEvaluation (keccakEvaluationsOfTranscript z.2)))
        (lookF z.1.2.2) (transcriptInputs z.2)] ≤
      (Q + N * leanVmQueryBound : ℕ) * (εLean + failBound leanVmSeeds (Q + N * leanVmQueryBound)) +
        (N * leanVmQueryBound : ℕ) * (((N * leanVmCost : ℕ) : ℝ≥0∞) / 2 ^ 256) +
        rpmError (Q + N * verifierPermCalls) := by
  set E := fun (zs : List (Statement × Proof)) (v : Bool × Log) (t : Bytes → Option Digest) ↦
    ∃ L : List Bytes, (∀ x, x ∈ L ↔ t x ≠ none) ∧
      ∃ r ∈ zs.take N, CoreEventAt r (coreViewHash v.2 t) (lookF v.2) L
  have hcost : ∀ zs, Common.QueryCostAtMost (coreCheck N zs) hashBlocks (N * verifierPermCalls) :=
    fun zs ↦ cost_withLog hashBlocks ((cost_verifyAll _).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _)))
  obtain ⟨A', hA', h1⟩ := rpmT_le_rom B Q hB (coreCheck N)
    (fun zs ↦ duplexVm_withLog (duplexVm_verifyAll _)) _ hcost E
  refine le_trans (prEvent_mono _ _ _ fun z hz ↦
    ⟨transcriptInputs z.2, fun x ↦ mem_inputs_iff _ x, hz⟩) (h1.trans (add_le_add ?_ le_rfl))
  have hV : ∀ zs, IsTotalQueryBound (coreCheck N zs) (N * leanVmQueryBound) := fun zs ↦
    isTotalQueryBound_withLog
      (isTotalQueryBound_verifyAll_take _ _ isTotalQueryBound_leanVmFam N zs)
  rw [roExpT_eq_logged, prEvent_map]
  have hH := prEvent_logged2T_hits_le A' (coreCheck N) _ hV (recordRoots N) (N * leanVmCost)
    (length_recordRoots_le N)
  have hR := romSound_any anyProgram anyCert leanVmSeeds (fun x ↦ rootOk_stmtHistory x) εLean
    εLean_lt_one anyCert_bound A' Q hA' (coreCheck N) (N * leanVmQueryBound) hV N
    (fun z ℓ ↦ Fail leanVmSeeds ℓ ∨ Doomed anyCert leanVmSeeds z (cacheOf ℓ))
    (fun _ _ hf _ hb ↦ hb.resolve_left hf)
  have e := congrArg (fun d ↦ Pr{let y ← d}[∃ z ∈ y.1.take N, AcceptedWith leanVmSeeds anyProgram
      (fun z ℓ ↦ Fail leanVmSeeds ℓ ∨ Doomed anyCert leanVmSeeds z (cacheOf ℓ)) z y.2])
    (logged2T_final A' (coreCheck N))
  simp only [prEvent_map] at e
  rw [← e] at hR
  refine (prEvent_mono_of_support _ _ _ fun w hw hEw ↦ ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add hR hH))
  rw [logged2T, mem_support_bind_iff] at hw
  obtain ⟨p, -, hw⟩ := hw
  rw [support_map] at hw
  obtain ⟨r, hr, rfl⟩ := hw
  obtain ⟨hpre, hlook⟩ := simulateQ_look_of_mem_support (coreCheck N p.1) p.2 r hr
  have hl := hlook r.2 (List.prefix_refl _)
  obtain ⟨L, hL, z, hz, hev⟩ := hEw
  by_cases hE1 : ¬ p.2 <+: r.2 ∨ Hits (recordRoots N p.1) p.2 r.2
  · exact Or.inr hE1
  refine Or.inl ⟨z, hz, ?_⟩
  push Not at hE1
  obtain ⟨-, hnh⟩ := hE1
  have hH' : ∀ x d, lookH r.1.2 x = some d → lookH r.2 x = some d :=
    fun x d h ↦ recorded_lookH hl h
  have hF' : ∀ s u, lookF r.1.2 s = some u → lookF r.2 s = some u :=
    fun s u h ↦ recorded_lookF hl h
  have hev' : CoreEventAt z (coreViewHash r.1.2 fun x ↦ lookH p.2 x) (lookF r.1.2) L := hev
  have hacc : Rom.verify (lookH r.2) (lookF r.2) (Recursion.seedOf z.1.1 z.1.2)
      (Recursion.programOf z.1.1 z.1.2) z.2 = some true := by
    have hv : Accepted z.1.1 z.1.2 (coreViewHash r.1.2 fun x ↦ lookH p.2 x) (lookF r.1.2) z.2 := by
      rcases hev' with h | h | h
      · exact h.1
      · exact h.1
      · exact h.1
    refine accepted_mono (fun x d h ↦ ?_) hF' hv
    simp only [coreViewHash] at h
    rcases hV : lookH r.1.2 x with _ | d'
    · rw [hV] at h
      exact lookH_of_prefix hpre h
    · rw [hV] at h
      cases h
      exact hH' x _ hV
  refine ⟨by simp only [leanVmSeeds, nodeAt_stmtHistory]; exact hacc, ?_⟩
  by_cases hf : Fail leanVmSeeds r.2
  · exact Or.inl hf
  have hb : RootsBefore z.2 r.2 p.2.length := fun rt hrt y hy ↦
    hnh ⟨y, rt, List.mem_flatMap.mpr ⟨z, hz, hrt⟩, hy⟩
  exact Or.inr (doomed_of_view (fun x ↦ hL x) hpre hH' hF' hf hb hev')

end Recursion.Rpm
