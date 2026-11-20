/-
  Recursion.Extractor.LemmaS

  Lemma C's comparison of readings that differ in one word, lemma S (the next list is separated),
  and step 1 of theorem E (the residual satisfies the last glued claim).
-/

module

public import Recursion.Extractor.LemmaO

/-!
# Lemmas C and S, and the residual

Let the verifier accept along a reachable history `H` with a trace `t`, the thresholds separate,
and no group of `H` have bad challenges (`NoBad`).

**The front.** Before the batching challenge `H` has one commitment, the stack's
(`length_commits_front`): the reading of the opened columns is doomed at the end of level `0`'s fold
rounds, where the doom gives the commitments' shape. So every reading that keeps the opened
columns of `W_0` has the front of `ρ°` (`front_ext`), and **lemma C**: one front condition `Fz`
serves `ρ°` and all of them (`traceDoom_common`). The doom of two such readings at a level's
points differs only in the conjuncts that read the level's last committed word.

**Lemma S** (`lemmaS`): at a level with a next commitment the members of the list of `W_{j+1}`
on its listed columns have distinct values at the out-of-domain point. The reading that keeps all
of `W_{j+1}` and the opened columns of the other words is doomed after `W_{j+1}`'s commitment
(lemma C against `ρ°`, lemma O), hence after the out-of-domain point (lemma P), where the doom
gives the separation.

**The residual** (`residual_glued`): at the last level, the residual satisfies the glued claim at
the end of the query group: otherwise `ρ°` is doomed there (lemma O and the last level's doom)
and not at acceptance, and the opening is the last one of the run (lemma P).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open Recursion.Density
open VerifierProgram

@[expose] public section

/-! ## Readings that differ in one word -/

/-- **Readings that keep the same columns of the words before the `i`-th** have the same
commitments before it, and the `i`-th is the history's, read at each one's columns. -/
theorem commits_readKeep_last {keep keep' : ℕ → ℕ → Prop} {h : List Ev} {i : ℕ}
    (hk : ∀ k < i, keep k = keep' k) {cs₀ : List (ℕ × ℕ × Word)} {x' : ℕ × ℕ × Word}
    (hcs : commits (readKeep keep h) = cs₀ ++ [x']) (hlen : cs₀.length = i) :
    ∃ ht wd W, (commits h)[i]? = some (ht, wd, W) ∧ x' = (ht, wd, keepWord ht (keep i) W) ∧
      commits (readKeep keep' h) = cs₀ ++ [(ht, wd, keepWord ht (keep' i) W)] := by
  have hi : (commits (readKeep keep h))[i]? = some x' := by
    rw [hcs, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
  rw [commits_readKeep] at hi
  rcases hh : (commits h)[i]? with _ | ⟨ht, wd, W⟩
  · rw [hh] at hi; cases hi
  · rw [hh] at hi
    simp only [Option.map_some, Option.some.injEq] at hi
    refine ⟨ht, wd, W, rfl, hi.symm, ?_⟩
    have hL : (commits h).length = i + 1 := by
      rw [← length_commits_readKeep keep, hcs]; simp [hlen]
    apply List.ext_getElem?
    intro k
    rw [commits_readKeep]
    rcases Nat.lt_trichotomy k i with hki | rfl | hki
    · rw [List.getElem?_append_left (by omega)]
      have := congrArg (·[k]?) hcs
      rw [commits_readKeep, List.getElem?_append_left (by omega), hk k hki] at this
      exact this
    · rw [hh, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      rfl

theorem listedO_laneO_congr {cs cs' : List (ℕ × ℕ × Word)} {i : ℕ} (h : cs[i]? = cs'[i]?) (n : ℕ) :
    listedO i cs n = listedO i cs' n ∧ laneO i cs n = laneO i cs' n := by
  refine ⟨?_, ?_⟩
  · unfold listedO wordOf; rw [h]
  · funext j v; simp [laneO, wordOf, h]

variable {prog : LeanIsaProgram} {input : PublicInput} {H : List Ev} (t : Trace prog input H)

/-! ## The front -/

/-- **Before the batching challenge the history has one commitment.** -/
theorem length_commits_front (hacc : (programOf prog input).after H = some (.ret true))
    (hr : (programOf prog input).Reachable H) (hsep : ThresholdsSeparate)
    (hnoR : NoBad prog input H) : (commits (H.take t.fr)).length ≤ 1 := by
  have hreach := reachable_keepOpened t hr H.length
  have hb0 := t.ordB 0 (Nat.zero_le _)
  have h1 := t.a0_lt_b (Nat.zero_le t.o.mids.length)
  have hA0 := doomA_keep t hr hsep (keepOpened prog input t) rfl (N := H.length) (by omega)
  have hDb := doom_forward hacc hnoR (keepOpened prog input t) le_rfl hreach
    (a := t.a0) (b := t.T.b 0) (by omega) (by omega) (stop_a0 t) (stop_b t (Nat.zero_le _))
    (t.queryFree fun k hk ↦ .inl (by have := t.g_le_g (Nat.zero_le k) hk; omega)) hA0
  obtain ⟨Fz, hFz⟩ := t.doom ((readKeep (keepOpened prog input t) H).take t.fr)
    (sameH_of_readsFewer ((readsFewer_readKeep _ H).take t.fr))
  have TD := hFz _ (sameH_of_readsFewer (readsFewer_readKeep _ H)) rfl
  obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[0]? = some lv :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  rw [← readKeep_take] at hDb
  have hAF := TD.b 0 (Nat.zero_le _) lv hlv hDb
  rw [readKeep_take] at hAF
  have hlen := hAF.1.2.1
  rw [length_commits_readKeep] at hlen
  have := length_commits_take_le (H.take (t.T.b 0)) t.fr
  rw [List.take_take, min_eq_left (by have := t.ordA; omega)] at this
  omega

/-- **A reading that keeps the opened columns of `W_0` has the front of `ρ°`.** -/
theorem front_ext (hfront : (commits (H.take t.fr)).length ≤ 1) (keep : ℕ → ℕ → Prop)
    (hk0 : keep 0 = keepOpened prog input t 0) {N : ℕ} (hN : t.fr ≤ N) (hNH : N ≤ H.length) :
    (readKeep keep (H.take N) ++ H.drop N).take t.fr =
      (readKeep (keepOpened prog input t) H).take t.fr := by
  rw [take_ext keep hN (by omega), readKeep_take]
  exact readKeep_congr fun k hk ↦ by
    obtain rfl : k = 0 := by omega
    exact hk0

/-- **Lemma C's common front condition.** -/
theorem traceDoom_common (hfront : (commits (H.take t.fr)).length ≤ 1) :
    ∃ Fz, TraceDoom prog input t.o t.T Fz (readKeep (keepOpened prog input t) H) ∧
      ∀ (keep : ℕ → ℕ → Prop), keep 0 = keepOpened prog input t 0 → ∀ N, t.fr ≤ N → N ≤ H.length →
        TraceDoom prog input t.o t.T Fz (readKeep keep (H.take N) ++ H.drop N) := by
  obtain ⟨Fz, hFz⟩ := t.doom ((readKeep (keepOpened prog input t) H).take t.fr)
    (sameH_of_readsFewer ((readsFewer_readKeep _ H).take t.fr))
  exact ⟨Fz, hFz _ (sameH_of_readsFewer (readsFewer_readKeep _ H)) rfl,
    fun keep hk0 N hN hNH ↦ hFz _ (sameH_ext keep N) (front_ext t hfront keep hk0 hN hNH)⟩

/-! ## Lemma S -/

theorem keepOpened_partShaped (hr : (programOf prog input).Reachable H) {N i ht wd : ℕ} {W : Word}
    (hc : (commits (H.take N))[i]? = some (ht, wd, W)) : PartShaped wd W :=
  partShaped_of_reachable (reachable_of_prefix hr (List.take_prefix N H)) (ht, wd, W)
    (List.mem_of_getElem? hc)

/-- **Lemma S.** At a level with a next commitment, the members of the list of the next word on
its listed columns have distinct values at the out-of-domain point. -/
theorem lemmaS (hacc : (programOf prog input).after H = some (.ret true))
    (hr : (programOf prog input).Reachable H) (hsep : ThresholdsSeparate)
    (hnoR : NoBad prog input H) {j : ℕ} (hj : j < t.o.mids.length) {nx : Whir.Level}
    (hnx : t.o.levels[j + 1]? = some nx) :
    OodSep (t.o.code (j + 1)) (listedO (j + 1) (commits H) (t.o.code (j + 1)).n)
      (rowsOf nx.fold (laneO (j + 1) (commits H) (t.o.code (j + 1)).n)) t.o.mids[j].2.z := by
  have hfront := length_commits_front t hacc hr hsep hnoR
  obtain ⟨Fz, TDo, TDk⟩ := traceDoom_common t hfront
  obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[j]? = some lv :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  set keepσ : ℕ → ℕ → Prop := fun k v ↦ k = j + 1 ∨ keepOpened prog input t k v with hkeepσ
  have hkeq : ∀ k, k ≠ j + 1 → keepσ k = keepOpened prog input t k := fun k hk ↦ by
    funext v
    exact propext ⟨fun h ↦ h.resolve_left hk, Or.inr⟩
  have hall : ∀ v, keepσ (j + 1) v := fun v ↦ .inl rfl
  have hb0 := t.ordB 0 (Nat.zero_le _)
  have hbj := t.ordB j hj.le
  have hmj := t.ordM j hj
  have hfr := t.ordA
  have hbmono : t.T.b 0 ≤ t.T.b j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact le_rfl
    · have := t.e_lt_b (j := 0) (k := j) h hj.le; omega
  have hNH : t.T.oz j ≤ H.length := by omega
  have TDs := TDk keepσ (hkeq 0 (by omega)) (t.T.oz j) (by omega) hNH
  have hreach : (programOf prog input).Reachable (readKeep keepσ (H.take (t.T.oz j))) := by
    refine reachable_keep t hr (t.T.oz j) keepσ fun n hn k' ps kk hnode ↦ ?_
    obtain ⟨kk', hkk', hk', hg, -, -⟩ := t.query n k' ps kk hnode
    rw [hk']
    refine hkeq kk' fun he ↦ ?_
    have := t.g_le_g (j := j) (k := kk') (by omega) hkk'
    omega
  -- `ρ°` after the next commitment, and the reading with all of the next word.
  have hDo := ((lemmaO t hacc hr hsep hnoR).2 j hj).1
  have hmo := TDo.m j hj lv nx hlv hnx
  rw [readKeep_take] at hmo
  obtain ⟨hFz, hmid⟩ := hmo.1 hDo
  obtain ⟨cs₀, W', hcs, hlen, -, -, hAF⟩ := midC_get hmid
  obtain ⟨ht, wd, W, hH, hx, hcsσ⟩ := commits_readKeep_last (keep' := keepσ) (i := j + 1)
    (fun k hk ↦ (hkeq k (by omega)).symm) hcs hlen
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, -⟩ := hx
  have hmidσ : MidC t.o.layout.stackLog laneBits (Doom.batchedW t.o.claims t.o.batching) j
      (t.o.code j) (t.o.code (j + 1)) lv.fold nx.fold (t.T.pre j) t.o.mids[j].1
      (commits (readKeep keepσ (H.take (t.T.m j)))) :=
    ⟨cs₀, _, hcsσ, partShaped_keepWord (keepOpened_partShaped hr hH), hAF⟩
  have hms := TDs.m j hj lv nx hlv hnx
  rw [take_ext keepσ (by omega) (by omega)] at hms
  have hDm : Dm prog input (readKeep keepσ (H.take (t.T.m j))) := hms.2 ⟨hFz, hmidσ⟩
  have hDoz := doom_forward hacc hnoR keepσ hNH hreach (a := t.T.m j) (b := t.T.oz j) hmj.2.1
    le_rfl (stop_m t hj) (stop_oz t hj) (t.queryFree fun k hk ↦ ?_) hDm
  swap
  · rcases Nat.lt_or_ge k j with hkj | hkj
    · have := t.e_lt_b (j := k) (k := j) hkj hj.le
      exact .inr (by omega)
    · exact .inl (by have := t.g_le_g hkj hk; omega)
  have hoz := TDs.oz j hj lv nx hlv hnx
  rw [take_ext keepσ le_rfl hNH] at hoz
  obtain ⟨-, hood⟩ := hoz.1 hDoz
  obtain ⟨hmidz, -, hsep'⟩ := hood
  obtain ⟨cz, Wz, -, hlenz, hgetz, -, -⟩ := midC_get hmidz
  obtain ⟨Wz', hHz, -⟩ := commits_readKeep_some hgetz
  have hsame : (commits (readKeep keepσ (H.take (t.T.oz j))))[j + 1]? = (commits H)[j + 1]? := by
    rw [commits_readKeep, hHz, commits_take_getElem? hHz]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    funext p
    exact keepWord_of (hall _)
  obtain ⟨h1, h2⟩ := listedO_laneO_congr hsame (t.o.code (j + 1)).n
  rw [h1, h2] at hsep'
  exact hsep'

/-! ## The residual -/

/-- **The residual satisfies the last level's glued claim.** -/
theorem residual_glued (hacc : (programOf prog input).after H = some (.ret true))
    (hr : (programOf prog input).Reachable H) (hsep : ThresholdsSeparate)
    (hnoR : NoBad prog input H) :
    ∑ x : Fin (t.o.code t.o.mids.length).κ → Bool,
      runW (Doom.batchedW t.o.claims t.o.batching) laneBits
        (glueFin t.o.layout.stackLog t.o.mids.length t.o.last.1 t.o.last.2.qs t.o.last.2.lam
          t.o.last.2.rows []) (bitsL x) * resMsg t.o.last.2.residual x =
      (glueFin t.o.layout.stackLog t.o.mids.length t.o.last.1 t.o.last.2.qs t.o.last.2.lam
        t.o.last.2.rows []).target := by
  by_contra hne
  have hfront := length_commits_front t hacc hr hsep hnoR
  obtain ⟨Fz, TDo, -⟩ := traceDoom_common t hfront
  obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[t.o.mids.length]? = some lv :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  have hDg := (lemmaO t hacc hr hsep hnoR).1 t.o.mids.length le_rfl
  have hfg := TDo.finG lv hlv
  have hfe := TDo.finE lv hlv
  rw [readKeep_take] at hfg hfe
  obtain ⟨hFz, hres, hAF⟩ := hfg.1 hDg
  have hcs : commits (readKeep (keepOpened prog input t) (H.take (t.T.e t.o.mids.length))) =
      commits (readKeep (keepOpened prog input t) (H.take (t.T.g t.o.mids.length))) :=
    commits_readKeep_congr _ (t.commitsGE _ le_rfl)
  have hDe : Dm prog input (readKeep (keepOpened prog input t) (H.take (t.T.e t.o.mids.length))) :=
    hfe.2 ⟨hFz, ⟨hres, by rw [hcs]; exact hAF⟩, hne⟩
  have hreach := reachable_keepOpened t hr H.length
  have hlast := t.ordB t.o.mids.length le_rfl
  have hDend := doom_forward hacc hnoR (keepOpened prog input t) le_rfl hreach
    (a := t.T.e t.o.mids.length) (b := H.length) hlast.2.2.le le_rfl (stop_e t le_rfl)
    (stop_end hacc) (t.queryFree fun k hk ↦ .inr (t.e_le_e hk le_rfl)) hDe
  rw [List.take_length] at hDend hreach
  have hafter : (programOf prog input).after (readKeep (keepOpened prog input t) H) =
      some (.ret true) := by
    rw [after_eq_of_readsFewer (readsFewer_readKeep _ H)]; exact hacc
  exact (leanVmCert prog input).final hreach hafter hDend

end
end Recursion
