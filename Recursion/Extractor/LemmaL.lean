/-
  Recursion.Extractor.LemmaL

  Lemma L: a level backwards. From a message supported at a level, a codeword that agrees with the
  level's word on every column where the message's encoding agrees with the folded word; at level
  `0`, a stack that satisfies the leanISA relation.
-/

module

public import Recursion.Extractor.Exchange

/-!
# Lemma L

Let the verifier accept along a reachable history `H` with a trace `t`, the thresholds separate,
and no group of `H` have bad challenges. Let `G` be a message of level `i`, supported at its code
`P_i`, its listed columns `Λ_i`, its folded word `c_i` and its running claim `(Φ_i, σ_i)` at the end
of its fold rounds (`Supported`), and let `S_i` be the columns of `Λ_i` where `Enc(G)` and `c_i`
agree (`agreeSet`).

**Not doomed at the end of the fold rounds** (`not_doomed_b`): the reading that keeps a set `ρ` of
`A_i` columns of `S_i` of `W_i` (and the opened columns of the other words, `keepAt`) is not doomed
there: on it the folded word is `c_i` on `ρ`, so `Enc(G)` is in its list and satisfies the claim.

**Lemma L, levels with a previous level** (`lemmaL_mid`): for `i = j + 1`, an interleaved codeword
`V` of `C_i` that equals `W_i` on all of `S_i` and satisfies the glued claim at the end of level
`j`'s query group. For every `ρ`, the reading is not doomed at the end of level `j`'s query group
(lemma P); it differs from `ρ°`, which is doomed there (lemma O), only in `W_i` (lemma C), and its
list of `W_i` has at most one member (lemma U); so a member satisfies the glued claim. The exchange
joins the members of all `ρ` into one.

**Lemma L at level 0** (`lemmaL_zero`): a stack `q` satisfying the leanISA relation at the announced
sizes whose encoding equals `W_0` on all of `S_0`: the reading is not doomed after the stack's
root (lemma P), where the root's postcondition fails only by a candidate that satisfies the
relation.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open Recursion.Density
open VerifierProgram

@[expose] public section

/-! ## Messages in a list -/

theorem bitsToNat_of_zero {m : ℕ} (hm : m = 0) (u : Fin m → Bool) : bitsToNat u = 0 := by
  subst hm; simp [bitsToNat]

/-- **A message that agrees on enough listed columns and satisfies the claim breaks `Viol`.** -/
theorem not_viol_of {P : LevelCode} {m : ℕ} (hm : m = 0) {Λ : Finset (Fin P.n)}
    {O : (Fin m → Bool) → Fin P.n → E} {Φ : List E → E} {σ : E} {G : (Fin P.κ → Bool) → E}
    {T : Finset (Fin P.n)} (hT : T ⊆ Λ) (hcard : P.thr ≤ T.card)
    (hagree : ∀ u, ∀ v ∈ T, O u v = enc P.κ P.R G v)
    (hclaim : ∑ x, Φ (bitsL x) * G x = σ) : ¬ Viol P Λ O Φ σ := by
  subst hm
  intro hv
  refine hv (fun _ ↦ enc P.κ P.R G) ?_ ?_
  · rw [mem_iListOn]
    refine ⟨fun _ ↦ ?_, T, hT, hcard, fun u v hv ↦ hagree u v hv⟩
    show enc P.κ P.R G ∈ ReedSolomon.code (domain P.κ P.R P.h64) (2 ^ P.κ)
    rw [← range_enc P.h64]
    exact LinearMap.mem_range_self _ _
  · have hd := decode_enc P (fun _ : Fin 0 → Bool ↦ G)
    rw [hd, claimSum_zero]
    exact hclaim

theorem foldsN_congr_col {ι : Type} (s : List E) {O O' : ℕ → ι → E} {x : ι}
    (h : ∀ j, O j x = O' j x) (k : ℕ) : foldsN s O k x = foldsN s O' k x := by
  rw [foldsN_apply, foldsN_apply s O']
  congr 2
  funext j _
  exact h j

/-! ## The agreeing columns and the readings -/

variable {prog : LeanIsaProgram} {input : PublicInput} {H : List Ev} (t : Trace prog input H)

/-- **The columns of `Λ_i` where the encoding of `G` agrees with the folded word.** -/
noncomputable def agreeSet (i : ℕ) (G : (Fin (t.o.code i).κ → Bool) → E) :
    Finset (Fin (t.o.code i).n) :=
  (listedO i (commits H) (t.o.code i).n).filter fun v ↦
    enc (t.o.code i).κ (t.o.code i).R G v =
      foldedWord i (commits H) (t.o.code i) (levelR t.o.mids t.o.last i).2 v

/-- **The reading keeping the columns `ρ` of `W_i`** and the opened columns of the other words. -/
def keepAt (i : ℕ) {n : ℕ} (ρ : Finset (Fin n)) : ℕ → ℕ → Prop :=
  fun k v ↦ (k = i ∧ ∃ x ∈ ρ, x.val = v) ∨ (k ≠ i ∧ keepOpened prog input t k v)

theorem keepAt_ne {i k : ℕ} {n : ℕ} (ρ : Finset (Fin n)) (hk : k ≠ i) :
    keepAt t i ρ k = keepOpened prog input t k := by
  funext v
  exact propext ⟨fun h ↦ (h.resolve_left fun h' ↦ hk h'.1).2, fun h ↦ .inr ⟨hk, h⟩⟩

theorem keepAt_self {i n ht : ℕ} {ρ : Finset (Fin n)} (hn : n ≤ 2 ^ ht) {v : Fin n} :
    keepAt t i ρ i (v.val % 2 ^ ht) ↔ v ∈ ρ := by
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le v.isLt hn)]
  constructor
  · rintro (⟨-, x, hx, hxv⟩ | ⟨h, -⟩)
    · rwa [← Fin.ext hxv]
    · exact absurd rfl h
  · intro hv
    exact .inl ⟨rfl, v, hv, rfl⟩

/-- At a level's word in a prefix of `H`, the reading's word is `H`'s at the kept columns. -/
theorem laneO_readKeep_of {keep : ℕ → ℕ → Prop} {N i ht wd : ℕ} {W : Word}
    (hc : (commits (H.take N))[i]? = some (ht, wd, W)) {n : ℕ} {v : Fin n}
    (hv : keep i (v.val % 2 ^ ht)) (j : ℕ) :
    laneO i (commits (readKeep keep (H.take N))) n j v = laneO i (commits H) n j v := by
  unfold laneO
  rw [wordOf_readKeep_of hc hv, wordOf_eq_of_some hc, wordOf_eq_of_some (commits_take_getElem? hc)]

/-! ## Not doomed at the end of the fold rounds -/

/-- **A reading keeping `A_i` agreeing columns of `W_i` is not doomed at the end of level `i`'s
fold rounds.** -/
theorem not_doomed_b {i : ℕ} (hi : i ≤ t.o.mids.length) {lv : Whir.Level}
    (hlv : t.o.levels[i]? = some lv) {G : (Fin (t.o.code i).κ → Bool) → E}
    (hsup : Supported (t.o.code i) (listedO i (commits H) (t.o.code i).n)
      (foldedWord i (commits H) (t.o.code i) (levelR t.o.mids t.o.last i).2)
      (t.o.weight (levelR t.o.mids t.o.last i).1) (levelR t.o.mids t.o.last i).1.target G)
    {ρ : Finset (Fin (t.o.code i).n)} (hρS : ρ ⊆ agreeSet t i G) (hρc : (t.o.code i).thr ≤ ρ.card) :
    ¬ Dm prog input (readKeep (keepAt t i ρ) (H.take (t.T.b i))) := by
  intro hD
  have hbH : t.T.b i ≤ H.length := by have := t.ordB i hi; omega
  obtain ⟨Fz, hFz⟩ := t.doom ((readKeep (keepAt t i ρ) (H.take (t.T.b i)) ++
    H.drop (t.T.b i)).take t.fr) ((sameH_ext _ _).take t.fr)
  have TD := hFz _ (sameH_ext _ _) rfl
  have hAF := TD.b i hi lv hlv (by rw [take_ext _ le_rfl hbH]; exact hD)
  rw [take_ext _ le_rfl hbH] at hAF
  obtain ⟨⟨hfi, hshape⟩, hlen⟩ := hAF
  obtain ⟨-, Wr, hget, -⟩ := hshape
  obtain ⟨W, hW, -⟩ := commits_readKeep_some hget
  have hviol := hfi.2.2.2.2.2
  have hsame : (commits (H.take (t.T.b i)))[i]? = (commits H)[i]? := by
    rw [hW, commits_take_getElem? hW]
  have hkept : ∀ v ∈ ρ, keepAt t i ρ i (v.val % 2 ^ ((t.o.code i).κ + (t.o.code i).R)) :=
    fun v hv ↦ (keepAt_self t le_rfl).2 hv
  refine not_viol_of (m := lv.fold - (levelR t.o.mids t.o.last i).2.length) (by omega) (T := ρ)
    ?_ hρc ?_ hsup.1 hviol
  · intro v hv
    have hvS := hρS hv
    simp only [agreeSet, Finset.mem_filter] at hvS
    rw [mem_listedO_readKeep_iff hW (hkept v hv), (listedO_laneO_congr hsame _).1]
    exact hvS.1
  · intro u v hv
    have hvS := hρS hv
    simp only [agreeSet, Finset.mem_filter] at hvS
    rw [rowsOf, bitsToNat_of_zero (by omega) u,
      foldsN_congr_col _ (fun j ↦ laneO_readKeep_of hW (hkept v hv) j)]
    exact hvS.2.symm

/-! ## Lemma L at a level with a previous level -/

/-- The list of a reading's word on a set `ρ` of `A` columns, all its listed columns among `ρ`, has
members that agree with the word on all of `ρ`. -/
theorem agree_all_of_mem {P : LevelCode} {m : ℕ} {Λ ρ : Finset (Fin P.n)} (hΛ : Λ ⊆ ρ)
    (hρ : ρ.card ≤ P.thr) {O V : (Fin m → Bool) → Fin P.n → E}
    (hV : V ∈ iListOn P.code P.thr Λ O) : IsInterleavedCodeword P.code V ∧ ∀ u, ∀ v ∈ ρ, O u v = V u v := by
  rw [mem_iListOn] at hV
  obtain ⟨hc, T, hT, hcard, hag⟩ := hV
  have hTρ : T = ρ := Finset.eq_of_subset_of_card_le (hT.trans hΛ) (hρ.trans hcard)
  subst hTρ
  exact ⟨hc, hag⟩

/-- **Lemma L for `i = j + 1`.** -/
theorem lemmaL_mid (hacc : (programOf prog input).after H = some (.ret true))
    (hr : (programOf prog input).Reachable H) (hsep : ThresholdsSeparate)
    (hnoR : NoBad prog input H) {j : ℕ} (hj : j < t.o.mids.length) {nx : Whir.Level}
    (hnx : t.o.levels[j + 1]? = some nx) {G : (Fin (t.o.code (j + 1)).κ → Bool) → E}
    (hsup : Supported (t.o.code (j + 1)) (listedO (j + 1) (commits H) (t.o.code (j + 1)).n)
      (foldedWord (j + 1) (commits H) (t.o.code (j + 1)) (levelR t.o.mids t.o.last (j + 1)).2)
      (t.o.weight (levelR t.o.mids t.o.last (j + 1)).1)
      (levelR t.o.mids t.o.last (j + 1)).1.target G) :
    ∃ V : (Fin nx.fold → Bool) → Fin (t.o.code (j + 1)).n → E,
      IsInterleavedCodeword (t.o.code (j + 1)).code V ∧
      (∀ v ∈ agreeSet t (j + 1) G, ∀ u,
        V u v = rowsOf nx.fold (laneO (j + 1) (commits H) (t.o.code (j + 1)).n) u v) ∧
      claimSum (t.o.weight (glueMid t.o.layout.stackLog j t.o.mids[j].1 t.o.mids[j].2.z
        t.o.mids[j].2.y t.o.mids[j].2.hy t.o.mids[j].2.qs t.o.mids[j].2.lam t.o.mids[j].2.rows []))
        (decode (t.o.code (j + 1)) V) =
      (glueMid t.o.layout.stackLog j t.o.mids[j].1 t.o.mids[j].2.z t.o.mids[j].2.y t.o.mids[j].2.hy
        t.o.mids[j].2.qs t.o.mids[j].2.lam t.o.mids[j].2.rows []).target := by
  have hfront := length_commits_front t hacc hr hsep hnoR
  obtain ⟨Fz, TDo, TDk⟩ := traceDoom_common t hfront
  obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[j]? = some lv :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  have hthr : 2 ^ (t.o.code (j + 1)).κ + 1 ≤ (t.o.code (j + 1)).thr :=
    (hsep _ _ _ t.hlad (j + 1) nx hnx).1
  have hbi := t.ordB (j + 1) (by omega)
  have hej := t.e_lt_b (j := j) (k := (j + 1)) (by omega) (by omega)
  have hfr := t.ordA
  have hb0 : t.T.b 0 ≤ t.T.b (j + 1) := by
    have := t.e_lt_b (j := 0) (k := (j + 1)) (by omega) (by omega)
    have := t.ordB 0 (Nat.zero_le _)
    omega
  -- `ρ°` at the end of level `j`'s query group.
  have hDo := ((lemmaO t hacc hr hsep hnoR).2 j hj).2
  have heo := TDo.e j hj lv nx hlv hnx
  rw [readKeep_take] at heo
  obtain ⟨hFz, ⟨hquad, hmid, hzlen, -⟩, -⟩ := heo.1 hDo
  obtain ⟨cs₀, W', hcs, hlen, -, -, hAF⟩ := midC_get hmid
  -- The member for one set of columns.
  have member : ∀ ρ ⊆ agreeSet t (j + 1) G, ρ.card = (t.o.code (j + 1)).thr →
      ∃ V : (Fin nx.fold → Bool) → Fin (t.o.code (j + 1)).n → E, (IsInterleavedCodeword (t.o.code (j + 1)).code V ∧
        claimSum (t.o.weight (glueMid t.o.layout.stackLog j t.o.mids[j].1 t.o.mids[j].2.z
          t.o.mids[j].2.y t.o.mids[j].2.hy t.o.mids[j].2.qs t.o.mids[j].2.lam t.o.mids[j].2.rows []))
          (decode (t.o.code (j + 1)) V) =
        (glueMid t.o.layout.stackLog j t.o.mids[j].1 t.o.mids[j].2.z t.o.mids[j].2.y
          t.o.mids[j].2.hy t.o.mids[j].2.qs t.o.mids[j].2.lam t.o.mids[j].2.rows []).target) ∧
        ∀ v ∈ ρ, ∀ u, V u v = rowsOf nx.fold (laneO (j + 1) (commits H) (t.o.code (j + 1)).n) u v := by
    intro ρ hρS hρc
    have hk : ∀ k, k ≠ (j + 1) → keepAt t (j + 1) ρ k = keepOpened prog input t k := fun k hk ↦ keepAt_ne t ρ hk
    have hnotb := not_doomed_b t (by omega) hnx hsup hρS hρc.ge
    have hreach : (programOf prog input).Reachable (readKeep (keepAt t (j + 1) ρ) (H.take (t.T.b (j + 1)))) := by
      refine reachable_keep t hr _ _ fun n hn k' ps kk hnode ↦ ?_
      obtain ⟨kk', hkk', hk', hg, -, -⟩ := t.query n k' ps kk hnode
      rw [hk']
      refine hk kk' fun he ↦ ?_
      subst he
      have := t.ordB (j + 1) hkk'
      omega
    have hnote : ¬ Dm prog input (readKeep (keepAt t (j + 1) ρ) (H.take (t.T.e j))) := fun hDe ↦
      hnotb (doom_forward hacc hnoR _ (by omega) hreach (a := t.T.e j) (b := t.T.b (j + 1)) hej.le le_rfl
        (stop_e t hj.le) (stop_b t (by omega)) (t.queryFree fun k hk ↦ ?_) hDe)
    swap
    · rcases Nat.lt_or_ge k (j + 1) with hki | hki
      · exact .inr (t.e_le_e (by omega) (by omega))
      · exact .inl (by have := t.g_le_g hki hk; have := t.ordB (j + 1) (by omega); omega)
    have TDs := TDk (keepAt t (j + 1) ρ) (hk 0 (by omega)) (t.T.b (j + 1)) (by omega) (by omega)
    have hes := TDs.e j hj lv nx hlv hnx
    rw [take_ext _ hej.le (by omega)] at hes
    obtain ⟨ht, wd, W, hH, hx, hcsρ⟩ := commits_readKeep_last (keep' := keepAt t (j + 1) ρ) (i := j + 1)
      (fun k hk' ↦ (hk k (by omega)).symm) hcs hlen
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, -⟩ := hx
    have hgetρ : (commits (readKeep (keepAt t (j + 1) ρ) (H.take (t.T.e j))))[(j + 1)]? =
        some ((t.o.code (j + 1)).κ + (t.o.code (j + 1)).R, 3 * 2 ^ nx.fold, keepWord ((t.o.code (j + 1)).κ + (t.o.code (j + 1)).R) (keepAt t (j + 1) ρ (j + 1)) W) := by
      rw [hcsρ, List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
    have hΛρ : listedO (j + 1) (commits (readKeep (keepAt t (j + 1) ρ) (H.take (t.T.e j)))) (t.o.code (j + 1)).n ⊆ ρ := by
      intro v hv
      exact (keepAt_self t le_rfl).1 (kept_of_mem_listedO hH (by positivity) hv)
    -- The list on `ρ` has at most one member.
    have hsep1 : OodSep (t.o.code (j + 1)) (listedO (j + 1) (commits (readKeep (keepAt t (j + 1) ρ) (H.take (t.T.e j)))) (t.o.code (j + 1)).n)
        (rowsOf nx.fold (laneO (j + 1) (commits (readKeep (keepAt t (j + 1) ρ) (H.take (t.T.e j)))) (t.o.code (j + 1)).n))
        t.o.mids[j].2.z := by
      intro V hV V' hV' hne
      exfalso
      obtain ⟨hc, hag⟩ := agree_all_of_mem hΛρ hρc.le hV
      obtain ⟨hc', hag'⟩ := agree_all_of_mem hΛρ hρc.le hV'
      exact hne (eq_of_agree_code (t.o.code (j + 1)) hc hc' ρ (by omega) fun u v hv ↦
        (hag u v hv).symm.trans (hag' u v hv))
    by_contra hnone
    refine hnote (hes.2 ⟨hFz, ⟨hquad, ⟨cs₀, _, hcsρ, partShaped_keepWord (keepOpened_partShaped hr hH),
      hAF⟩, hzlen, hsep1⟩, ?_⟩)
    intro V hV hclaim
    obtain ⟨hc, hag⟩ := agree_all_of_mem hΛρ hρc.le hV
    refine hnone ⟨V, ⟨hc, hclaim⟩, fun v hv u ↦ ?_⟩
    rw [← hag u v hv]
    show laneO (j + 1) _ (t.o.code (j + 1)).n (bitsToNat u) v = laneO (j + 1) (commits H) (t.o.code (j + 1)).n (bitsToNat u) v
    exact laneO_readKeep_of hH ((keepAt_self t le_rfl).2 hv) _
  -- The exchange.
  have hA : (t.o.code (j + 1)).thr ≤ (agreeSet t (j + 1) G).card := hsup.2
  obtain ⟨ρ₀, V, -, -, ⟨hc, hclaim⟩, hagree⟩ := exchange (agreeSet t (j + 1) G) hA
    (k := 2 ^ (t.o.code (j + 1)).κ) (by omega)
    (fun _ V ↦ IsInterleavedCodeword (t.o.code (j + 1)).code V ∧
      claimSum (t.o.weight (glueMid t.o.layout.stackLog j t.o.mids[j].1 t.o.mids[j].2.z
        t.o.mids[j].2.y t.o.mids[j].2.hy t.o.mids[j].2.qs t.o.mids[j].2.lam t.o.mids[j].2.rows []))
        (decode (t.o.code (j + 1)) V) =
      (glueMid t.o.layout.stackLog j t.o.mids[j].1 t.o.mids[j].2.z t.o.mids[j].2.y
        t.o.mids[j].2.hy t.o.mids[j].2.qs t.o.mids[j].2.lam t.o.mids[j].2.rows []).target)
    (fun V v ↦ ∀ u, V u v = rowsOf nx.fold (laneO (j + 1) (commits H) (t.o.code (j + 1)).n) u v) member
    fun _ _ V V' T hV hV' hT hagV hagV' v hv' u ↦ by
      have := eq_of_agree_code (t.o.code (j + 1)) hV.1 hV'.1 T hT fun u v hv ↦ (hagV v hv u).trans (hagV' v hv u).symm
      rw [this]; exact hv' u
  exact ⟨V, hc, hagree, hclaim⟩

/-! ## Lemma L at level `0` -/

/-- **A stack agrees with `W_0` at a column**: every lane's encoding equals the word's lane. -/
def stackAgrees (s : LeanIsa.Sizes) (q : Column (LeanIsa.leanIsaμ prog s))
    (x : Fin (t.o.code 0).n) : Prop :=
  ∀ (u : Fin (2 ^ laneBits)) (hx : x.val < 2 ^ (LeanIsa.leanIsaμ prog s - laneBits + t.o.rate)),
    laneOf (wordOf (commits H) 0) u x.val =
      enc (LeanIsa.leanIsaμ prog s - laneBits) t.o.rate (blockOf q u) ⟨x.val, hx⟩

/-- **Lemma L at level `0`.** -/
theorem lemmaL_zero (hacc : (programOf prog input).after H = some (.ret true))
    (hr : (programOf prog input).Reachable H) (hsep : ThresholdsSeparate)
    (hnoR : NoBad prog input H) {lv : Whir.Level} (hlv : t.o.levels[0]? = some lv)
    {G : (Fin (t.o.code 0).κ → Bool) → E}
    (hsup : Supported (t.o.code 0) (listedO 0 (commits H) (t.o.code 0).n)
      (foldedWord 0 (commits H) (t.o.code 0) (levelR t.o.mids t.o.last 0).2)
      (t.o.weight (levelR t.o.mids t.o.last 0).1) (levelR t.o.mids t.o.last 0).1.target G) :
    ∃ (s : LeanIsa.Sizes) (q : Column (LeanIsa.leanIsaμ prog s)), t.o.layout = Front.verifierLayout prog s ∧
      s.Admissible prog ∧ M3Holds (leanIsaInstance prog s) input q ∧
      ∀ v ∈ agreeSet t 0 G, ∀ (u : Fin (2 ^ laneBits))
        (hv : v.val < 2 ^ (LeanIsa.leanIsaμ prog s - laneBits + t.o.rate)),
        laneOf (wordOf (commits H) 0) u v.val =
          enc (LeanIsa.leanIsaμ prog s - laneBits) t.o.rate (blockOf q u) ⟨v.val, hv⟩ := by
  obtain ⟨s, hlay, hsadm, -, -⟩ := t.good
  have hμs : LeanIsa.leanIsaμ prog s = t.o.layout.stackLog := by
    rw [← Front.stackLog_verifierLayout, ← hlay]
  obtain ⟨hκ0, hR0⟩ := code0_eq t
  obtain ⟨W₀, hW₀⟩ := t.shape0
  have hH0 : (commits H)[0]? = some ((t.o.code 0).κ + (t.o.code 0).R, 2 ^ laneBits, W₀) :=
    commits_take_getElem? (n := t.a0) (by rw [hW₀]; rfl)
  have hthr : 2 ^ (t.o.code 0).κ + 1 ≤ (t.o.code 0).thr := (hsep _ _ _ t.hlad 0 lv hlv).1
  have hκs : LeanIsa.leanIsaμ prog s - laneBits = (t.o.code 0).κ := by rw [hμs, hκ0]
  have hns : LeanIsa.leanIsaμ prog s - laneBits + t.o.rate = (t.o.code 0).κ + (t.o.code 0).R := by
    rw [hκs, hR0]
  have hb0 := t.ordB 0 (Nat.zero_le _)
  have ha0 := t.a0_lt_b (Nat.zero_le t.o.mids.length)
  have member : ∀ ρ ⊆ agreeSet t 0 G, ρ.card = (t.o.code 0).thr →
      ∃ q, M3Holds (leanIsaInstance prog s) input q ∧ ∀ v ∈ ρ, stackAgrees t s q v := by
    intro ρ hρS hρc
    have hnotb := not_doomed_b t (Nat.zero_le _) hlv hsup hρS hρc.ge
    have hreach : (programOf prog input).Reachable (readKeep (keepAt t 0 ρ) (H.take (t.T.b 0))) := by
      refine reachable_keep t hr _ _ fun n hn k' ps kk hnode ↦ ?_
      obtain ⟨kk', hkk', -, hg, -, -⟩ := t.query n k' ps kk hnode
      have := t.g_le_g (Nat.zero_le kk') hkk'
      omega
    have hnota : ¬ Dm prog input (readKeep (keepAt t 0 ρ) (H.take t.a0)) := fun hDa ↦
      hnotb (doom_forward hacc hnoR _ (by omega) hreach (a := t.a0) (b := t.T.b 0) ha0.le le_rfl
        (stop_a0 t) (stop_b t (Nat.zero_le _))
        (t.queryFree fun k hk ↦ .inl (by have := t.g_le_g (Nat.zero_le k) hk; omega)) hDa)
    have hpost : ¬ CommitPost prog input (t.o.layout, t.o.rate) ()
        (readKeep (keepAt t 0 ρ) (H.take t.a0)) := fun hp ↦ by
      have := t.doomA _ (sameH_ext (keepAt t 0 ρ) (t.T.b 0))
      rw [take_ext _ ha0.le (by omega)] at this
      exact hnota (this hp)
    by_contra hnq
    refine hpost ⟨⟨s, keepWord ((t.o.code 0).κ + (t.o.code 0).R) (keepAt t 0 ρ 0) W₀, hlay, ?_,
      fun q hq hM ↦ hnq ⟨q, hM, fun x hx u hxs ↦ ?_⟩⟩, stackShape_keep t hr _⟩
    · have hc : (commits (readKeep (keepAt t 0 ρ) (H.take t.a0)))[0]? =
          some ((t.o.code 0).κ + (t.o.code 0).R, 2 ^ laneBits,
            keepWord ((t.o.code 0).κ + (t.o.code 0).R) (keepAt t 0 ρ 0) W₀) := by
        rw [commits_readKeep, hW₀]; rfl
      simp only [Front.firstWord, List.head?_eq_getElem?, hc, Option.map_some]
    · obtain ⟨T, hA, hlisted, hag⟩ := hq
      have hkept : ∀ v ∈ T, (v : ℕ) ∈ ρ.image Fin.val := fun v hv ↦ by
        have hl := hlisted v hv
        unfold Listed at hl
        have hk : keepAt t 0 ρ 0 (v.val % 2 ^ ((t.o.code 0).κ + (t.o.code 0).R)) := by
          by_contra hn
          rw [keepWord_of_not hn] at hl
          simp at hl
        rcases hk with ⟨-, y, hy, hyv⟩ | ⟨h, -⟩
        · refine Finset.mem_image.2 ⟨y, hy, ?_⟩
          rw [hyv, Nat.mod_eq_of_lt (lt_of_lt_of_eq v.isLt (congrArg (2 ^ ·) hns))]
        · exact absurd rfl h
      have hsub : T.image Fin.val ⊆ ρ.image Fin.val := fun y hy ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
        exact hkept v hv
      have hA' : thrOf (LeanIsa.leanIsaμ prog s) t.o.rate = (t.o.code 0).thr := by rw [hμs]; rfl
      rw [hA'] at hA
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ Fin.val_injective,
          Finset.card_image_of_injective _ Fin.val_injective, hρc]
        exact hA)
      obtain ⟨v, hv, hvx⟩ := Finset.mem_image.1 (heq ▸ Finset.mem_image_of_mem Fin.val hx)
      have hvx' : v = ⟨x.val, hxs⟩ := Fin.ext hvx
      subst hvx'
      have hag' := hag _ hv u
      have hkx : keepAt t 0 ρ 0 (x.val % 2 ^ ((t.o.code 0).κ + (t.o.code 0).R)) :=
        (keepAt_self t le_rfl).2 hx
      unfold laneOf at hag' ⊢
      rw [keepWord_of hkx] at hag'
      rw [wordOf_eq_of_some hH0]
      exact hag'
  have hA : (t.o.code 0).thr ≤ (agreeSet t 0 G).card := hsup.2
  obtain ⟨ρ₀, q, -, -, hM, hagree⟩ := exchange (agreeSet t 0 G) hA (k := 2 ^ (t.o.code 0).κ)
    (by omega) (fun _ q ↦ M3Holds (leanIsaInstance prog s) input q) (stackAgrees t s) member
    fun _ _ q q' T _ _ hT hagq hagq' v hv' u hvs ↦ by
      have h64 : LeanIsa.leanIsaμ prog s - laneBits + t.o.rate ≤ 64 := by
        rw [hns]; exact (t.o.code 0).h64
      let T' : Finset (Fin (2 ^ (LeanIsa.leanIsaμ prog s - laneBits + t.o.rate))) :=
        T.map ⟨fun x ↦ ⟨x.val, lt_of_lt_of_eq x.isLt (congrArg (2 ^ ·) hns.symm)⟩,
          by intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hT' : 2 ^ (LeanIsa.leanIsaμ prog s - laneBits) ≤ T'.card := by
        rw [Finset.card_map, hκs]; exact hT
      have he := enc_eq_of_agree h64 (blockOf q u) (blockOf q' u) T' hT' fun w hw ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hw
        exact (hagq x hx u _).symm.trans (hagq' x hx u _)
      rw [he]
      exact hv' u hvs
  exact ⟨s, q, hlay, hsadm, hM, hagree⟩

end
end Recursion
