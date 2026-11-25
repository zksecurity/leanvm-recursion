/-
  Recursion.Extractor.LargerQ

  Q over a complete word on a larger list without a collision is Q or R there: the bad set of Q
  over a complete word is fixed before the group's challenges.
-/

module

public import Recursion.Extractor.TheoremE
public import Recursion.HashReads
public import Recursion.Rom.Mono

/-!
# Q over a complete word on a larger list

Let `L ⊆ L'` be lists with no collision among the inputs of `L'`, the run through `L` accept, and
Q hold at level `i` with the level's word `W_i` complete on `L`. The run through `L'` accepts too
(`accepted_mono`), its history reads more columns than the history read on `L`
(`listedHistory_readsFewer`), and both have the same events up to the words, so the opening's
values are the same (`openingRun_sameH`).

The history's commitments are the run's roots with their extracted words
(`commits_listedHistory`). A complete root's word lists every column, so on `L'` it is the same
word (`wordOf_eq_of_complete`): the same listed columns `Λ_i`, the same folded word `c_i`. So
"supported" means the same on `L'`, the glued claim is the same, and an unsupported member of the
list of `W_{i+1}` on `L` is one on `L'`, whose list is on more listed columns of a word with the same
leaves on the columns `L` lists. If `L'` has a bad group, that is R; otherwise lemma O on `L'` gives
the commitments' shapes and lemma S on `L'` the separation at the out-of-domain point: Q on `L'`
(**`queryPassOnLargerList`**).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open Recursion.Density
open VerifierProgram

@[expose] public section

/-! ## Commitments of readings -/

theorem commits_of_readsFewer {h₀ h : List Ev} (hh : ReadsFewer h₀ h) :
    ∀ {i ht w : ℕ} {W₀ : Word}, (commits h₀)[i]? = some (ht, w, W₀) →
      ∃ W, (commits h)[i]? = some (ht, w, W) ∧ ListsFewer W₀ W := by
  induction hh with
  | nil => intro i ht w W₀ hc; simp [commits] at hc
  | @cons e₀ e es₀ es he _ ih =>
    intro i ht w W₀ hc
    rcases he with rfl | ⟨ht', w', V, V', rfl, rfl, hV⟩
    · cases e₀ with
      | commit ht' w' V =>
        rcases i with _ | i
        · simp only [commits, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hc ⊢
          obtain ⟨rfl, rfl, rfl⟩ := hc
          exact ⟨V, ⟨rfl, rfl, rfl⟩, fun p ↦ .inr rfl⟩
        · simp only [commits, List.getElem?_cons_succ] at hc ⊢
          exact ih hc
      | _ => simp only [commits] at hc ⊢; exact ih hc
    · rcases i with _ | i
      · simp only [commits, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hc ⊢
        obtain ⟨rfl, rfl, rfl⟩ := hc
        exact ⟨V', ⟨rfl, rfl, rfl⟩, hV⟩
      · simp only [commits, List.getElem?_cons_succ] at hc ⊢
        exact ih hc

/-! ## The commitments of the listed history -/

variable (V : SeededVerifier) [V.Facts]

omit [V.Facts] in
/-- **The listed history's commitments are the run's roots with their extracted words.** -/
theorem commits_listedHistory {hash : Bytes → Option Digest}
    {perm : KeccakState → Option KeccakState} {L : List Bytes} {π : Proof}
    (hl : Accepted V (listedTable V.prog hash L) perm π) :
    commits (listedHistory V hash perm L π) =
      (listedRoots V hash perm L π).map fun r ↦
        (r.2.1, r.2.2, extract (listedTable V.prog hash L) r.1 r.2.1 r.2.2) := by
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify_from [] hl
  have hR := xrun_rootsInv (listedTable V.prog hash L) perm _ _ []
    (by simp [RootsInv, commits]) hx
  unfold RootsInv at hR
  have hlh : listedHistory V hash perm L π =
      extractedFrom (listedTable V.prog hash L) perm V.seed V.program [] π :=
    rfl
  rw [hlh, hR]
  congr 1
  have hxm := xrun_eq_join (listedTable V.prog hash L) perm V.program
    ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ []
  rw [hx] at hxm
  have hxm' : xrunM (m := Option) (listedTable V.prog hash L) (listedTable V.prog hash L) perm
      V.program ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] =
        some (some (true, s, extractedFrom (listedTable V.prog hash L) perm V.seed
          V.program [] π)) := by
    rcases h : xrunM (m := Option) (listedTable V.prog hash L) (listedTable V.prog hash L) perm
      V.program ⟨⟨seed, []⟩, π.stream, π.openings, []⟩ [] with _ | _ | x
    · rw [h] at hxm; cases hxm
    · rw [h] at hxm; cases hxm
    · rw [h] at hxm
      simp only [Option.join_some, Option.some.injEq] at hxm
      rw [hxm]
  unfold listedRoots
  rw [hseed]
  simp only
  rw [runWithHash_eq_map (listedTable V.prog hash L) _ _ _ _ [], hxm']
  rfl

/-! ## The opening on alike histories -/

theorem walkOpening_sameH (μ : ℕ) : ∀ (levels : List Whir.Level) (i : ℕ) (s : WhirStateT)
    {l l' : List Ev}, SameH l l' → walkOpening μ i levels s l = walkOpening μ i levels s l'
  | [], _, _, _, _, _ => by simp [walkOpening]
  | [level], i, s, l, l', hs => by
    rcases h1 : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, l₁, l₂⟩
    · simp only [walkOpening, h1, retSplit_none_sameH hs _ h1]
    · obtain ⟨h1', -, hs2⟩ := retSplit_sameH hs _ h1
      rcases h2 : (finStep μ i level r).retSplit l₂ with _ | ⟨f, l₃, l₄⟩
      · simp only [walkOpening, h1, h1', h2, retSplit_none_sameH hs2 _ h2]
      · simp only [walkOpening, h1, h1', h2, (retSplit_sameH hs2 _ h2).1]
  | level :: next :: rest, i, s, l, l', hs => by
    rcases h1 : (foldRoundsT level.fold s []).retSplit l with _ | ⟨r, l₁, l₂⟩
    · simp only [walkOpening, h1, retSplit_none_sameH hs _ h1]
    · obtain ⟨h1', -, hs2⟩ := retSplit_sameH hs _ h1
      rcases h2 : (midStep μ i level next r).retSplit l₂ with _ | ⟨m, l₃, l₄⟩
      · simp only [walkOpening, h1, h1', h2, retSplit_none_sameH hs2 _ h2]
      · obtain ⟨h2', -, hs3⟩ := retSplit_sameH hs2 _ h2
        simp only [walkOpening, h1, h1', h2, h2', walkOpening_sameH μ (next :: rest) (i + 1) _ hs3]

omit [V.Facts] in
/-- **The opening's values are the same on alike histories.** -/
theorem openingRun_sameH {h h' : List Ev} (hs : SameH h h') :
    openingRun V h = openingRun V h' := by
  unfold openingRun
  rcases h1 : V.front.retSplit h
    with _ | ⟨⟨⟨layout, R⟩, claims, ρ⟩, l₁, l₂⟩
  · simp only [retSplit_none_sameH hs _ h1]
  · obtain ⟨h1', -, hs2⟩ := retSplit_sameH hs _ h1
    simp only [h1']
    split
    · rcases h2 : (sumcheckRoundPoly 3 (Doom.batchedT claims ρ) none).retSplit l₂
        with _ | ⟨quad, l₃, l₄⟩
      · simp only [retSplit_none_sameH hs2 _ h2]
      · obtain ⟨h2', -, hs3⟩ := retSplit_sameH hs2 _ h2
        simp only [h2', walkOpening_sameH _ _ _ _ hs3]
    · rfl

/-! ## Complete words -/

omit [V.Facts] in
/-- **A complete word is the same word on a larger list.** -/
theorem wordOf_eq_of_complete {hash : Bytes → Option Digest}
    {perm : KeccakState → Option KeccakState} {L L' : List Bytes} {π : Proof}
    (hl : Accepted V (listedTable V.prog hash L) perm π)
    (hfew : ReadsFewer (listedHistory V hash perm L π) (listedHistory V hash perm L' π))
    (hr' : V.program.Reachable (listedHistory V hash perm L' π)) {i : ℕ}
    (hW : WordComplete V hash perm L π i) :
    ∃ ht w, (commits (listedHistory V hash perm L π))[i]?.map (fun c ↦ (c.1, c.2.1)) =
        some (ht, w) ∧
      ∀ p < 2 ^ ht, wordOf (commits (listedHistory V hash perm L π)) i p =
        wordOf (commits (listedHistory V hash perm L' π)) i p := by
  obtain ⟨r, hri, hc⟩ := hW
  have hci : (commits (listedHistory V hash perm L π))[i]? =
      some (r.2.1, r.2.2, extract (listedTable V.prog hash L) r.1 r.2.1 r.2.2) := by
    rw [commits_listedHistory V hl, List.getElem?_map, hri]; rfl
  obtain ⟨W', hci', hfw⟩ := commits_of_readsFewer hfew hci
  refine ⟨r.2.1, r.2.2, by rw [hci]; rfl, fun p hp ↦ ?_⟩
  rw [wordOf_eq_of_some hci, wordOf_eq_of_some hci']
  obtain ⟨o, ho⟩ := hc p hp
  have hlen : (extract (listedTable V.prog hash L) r.1 r.2.1 r.2.2 p).length = r.2.2 := by
    by_cases hw : r.2.2 = 0
    · rcases partShaped_extract (listedTable V.prog hash L) r.1 r.2.1 r.2.2 p with h | h
      · rw [h, hw]; rfl
      · exact h
    · exact (length_extract hw).2 ⟨o, ho⟩
  rcases hfw p with h0 | h0
  · rw [h0] at hlen ⊢
    have hpart := partShaped_of_reachable hr' _ (List.mem_of_getElem? hci') p
    rcases hpart with h1 | h1
    · exact h1.symm
    · simp only [List.length_nil] at hlen
      rw [← hlen] at h1
      exact (List.length_eq_zero_iff.1 h1).symm
  · exact h0

/-! ## Q on the larger list -/

omit [V.Facts] in
theorem openingRun_nil : openingRun V [] = none := by
  unfold openingRun
  rw [retSplit_nil_eq_none fun a h ↦ ?_]
  simp only [SeededVerifier.front, openingFront, bind_eq] at h
  obtain ⟨_, h1, -⟩ := bind_eq_ret_iff h
  simp only [readAnnouncedSizes, bind_eq] at h1
  obtain ⟨_, h2, -⟩ := bind_eq_ret_iff h1
  exact readScalars_ne_ret (by simp) _ h2

/-- **The shapes of the commitments**, without a bad group witnessed by a reading that keeps the
opened columns of the stack's word: commitment `k` has the height of level `k`'s code. -/
theorem commit_shape {H : List Ev} (t : Trace V H)
    (hacc : V.program.after H = some (.ret true))
    (hr : V.program.Reachable H) (hsep : ThresholdsSeparate)
    (hnoR : NoBadOpened V t) {k : ℕ} (hk : k ≤ t.o.mids.length) :
    ∃ wd W, (commits H)[k]? = some ((t.o.code k).κ + (t.o.code k).R, wd, W) := by
  obtain ⟨Fz, TDo, -⟩ := traceDoom_common t (length_commits_front t hacc hr hsep hnoR)
  have hD := (lemmaO t hacc hr hsep hnoR).1 k hk
  obtain ⟨lv, hlv⟩ : ∃ lv, t.o.levels[k]? = some lv :=
    ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
  rcases Nat.lt_or_ge k t.o.mids.length with hlt | hge
  · obtain ⟨nx, hnx⟩ : ∃ nx, t.o.levels[k + 1]? = some nx :=
      ⟨_, List.getElem?_eq_getElem (by have := t.hlen; omega)⟩
    have hg := TDo.g k hlt lv nx hlv hnx
    rw [readKeep_take] at hg
    obtain ⟨-, -, hood⟩ := hg.1 hD
    obtain ⟨cs₀, W', hcs, hlen, -, -, hAF⟩ := midC_get hood.1
    obtain ⟨-, W, hW, -⟩ := hAF.1.2
    have hget : (commits (readKeep (keepOpened V t) (H.take (t.T.g k))))[k]? =
        some ((t.o.code k).κ + (t.o.code k).R, wdOf k lv.fold, W) := by
      rw [hcs, List.getElem?_append_left (by omega)]; exact hW
    obtain ⟨W₀, hW₀, -⟩ := commits_readKeep_some hget
    exact ⟨_, _, commits_take_getElem? hW₀⟩
  · obtain rfl : k = t.o.mids.length := by omega
    have hg := TDo.finG lv hlv
    rw [readKeep_take] at hg
    obtain ⟨-, -, hAF⟩ := hg.1 hD
    obtain ⟨-, W, hW, -⟩ := hAF.1.2
    obtain ⟨W₀, hW₀, -⟩ := commits_readKeep_some hW
    exact ⟨_, _, commits_take_getElem? hW₀⟩

theorem listedO_laneO_of_word {cs cs' : List (ℕ × ℕ × Word)} {i n : ℕ}
    (hw : cs[i]?.map (fun c ↦ c.2.1) = cs'[i]?.map (fun c ↦ c.2.1))
    (hv : ∀ v < n, wordOf cs i v = wordOf cs' i v) :
    listedO i cs n = listedO i cs' n ∧ laneO i cs n = laneO i cs' n := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [listedO, Finset.mem_filter, Finset.mem_univ, true_and, hv v v.isLt, hw]
  · funext j v
    simp only [laneO, hv v v.isLt]

theorem length_commits_of_readsFewer {h₀ h : List Ev} (hh : ReadsFewer h₀ h) :
    (commits h₀).length = (commits h).length := by
  induction hh with
  | nil => rfl
  | @cons e₀ e es₀ es he _ ih =>
    rcases he with rfl | ⟨ht, w, W, W', rfl, rfl, -⟩
    · cases e₀ <;> simp [commits, ih]
    · simp [commits, ih]

/-- **A column listed on a smaller list is listed on the larger one, with the same leaf.** -/
theorem listed_of_readsFewer {h h' : List Ev} (hfew : ReadsFewer h h')
    (hr' : ∀ c ∈ commits h', PartShaped c.2.1 c.2.2) {i n : ℕ} {v : Fin n}
    (hv : v ∈ listedO i (commits h) n) :
    v ∈ listedO i (commits h') n ∧ wordOf (commits h) i v = wordOf (commits h') i v := by
  rcases hc : (commits h)[i]? with _ | ⟨ht, w, W⟩
  · have hlen := (length_commits_of_readsFewer hfew).symm
    have hc' : (commits h')[i]? = none := by
      rw [List.getElem?_eq_none_iff] at hc ⊢; omega
    simp only [listedO, wordOf, hc, hc', Finset.mem_filter, Finset.mem_univ, true_and,
      Option.map_none, Option.getD_none] at hv ⊢
    exact ⟨hv, trivial⟩
  · obtain ⟨W', hc', hfw⟩ := commits_of_readsFewer hfew hc
    rw [mem_listedO hc] at hv
    have heq : W v = W' v := by
      rcases hfw v with h0 | h0
      · rw [h0] at hv ⊢
        rcases hr' _ (List.mem_of_getElem? hc') v with h1 | h1
        · exact h1.symm
        · simp only [List.length_nil] at hv
          rw [← hv] at h1
          exact (List.length_eq_zero_iff.1 h1).symm
      · exact h0
    rw [mem_listedO hc', wordOf_eq_of_some hc, wordOf_eq_of_some hc', ← heq]
    exact ⟨hv, rfl⟩

/-- **Q over a complete word on a larger list is Q there**, unless a group of the larger list's
history has bad challenges witnessed by a reading that keeps the opened columns of the stack's
word; and the opening's values are the same. -/
theorem queryPass_larger {hash : Bytes → Option Digest} {perm : KeccakState → Option KeccakState}
    {L L' : List Bytes} {π : Proof} {i : ℕ} (hL : L ⊆ L') (hcol : ¬ Collision V.prog hash L')
    (hl : Accepted V (listedTable V.prog hash L) perm π) (hQ : QueryPassAt V hash perm L π i)
    (hW : WordComplete V hash perm L π i) :
    openingRun V (listedHistory V hash perm L' π) =
        openingRun V (listedHistory V hash perm L π) ∧
      (QueryPassAt V hash perm L' π i ∨
        ∃ t : Trace V (listedHistory V hash perm L' π), ¬ NoBadOpened V t) := by
  have hinj' := answersInj_of_not_collision hcol
  have hl' := Recursion.Rom.accepted_mono (listedTable_mono V.prog hL) (fun _ _ h ↦ h) hl
  obtain ⟨hacc, o, ho, hcase⟩ := hQ
  have hne : listedHistory V hash perm L π ≠ [] := by
    intro h; rw [h, openingRun_nil] at ho; cases ho
  have hfew := (listedHistory_readsFewer V hL hinj' π).resolve_left hne
  have hO := (openingRun_sameH V (sameH_of_readsFewer hfew)).symm
  refine ⟨hO, ?_⟩
  have hafter' : V.program.after (listedHistory V hash perm L' π) =
      some (.ret true) := (after_extractedHistory _ _ hl').1
  have hr' := reachable_listedHistory V (perm := perm) hinj' π
  have hps := partShaped_of_reachable hr'
  obtain ⟨t⟩ := trace_of_accepts V hafter'
  by_cases hnoR : NoBadOpened V t
  swap
  · exact .inr ⟨t, hnoR⟩
  left
  have hto : t.o = o := Option.some.inj (t.ho.symm.trans (hO.trans ho))
  subst hto
  obtain ⟨ht, w, hhw, hweq⟩ := wordOf_eq_of_complete V hl hfew hr' hW
  refine ⟨hacc, t.o, t.ho, ?_⟩
  have hiL : i ≤ t.o.mids.length := by rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨wd, Wi, hshape⟩ := commit_shape V t hafter' hr' thresholdsSeparate hnoR hiL
  -- The level's word is the same on `L'`.
  have hcongr : listedO i (commits (listedHistory V hash perm L π)) (t.o.code i).n =
        listedO i (commits (listedHistory V hash perm L' π)) (t.o.code i).n ∧
      laneO i (commits (listedHistory V hash perm L π)) (t.o.code i).n =
        laneO i (commits (listedHistory V hash perm L' π)) (t.o.code i).n := by
    rcases hci : (commits (listedHistory V hash perm L π))[i]? with _ | ⟨ht₀, w₀, W₀⟩
    · rw [hci] at hhw; cases hhw
    · obtain ⟨W', hci', -⟩ := commits_of_readsFewer hfew hci
      rw [hci'] at hshape
      simp only [Option.some.injEq, Prod.mk.injEq] at hshape
      rw [hci] at hhw
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hhw
      obtain ⟨rfl, rfl⟩ := hhw
      refine listedO_laneO_of_word (by rw [hci, hci']; rfl) fun v hv ↦ hweq v ?_
      rw [hshape.1]; exact hv
  obtain ⟨hlis, hlan⟩ := hcongr
  have hfold : ∀ lf, foldedWord i (commits (listedHistory V hash perm L π)) (t.o.code i) lf =
      foldedWord i (commits (listedHistory V hash perm L' π)) (t.o.code i) lf := fun lf ↦ by
    unfold foldedWord; rw [hlan]
  rcases hcase with ⟨hi, r, m, next, hrm, hnext, -, V, hV, hns, hclaim⟩ | ⟨hi, hns, hclaim⟩
  · refine .inl ⟨hi, r, m, next, hrm, hnext, ?_, V, ?_, ?_, hclaim⟩
    · have hm : t.o.mids[i] = (r, m) := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hrm)
      have := lemmaS t hafter' hr' thresholdsSeparate hnoR hi hnext
      rw [hm] at this
      exact this
    · simp only [iListOn, Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢
      obtain ⟨hc, T, hT, hcard, hag⟩ := hV
      refine ⟨hc, T, fun v hv ↦ (listed_of_readsFewer hfew hps (hT hv)).1, hcard,
        fun u v hv ↦ ?_⟩
      rw [← hag u v hv]
      simp only [rowsOf, laneO]
      rw [(listed_of_readsFewer hfew hps (hT hv)).2]
    · rw [← hlis, ← hfold]
      exact hns
  · subst hi
    refine .inr ⟨rfl, ?_, hclaim⟩
    rw [← hlis, ← hfold]
    exact hns

/-- **Q over a complete word on a larger list is Q or R there.** -/
theorem queryPassOnLargerList : QueryPassOnLargerList V := by
  intro hash perm L L' π i hL hcol hl hQ hW
  obtain ⟨hO, h | ⟨t, hnot⟩⟩ := queryPass_larger V hL hcol hl hQ hW
  · exact ⟨hO, .inl h⟩
  · refine ⟨hO, .inr ⟨hQ.1, ?_⟩⟩
    by_contra hno
    exact hnot (noBadOpened_of_noBad t hno)

end
end Recursion
