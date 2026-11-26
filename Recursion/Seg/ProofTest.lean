/-
  Recursion.Seg.ProofTest

  The events of the proof game at a pair of permutations as a group test of the split experiment: a
  group's bad challenges for the doom at the pair's halves, or an unsupported member or residual
  passing a query group.
-/

module

public import Recursion.SecondDigest.Split
public import Recursion.Seg.SecondDecide
public import Recursion.Salted.Proof.Win
public import Recursion.Extractor.Larger
public import Recursion.Extractor.LargerQ

/-!
# The proof game's events at two halves, as a group test

For the verifier with a second public digest of `prog` at the public input `input` and a pair of
pair `T`, a group from a boundary `h` to its end `h_e` has a **bad end at `T`**
(`proofEnd₂ prog input T h h_e`) when its challenges are bad on `h` for the doom at the pair's
halves (`BadChallenges` of `seededAt₂ (pairSegments T)`), or `h` is the start of a level's query
group and an unsupported member or residual passes it (`QueryPassEnd`, which reads no doom).
`proofTestD prog input T x` holds when no group of `x` from its last boundary has a bad end.

* **The keys of a reading** (`segmentKeys_mono`): a reading with fewer listed columns announces
  the same sizes and its first word lists fewer columns, so its candidates are among the
  history's (`Density.mem_stackCands_of_listsFewer`, at the admissible shape the announced sizes
  have) and so are its keys.
* **Reads** (`proofTestD_reads`): along the group from a boundary `h`, the test reads the pair
  only at the half queries of `h` (`splitKeys`): every reading of `h` with fewer columns reads the
  segment functions at its keys (`doomAt₂_readsKeys`), which are among `h`'s.
* **Sparse** (`proofTestD_sparse`): from a reachable boundary, the group's escape, discounted by
  the proof of work before it, is at most `2^-128`: at the start of a query group by the query
  event's density (`escRet_passes_le`), elsewhere by the density of bad challenges at the pair's
  halves (`SecondDigest.badChallengesRareAt₂`).
* **On a larger list** (`proofEnd₂_of_event`): a bad group at the pair's halves, or an unsupported
  member or residual passing the query group of a completely listed level, on a list `L` is a group
  with a bad end at the pair on a larger list `L'` without a collision. A bad group moves to `L'`
  as it is (`badGroup_larger`); the query event moves to `L'` (`queryPass_larger`,
  `queryPassEnd_of_queryPass`) unless a group has bad challenges witnessed by a reading that keeps
  the opened columns of the stack's word, and such a reading has no candidate and no key
  (`segmentKeys_keep`), so its doom at the pair's halves is its doom at Keccak's segments, the
  certificate's (`badChallengesAt_of_keep`).

`proofTest₂ prog`: the test for every public input of two digests, reading at most `2^37` half
queries per group and escaping with probability at most `2^-128`.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open Recursion.Split Recursion.SecondDigest Recursion.Doom VerifierProgram
open scoped ENNReal

@[expose] public section

/-! ## Readings with fewer listed columns -/

theorem boundary_cons {e : Ev} {es : List Ev} (hne : es ≠ []) :
    Boundary (e :: es) ↔ Boundary es := by
  cases es with
  | nil => exact absurd rfl hne
  | cons e₂ es₂ => simp only [Boundary, List.getLast?_cons_cons]

theorem boundary_sameH {a b : List Ev} (hs : Density.SameH a b) : Boundary a ↔ Boundary b := by
  induction hs with
  | nil => exact Iff.rfl
  | @cons e e' es es' he hs ih =>
    by_cases hne : es = []
    · subst hne
      have : es' = [] := List.length_eq_zero_iff.1 (by rw [← hs.length_eq]; rfl)
      subst this
      rcases he with rfl | ⟨ht, w, W, W', rfl, rfl⟩
      · exact Iff.rfl
      · simp [Boundary]
    · have hne' : es' ≠ [] := fun h0 ↦ hne (List.length_eq_zero_iff.1 (by
        rw [hs.length_eq, h0]; rfl))
      rw [boundary_cons hne, boundary_cons hne']
      exact ih

theorem noBnd_sameH {a a' b b' : List Ev} (hs : Density.SameH a b) (hs' : Density.SameH a' b')
    (hn : NoBnd a a') : NoBnd b b' := by
  intro n h1 h2 hb
  rw [← hs.length_eq] at h1
  rw [← hs'.length_eq] at h2
  exact hn n h1 h2 ((boundary_sameH (hs'.take n)).2 hb)

variable (prog : LeanIsaProgram)

theorem candKeys_subset {s : Sizes} {L L' : List (Column (verifierLayout prog s).stackLog)}
    (hL : ∀ q ∈ L, q ∈ L') : ∀ k ∈ candKeys prog s L, k ∈ candKeys prog s L' := by
  induction L with
  | nil => intro k hk; simp [candKeys] at hk
  | cons q L ih =>
    intro k hk
    unfold candKeys at hk
    rw [List.foldr_cons, Finset.mem_union] at hk
    rcases hk with hk | hk
    · exact mem_candKeys prog (hL q List.mem_cons_self) hk
    · exact ih (fun q' hq' ↦ hL q' (List.mem_cons_of_mem _ hq')) k hk

/-- **The keys of a reading with fewer listed columns are keys of the history.** -/
theorem segmentKeys_mono {h₀ h : List Ev} (hf : ReadsFewer h₀ h) :
    ∀ k ∈ segmentKeys prog h₀, k ∈ segmentKeys prog h := by
  have hs : Density.SameH h₀ h := (Density.sameH_of_readsFewer hf).symm
  intro k hk
  unfold segmentKeys announcedOf at hk ⊢
  rcases hr : (readAnnouncedSizes (bytecodeWords prog)).retSplit h₀ with _ | ⟨a, l₁, l₂⟩
  · simp [hr] at hk
  · rw [hr] at hk
    rw [(Density.retSplit_sameH hs _ hr).1]
    obtain ⟨-, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hr
    obtain ⟨s, hg⟩ := good_of_readSizes prog ha
    have hadm : Whir.Admissible (verifierLayout prog s).stackLog a.2 := by
      rw [← hg.1]
      exact hg.2.2.1
    simp only [Option.map_some, Option.bind_some, sizesOf_good hg] at hk ⊢
    rcases hW₀ : firstWord h₀ with _ | W₀
    · simp [hW₀] at hk
    · obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1
        (by rw [← Density.isSome_firstWord_sameH hs, hW₀, Option.isSome_some])
      rw [hW₀] at hk
      rw [hW]
      simp only [Option.map_some, Option.getD_some] at hk ⊢
      have hl : ListsFewer W₀ W := Density.listsFewer_firstWord hf hW₀ hW
      have hsub : ∀ q ∈ stackCands prog s a.2 W₀, q ∈ stackCands prog s a.2 W :=
        fun q hq ↦ Density.mem_stackCands_of_listsFewer hadm hl hq
      generalize stackCands prog s a.2 W₀ = L₀ at hk hsub
      generalize stackCands prog s a.2 W = L at hsub ⊢
      exact candKeys_subset prog hsub k hk

/-- **The keys of a prefix are keys of the history.** -/
theorem segmentKeys_prefix {h H : List Ev} (hp : h <+: H) :
    ∀ k ∈ segmentKeys prog h, k ∈ segmentKeys prog H := by
  obtain ⟨t, rfl⟩ := hp
  intro k hk
  unfold segmentKeys announcedOf at hk ⊢
  rcases hr : (readAnnouncedSizes (bytecodeWords prog)).retSplit h with _ | ⟨a, l₁, l₂⟩
  · simp [hr] at hk
  · rw [hr] at hk
    rw [VerifierProgram.retSplit_append t hr]
    rcases hw : firstWord h with _ | W
    · simp [hw] at hk
    · rw [hw] at hk
      rw [firstWord_append hw]
      exact hk

/-! ## The test -/

variable (input : PublicInput₂)

/-- **A bad end at the pair `T`** of the group from `h` to `h_e`: its challenges are bad on `h`
for the doom at the pair's halves, or an unsupported member or residual passes the query group
from `h`. -/
def proofEnd₂ (T : PermutationPair) (h h_e : List Ev) : Prop :=
  BadChallenges (seededAt₂ (pairSegments T) prog input) h h_e ∨
    QueryPassEnd (seededSecondDigest prog input) h h_e

/-- **The proof game's test at the pair `T`**: no group of `x` from a boundary with no boundary
after it in `x` has a bad end at `T`. -/
def proofTestD (T : PermutationPair) (x : List Ev) : Prop :=
  ¬ ∃ h₁ h₂, h₂ <+: x ∧ Boundary h₁ ∧ GroupEnd (programOf₂ prog input) h₁ h₂ ∧ NoBnd h₁ x ∧
    proofEnd₂ prog input T h₁ h₂

variable {prog input}

/-- **Along the group from a boundary `h`, the test is the absence of a bad end of that
group.** -/
theorem proofTestD_iff {T : PermutationPair} {h x : List Ev} (hb : Boundary h) (hp : h <+: x)
    (hn : NoBnd h x) :
    proofTestD prog input T x ↔
      ¬ ∃ h₂, h₂ <+: x ∧ GroupEnd (programOf₂ prog input) h h₂ ∧ proofEnd₂ prog input T h h₂ := by
  refine not_congr ⟨?_, fun ⟨h₂, h1, h2, h3⟩ ↦ ⟨h, h₂, h1, hb, h2, hn, h3⟩⟩
  rintro ⟨h₁, h₂, h1, hb₁, hg, hn₁, he⟩
  have hp₁ : h₁ <+: x := hg.1.trans h1
  have heq : h₁ = h := by
    rcases lt_trichotomy h₁.length h.length with hlt | heq | hgt
    · exact absurd (by rw [List.prefix_iff_eq_take.1 hp] at hb; exact hb)
        (hn₁ h.length hlt hp.length_le)
    · exact List.prefix_of_prefix_length_le hp₁ hp heq.le |>.eq_of_length heq
    · exact absurd (by rw [List.prefix_iff_eq_take.1 hp₁] at hb₁; exact hb₁)
        (hn h₁.length hgt hp₁.length_le)
  subst heq
  exact ⟨h₂, h1, hg, he⟩

/-- **The test holds at a boundary.** -/
theorem proofTestD_boundary {T : PermutationPair} {h : List Ev} (hb : Boundary h) :
    proofTestD prog input T h := by
  rw [proofTestD_iff hb (List.prefix_refl h) (noBnd_refl h)]
  rintro ⟨h₂, hp, hg, he⟩
  obtain rfl := hg.1.eq_of_length (le_antisymm hg.1.length_le hp.length_le)
  rcases he with ⟨-, -, h₀, -, -, hD, hD'⟩ | hq
  · exact hD' (by simpa using hD)
  · exact not_badEnd_self (seededSecondDigest prog input) h (.inr hq)

/-! ## Reads -/

/-- **A bad group's challenges read the pair only at the half queries of its boundary.** -/
theorem badChallenges₂_congr {h h₂ : List Ev} (T T' : PermutationPair)
    (hT : ∀ q ∈ splitKeys prog h, T.ans q = T'.ans q) (hn : NoBnd h h₂) :
    BadChallenges (seededAt₂ (pairSegments T) prog input) h h₂ ↔
      BadChallenges (seededAt₂ (pairSegments T') prog input) h h₂ := by
  have hseg : ∀ k ∈ segmentKeys prog h, pairSegments T k.1 k.2 = pairSegments T' k.1 k.2 :=
    fun k hk ↦ by
      rw [← ans_segmentQuery, ← ans_segmentQuery]
      exact hT _ (Finset.mem_image_of_mem _ hk)
  unfold BadChallenges
  refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ exists_congr fun h₀ ↦
    and_congr_right fun hf ↦ and_congr_right fun _ ↦ ?_
  have hseg₀ : ∀ k ∈ segmentKeys prog h₀,
      pairSegments T k.1 k.2 = pairSegments T' k.1 k.2 :=
    fun k hk ↦ hseg k (segmentKeys_mono prog hf k hk)
  have hs : Density.SameH h₀ h := (Density.sameH_of_readsFewer hf).symm
  have hn₀ : NoBnd h₀ (h₀ ++ h₂.drop h.length) := by
    obtain ⟨g, rfl⟩ := hp
    rw [List.drop_left]
    exact noBnd_sameH hs.symm (hs.symm.append (Density.sameH_refl g)) hn
  show doomAt₂ _ prog input h₀ = true ∧ ¬ doomAt₂ _ prog input _ = true ↔
    doomAt₂ _ prog input h₀ = true ∧ ¬ doomAt₂ _ prog input _ = true
  rw [doomAt₂_readsKeys prog input _ _ h₀ h₀ (List.prefix_refl _) (noBnd_refl _) hseg₀,
    doomAt₂_readsKeys prog input _ _ h₀ _ (List.prefix_append _ _) hn₀ hseg₀]

/-- **A bad end reads the pair only at the half queries of its boundary.** -/
theorem proofEnd₂_congr {h h₂ : List Ev} (T T' : PermutationPair)
    (hT : ∀ q ∈ splitKeys prog h, T.ans q = T'.ans q) (hn : NoBnd h h₂) :
    proofEnd₂ prog input T h h₂ ↔ proofEnd₂ prog input T' h h₂ :=
  or_congr (badChallenges₂_congr T T' hT hn) Iff.rfl

/-- **Along the group from a boundary, the test reads the pair only at the boundary's half
queries.** -/
theorem proofTestD_reads {h : List Ev} (hb : Boundary h) (T T' : PermutationPair)
    (hT : ∀ q ∈ splitKeys prog h, T.ans q = T'.ans q) {x : List Ev} (hp : h <+: x)
    (hn : NoBnd h x) : proofTestD prog input T x ↔ proofTestD prog input T' x := by
  rw [proofTestD_iff hb hp hn, proofTestD_iff hb hp hn]
  refine not_congr (exists_congr fun h₂ ↦ and_congr_right fun h1 ↦ and_congr_right fun hg ↦ ?_)
  exact proofEnd₂_congr T T' hT hg.2.1

/-! ## Sparse -/

/-- **At the end of a group from a boundary, the test is the absence of a bad end of that
group.** -/
theorem proofTestD_end_iff {T : PermutationPair} {h : List Ev} {p : VerifierProgram Bool}
    (hb : Boundary h)
    (ha : (programOf₂ prog input).after h = some p) {l : List Ev} {q : VerifierProgram Bool}
    (hl : ∀ e ∈ l, ChalEv e) (hq : p.after l = some q) (hm : Move q) :
    proofTestD prog input T (h ++ l) ↔ ¬ proofEnd₂ prog input T h (h ++ l) := by
  have hafter : (programOf₂ prog input).after (h ++ l) = some q := by
    rw [VerifierProgram.after_append, ha, Option.bind_some, hq]
  rw [proofTestD_iff hb (List.prefix_append _ _) (noBnd_of_chal hl)]
  refine not_congr ⟨fun ⟨h₂, hp, hg, he⟩ ↦ ?_, fun he ↦ ⟨h ++ l, List.prefix_refl _,
    ⟨List.prefix_append _ _, noBnd_of_chal hl, q, hafter, hm⟩, he⟩⟩
  have hp₂ := hg.1
  obtain ⟨-, -, q₂, ha₂, hm₂⟩ := hg
  have hh₂ : h₂ = h ++ l := by
    obtain ⟨t, ht⟩ := hp
    rcases t with _ | ⟨e, t⟩
    · simpa using ht
    · exfalso
      obtain ⟨l₁, rfl⟩ : h <+: h₂ := List.prefix_of_prefix_length_le (List.prefix_append _ _)
        ⟨_, ht⟩ (by
          have := hp₂.length_le
          omega)
      have hl' : l = l₁ ++ e :: t := by simpa using ht.symm
      have he : ChalEv e := hl e (by rw [hl']; simp)
      rw [hl', ← List.append_assoc, VerifierProgram.after_append, ha₂, Option.bind_some,
        after_move_chal hm₂ he] at hafter
      cases hafter
  rw [← hh₂]
  exact he

attribute [local instance high] instFintypeK

/-- **The test's groups are sparse**: from a reachable boundary, the group's escape, discounted by
the proof of work before it, is at most `2^-128`. -/
theorem proofTestD_sparse (T : PermutationPair) {h : List Ev} {p : VerifierProgram Bool}
    (hr : (programOf₂ prog input).Reachable h) (hb : Boundary h)
    (ha : (programOf₂ prog input).after h = some p) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * esc (proofTestD prog input T) h p ≤
      (2 : ℝ≥0∞)⁻¹ ^ 128 := by
  set V := seededSecondDigest prog input
  have hcongr : esc (proofTestD prog input T) h p =
      esc (fun h' ↦ ¬ proofEnd₂ prog input T h h') h p :=
    Recursion.esc_congr_ends p h fun l q hl hq hm ↦ proofTestD_end_iff hb ha hl hq hm
  rw [hcongr]
  by_cases hQ : ∃ q, queryPoint V h = some q ∧ q.Shaped (commits h)
  · obtain ⟨q, hq, hs⟩ := hQ
    obtain ⟨cont, hc, hm⟩ := queryPoint_after V hq
    change (programOf₂ prog input).after h = _ at hc
    rw [ha] at hc
    cases hc
    obtain ⟨c, hc⟩ := queryPoint_grind V hq
    have hgb : grindBits h = Whir.queryGrindingBits := by
      rw [hc, grindBits_append_grind]
    have hle : esc (fun h' ↦ ¬ proofEnd₂ prog input T h h') h (q.frag.bind cont) ≤
        escRet (fun g _ ↦ ¬ q.Passes (commits h) g) h [] q.frag := by
      have := esc_bind_le_escRet (p₀ := q.frag) hm (fun h' ↦ ¬ proofEnd₂ prog input T h h')
        (fun g _ ↦ ¬ q.Passes (commits h) g) h ?_ q.frag [] (Whir.Sound.noMoves_queryFrag _ _ _)
        (by simp [VerifierProgram.after])
      · simpa using this
      · intro l a hl hbad
        simp only [not_not] at hbad ⊢
        rcases hbad with hbc | ⟨q', hq', -, l', g', he, hl', hp'⟩
        · obtain ⟨rows, hrows⟩ := Density.mustOpen_queryFrag _ _ _ l a hl
          exact absurd ⟨rows, by simpa using hrows⟩ hbc.2.1
        · rw [hq] at hq'
          cases hq'
          obtain rfl := List.append_cancel_left he
          rw [hl] at hl'
          cases hl'
          exact hp'
    have hgb' : min (grindBits h) 64 = Whir.queryGrindingBits := by
      rw [hgb]; decide
    rw [hgb']
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
          escRet (fun g _ ↦ ¬ q.Passes (commits h) g) h [] q.frag := by gcongr
      _ ≤ _ := escRet_passes_le V hq hs
  · have hbs : esc (fun h' ↦ ¬ proofEnd₂ prog input T h h') h p =
        badShare (seededAt₂ (pairSegments T) prog input) h p := by
      unfold badShare
      congr 1
      funext h'
      simp only [proofEnd₂, QueryPassEnd, eq_iff_iff]
      constructor
      · intro hn hbc; exact hn (Or.inl hbc)
      · rintro hn (hbc | ⟨q, hq, hs, -⟩)
        · exact hn hbc
        · exact hQ ⟨q, hq, hs⟩
    rw [hbs]
    exact badChallengesRareAt₂ (pairSegments T) prog input h p hr hb ha


/-! ## Bad groups of readings of the opened columns -/

theorem after_ret_unique {α : Type} {p : VerifierProgram α} {l₁ l₂ : List Ev} {a b : α}
    (h12 : l₁ <+: l₂) (h1 : p.after l₁ = some (.ret a)) (h2 : p.after l₂ = some (.ret b)) :
    a = b := by
  obtain ⟨r, rfl⟩ := h12
  rw [VerifierProgram.after_append, h1, Option.bind_some] at h2
  exact (ret_after_ret h2).2

theorem exists_of_mem_candKeys {s : Sizes} {L : List (Column (verifierLayout prog s).stackLog)}
    {k : Fin 2 × KeccakState} (hk : k ∈ candKeys prog s L) : ∃ q ∈ L, k ∈ rowKeys prog s q := by
  induction L with
  | nil => simp [candKeys] at hk
  | cons q L ih =>
    unfold candKeys at hk
    rw [List.foldr_cons, Finset.mem_union] at hk
    rcases hk with hk | hk
    · exact ⟨q, List.mem_cons_self, hk⟩
    · obtain ⟨q', hq', hk'⟩ := ih hk
      exact ⟨q', List.mem_cons_of_mem _ hq', hk'⟩

/-- **A reading that keeps the opened columns of the stack's word has no key**: its prefixes have
no candidate at the announced sizes. -/
theorem segmentKeys_keep {V : SeededVerifier} [V.Facts] (hV : V.prog = prog) {H : List Ev}
    (t : Trace V H) (hsep : ThresholdsSeparate) (keep : ℕ → ℕ → Prop)
    (hk0 : keep 0 = keepOpened V t 0) (N : ℕ) {p : List Ev}
    (hp : p <+: readKeep keep (H.take N)) (k : Fin 2 × KeccakState) :
    k ∉ segmentKeys prog p := by
  subst hV
  intro hk
  unfold segmentKeys announcedOf at hk
  rcases hr : (readAnnouncedSizes (bytecodeWords V.prog)).retSplit p with _ | ⟨a, l₁, l₂⟩
  · simp [hr] at hk
  rw [hr] at hk
  obtain ⟨hpl, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hr
  have hlenp : p.length ≤ N := by
    have := hp.length_le
    rw [length_readKeep, List.length_take] at this
    omega
  have hsp : Density.SameH p (H.take p.length) := by
    have h1 : Density.SameH (readKeep keep (H.take N)) (H.take N) :=
      (Density.sameH_of_readsFewer (readsFewer_readKeep keep (H.take N))).symm
    obtain ⟨u, hu⟩ := hp
    have h2 := h1.take p.length
    rw [← hu, List.take_left, List.take_take, Nat.min_eq_left hlenp] at h2
    exact h2
  have hl1 : Density.SameH l₁ (H.take l₁.length) := by
    have := hsp.take l₁.length
    rw [hpl, List.take_left, List.take_take, Nat.min_eq_left (by simp)] at this
    exact this
  have ha' : (readAnnouncedSizes (bytecodeWords V.prog)).after (H.take l₁.length) =
      some (.ret a) := by
    rw [← Density.after_sameH hl1]; exact ha
  obtain ⟨la, -, hlaH, hla⟩ := t.ann
  have haeq : a = (t.o.layout, t.o.rate) := by
    have := hlaH.length_le
    rcases Nat.le_total la.length l₁.length with hle | hle
    · exact (after_ret_unique (List.prefix_of_prefix_length_le hlaH (List.take_prefix _ _)
        (by simp; omega)) hla ha').symm
    · exact after_ret_unique (List.prefix_of_prefix_length_le (List.take_prefix _ _) hlaH
        (by simp; omega)) ha' hla
  subst haeq
  obtain ⟨s, hg⟩ := t.good
  simp only [Option.map_some, Option.bind_some, sizesOf_good hg] at hk
  rcases hW : firstWord p with _ | W
  · simp [hW] at hk
  rw [hW] at hk
  simp only [Option.map_some, Option.getD_some] at hk
  obtain ⟨W₀, hW₀⟩ := t.shape0
  -- the first word is the stack's, read at the kept columns
  have hWk : W = keepWord ((t.o.code 0).κ + (t.o.code 0).R) (keep 0) W₀ := by
    have hW' : firstWord (readKeep keep (H.take N)) = some W := by
      obtain ⟨u, hu⟩ := hp
      rw [← hu, Density.firstWord_append_of_isSome (by rw [hW]; rfl), hW]
    have hH0 : (commits H)[0]? = some ((t.o.code 0).κ + (t.o.code 0).R, 2 ^ laneBits, W₀) :=
      commits_take_getElem? (n := t.a0) (by rw [hW₀]; rfl)
    unfold firstWord at hW'
    rw [List.head?_eq_getElem?, commits_readKeep] at hW'
    rcases hc : (commits (H.take N))[0]? with _ | c
    · rw [hc] at hW'; cases hW'
    · rw [hc] at hW'
      have := commits_take_getElem? hc
      rw [hH0] at this
      obtain rfl := (Option.some.inj this).symm
      simp only [Option.map_some, Option.some.injEq] at hW'
      exact hW'.symm
  have hadm : Whir.Admissible (verifierLayout V.prog s).stackLog t.o.rate := by
    rw [← hg.1]; exact hg.2.2.1
  have hnone : ∀ q ∈ stackCands V.prog s t.o.rate W, False := fun q hq ↦ by
    have hc := (listsStacks_stackCands V.prog s t.o.rate hadm W q).1 hq
    have e := stackLog_verifierLayout V.prog s
    rw [hWk] at hc
    exact no_candidates_keep t hsep keep hk0 hg.1 hW₀ (castColumn e q)
      ((mem_candidates_castColumn e _ _ q).2 hc)
  generalize stackCands V.prog s t.o.rate W = L at hk hnone
  obtain ⟨q, hq, -⟩ := exists_of_mem_candKeys hk
  exact hnone q hq

/-- A group's events after its boundary are samples or openings. -/
theorem samples_of_groupEnd {P : VerifierProgram Bool} {h₁ h₂ : List Ev} (hg : GroupEnd P h₁ h₂)
    (hno : ¬ OpensColumns h₁ h₂) : ∀ e ∈ h₂.drop h₁.length, ∃ c, e = Ev.sample c := by
  obtain ⟨⟨u, rfl⟩, hnb, -⟩ := hg
  intro e he
  rw [List.drop_left] at he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hb := hnb (h₁.length + i + 1) (by omega) (by simp; omega)
  rw [show h₁.length + i + 1 = (h₁ ++ u.take i).length + 1 by simp; omega,
    show h₁ ++ u = (h₁ ++ u.take i) ++ (u[i] :: u.drop (i + 1)) by simp,
    List.take_length_add_append, List.take_one, List.head?_cons, Option.toList_some] at hb
  cases hc : u[i] with
  | sample c => exact ⟨c, rfl⟩
  | query rows => exact absurd ⟨rows, by rw [List.drop_left, ← hc]; exact List.getElem_mem hi⟩ hno
  | read x => rw [hc] at hb; exact absurd (boundary_append_read _ _) hb
  | grind b => rw [hc] at hb; exact absurd (boundary_append_grind _ _) hb
  | commit ht w W => rw [hc] at hb; exact absurd (boundary_append_commit _ _ _ _) hb

/-- **A bad group of a reading of the opened columns is a bad group at any segment functions**:
the reading has no key, so its doom at the segment functions `σ` is its doom at Keccak's segments,
which is the certificate's on its reachable prefixes. -/
theorem badChallengesAt_of_keep {H : List Ev} (t : Trace (seededSecondDigest prog input) H)
    (hsep : ThresholdsSeparate) (hr : (programOf₂ prog input).Reachable H)
    (keep : ℕ → ℕ → Prop) (hk0 : keep 0 = keepOpened _ t 0) (N : ℕ) {h₁ h₂ : List Ev}
    (hpre : h₂ <+: H) (hg : GroupEnd (programOf₂ prog input) h₁ h₂)
    (hbad : BadChallengesIn (seededSecondDigest prog input) (readKeep keep (H.take N)) h₁ h₂)
    (σ : Segments) : BadChallenges (seededAt₂ σ prog input) h₁ h₂ := by
  obtain ⟨h12, hno, h₀, hf, hr₀, hpρ, hD, hnD⟩ := hbad
  have hs : Density.SameH h₁ h₀ := Density.sameH_of_readsFewer hf
  have hr₂ : (programOf₂ prog input).Reachable (h₀ ++ h₂.drop h₁.length) := by
    refine Density.reachable_append_samples hs hr₀ _ (samples_of_groupEnd hg hno) ?_
    obtain ⟨u, rfl⟩ := h12
    rw [List.drop_left]
    exact reachable_of_prefix hr hpre
  have hk₀ : ∀ k, k ∉ segmentKeys prog h₀ := segmentKeys_keep rfl t hsep keep hk0 N
    ((List.prefix_append _ _).trans hpρ)
  have hk₁ : ∀ k, k ∉ segmentKeys prog (h₀ ++ h₂.drop h₁.length) :=
    segmentKeys_keep rfl t hsep keep hk0 N hpρ
  refine ⟨h12, hno, h₀, hf, hr₀, ?_, ?_⟩
  · show doomAt₂ σ prog input h₀ = true
    rw [doomAt₂_congr prog input h₀ (σ' := deployedSegments) fun k hk ↦ absurd hk (hk₀ k)]
    exact (leanVmDoomDecides₂ prog input h₀ hr₀).2 hD
  · show ¬ doomAt₂ σ prog input _ = true
    rw [doomAt₂_congr prog input _ (σ' := deployedSegments) fun k hk ↦ absurd hk (hk₁ k)]
    exact fun h ↦ hnD ((leanVmDoomDecides₂ prog input _ hr₂).1 h)

/-! ## The proof game's events on a larger list -/

variable (prog input) in
/-- **The proof game's events on a larger list without a collision are a group with a bad end at
the pair**: for lists `L ⊆ L'`, no collision among the inputs of `L'`, an accepted proof through
`L`, and a bad group at the pair's halves or an unsupported member or residual passing the query
group of a completely listed level on `L`, a group of the history read on `L'` has a bad end at
the pair. -/
theorem proofEnd₂_of_event (T : PermutationPair) {hash : Bytes → Option Digest}
    {perm : KeccakState → Option KeccakState} {L L' : List Bytes} {π : Proof} (hL : L ⊆ L')
    (hcol : ¬ Collision prog hash L')
    (hl : Accepted (seededSecondDigest prog input) (listedTable prog hash L) perm π)
    (hev : BadGroup (seededAt₂ (pairSegments T) prog input) hash perm L π ∨
      QueryPassComplete (seededSecondDigest prog input) hash perm L π) :
    ∃ h₁ h₂, h₂ <+: listedHistory (seededSecondDigest prog input) hash perm L' π ∧
      Boundary h₁ ∧ GroupEnd (programOf₂ prog input) h₁ h₂ ∧ proofEnd₂ prog input T h₁ h₂ := by
  set V := seededSecondDigest prog input
  rcases hev with ⟨-, h₁, h₂, hp, hb, hge, hbad⟩ | ⟨i, hQ, hW⟩
  · obtain ⟨h₁', h₂', hp', -, -, -, hb', hge', -, hbad'⟩ :=
      badGroup_larger (seededAt₂ (pairSegments T) prog input) hash perm L L' π h₁ h₂ hL hcol hp hb
        hge hbad
    exact ⟨h₁', h₂', hp', hb', hge', .inl hbad'⟩
  have hl' := Recursion.Rom.accepted_mono (listedTable_mono V.prog hL) (fun _ _ h ↦ h) hl
  have hinj' := answersInj_of_not_collision hcol
  have hafter' : V.program.after (listedHistory V hash perm L' π) = some (.ret true) :=
    (after_extractedHistory _ _ hl').1
  have hr' := reachable_listedHistory V (perm := perm) hinj' π
  -- a bad group of a reading of the opened columns is a bad group at the pair
  have hconv : ∀ t : Trace V (listedHistory V hash perm L' π), ¬ NoBadOpened V t →
      ∃ h₁ h₂, h₂ <+: listedHistory V hash perm L' π ∧ Boundary h₁ ∧
        GroupEnd (programOf₂ prog input) h₁ h₂ ∧ proofEnd₂ prog input T h₁ h₂ := by
    intro t ht
    simp only [NoBadOpened, not_forall] at ht
    obtain ⟨keep, N, hk0, hex⟩ := ht
    obtain ⟨h₁, h₂, hp, hb, hge, hbad⟩ := not_not.mp hex
    exact ⟨h₁, h₂, hp, hb, hge, .inl (badChallengesAt_of_keep t thresholdsSeparate hr' keep hk0 N
      hp hge hbad (pairSegments T))⟩
  obtain ⟨-, hQ' | ⟨t, ht⟩⟩ := queryPass_larger V hL hcol hl hQ hW
  · by_cases hall : ∀ t : Trace V (listedHistory V hash perm L' π), NoBadOpened V t
    · obtain ⟨h₁, h₂, hp, hb, hge, hq⟩ := queryPassEnd_of_queryPass V hl' hcol hQ' hall
      exact ⟨h₁, h₂, hp, hb, hge, .inr hq⟩
    · push Not at hall
      obtain ⟨t, ht⟩ := hall
      exact hconv t ht
  · exact hconv t ht

variable (prog) in
/-- **The proof game's events at two halves as a group test** of the split experiment, for every
public input of two digests: at most `2^37` half queries per group, escapes at most `2^-128`. -/
noncomputable def proofTest₂ :
    ∀ input, GroupTest (programOf₂ prog input) (2 ^ 37) ((2 : ℝ≥0∞)⁻¹ ^ 128) :=
  fun input ↦ {
    D := proofTestD prog input
    keys := splitKeys prog
    card_keys := fun h _ _ ↦ splitKeys_card_le prog h
    reads := fun _ _ hb T T' hT _ hp hn ↦ proofTestD_reads hb T T' hT hp hn
    sparse := fun T _ _ hr hb ha _ ↦ proofTestD_sparse T hr hb ha }

end
end Recursion.Seg
