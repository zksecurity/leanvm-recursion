/-
  Recursion.Seg.Keys

  The keys of a history: at most `2^37`, and unchanged along a group.
-/

module

public import RecursionStatement.Seg.Keys
public import Recursion.Seg.Support
public import LeanVM.Guest.B1.VerifySub.Segments
public import LeanVM.Protocol.Compile.Rom.Decode

/-!
# The keys of a history

* `segmentKeys_card_le`: at most `2^37` keys. The announced sizes are admissible
  (`Sound.good_of_readSizes`), so the stack's word has at most `2^12` candidates
  (`Sound.candidates_bound`), each with `2 · 2^τ_KECCAK` keys, and the `KECCAK` region of
  `2^(τ_KECCAK + 6)` cells fits in the stack of at most `2^30` (`tau_le`).
* `segmentKeys_of_noBnd`: a continuation without a boundary adds no read and no commitment, so
  the announced sizes (`announcedOf_append`, from `readOnly_readSizes`: the announced sizes are
  read without a challenge) and the first word are those of the boundary, and so are the keys.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom (bindB sizesOf stackCands candList whirTail noneB)

@[expose] public section

/-! ## Reads only -/

/-- A program that only reads returns along reads only. -/
theorem reads_of_after_ret {α : Type} :
    ∀ (p : VerifierProgram α) (l : List Ev) {a : α}, Guest.B1.VerifySub.ReadOnlyA p →
      p.after l = some (.ret a) → ∀ e ∈ l, ∃ x, e = .read x
  | _, [], _, _, _ => by simp
  | .read k, .read x :: es, _, hp, h => by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨x, rfl⟩
    · exact reads_of_after_ret (k x) es (hp x) h e he
  | .ret _, _ :: _, _, _, h => by simp [VerifierProgram.after] at h
  | .fail, _ :: _, _, _, h => by simp [VerifierProgram.after] at h
  | .read _, .sample _ :: _, _, _, h => by simp [VerifierProgram.after] at h
  | .read _, .grind _ :: _, _, _, h => by simp [VerifierProgram.after] at h
  | .read _, .commit _ _ _ :: _, _, _, h => by simp [VerifierProgram.after] at h
  | .read _, .query _ :: _, _, _, h => by simp [VerifierProgram.after] at h
  | .sample _, _ :: _, _, hp, _ => hp.elim
  | .grind _ _, _ :: _, _, hp, _ => hp.elim
  | .commit _ _ _, _ :: _, _, hp, _ => hp.elim
  | .query _ _ _, _ :: _, _, hp, _ => hp.elim

variable (prog : LeanIsaProgram)

/-- **A continuation without reads keeps the announced sizes.** -/
theorem announcedOf_append {h g : List Ev} (hg : ∀ e ∈ g, ∀ x, e ≠ .read x) :
    announcedOf prog (h ++ g) = announcedOf prog h := by
  unfold announcedOf
  rcases hs : (readAnnouncedSizes (bytecodeWords prog)).retSplit h with _ | ⟨a, l₁, l₂⟩
  · rcases hs' : (readAnnouncedSizes (bytecodeWords prog)).retSplit (h ++ g) with _ | ⟨a, l₁, l₂⟩
    · rfl
    · exfalso
      obtain ⟨he, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs'
      have hr := reads_of_after_ret _ _ ((Guest.B1.VerifySub.readOnly_iff _).1
        (Guest.B1.VerifySub.readOnly_readSizes (bytecodeWords prog))) ha
      rcases List.append_eq_append_iff.1 he with ⟨a', rfl, rfl⟩ | ⟨c', rfl, -⟩
      · rcases a' with _ | ⟨e, a'⟩
        · have h' := VerifierProgram.retSplit_of_after _ h [] (by simpa using ha)
          rw [List.append_nil] at h'
          rw [h'] at hs
          exact absurd hs (by simp)
        · obtain ⟨x, rfl⟩ := hr e (by simp)
          exact hg _ (by simp) x rfl
      · rw [VerifierProgram.retSplit_of_after _ l₁ c' ha] at hs
        exact absurd hs (by simp)
  · rw [VerifierProgram.retSplit_append g hs]
    rfl

theorem commits_eq_nil {g : List Ev} (hg : ∀ e ∈ g, ∀ ht w W, e ≠ .commit ht w W) :
    commits g = [] := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    cases e
    case commit ht w W => exact absurd rfl (hg _ (by simp) ht w W)
    all_goals exact ih fun e he ↦ hg e (List.mem_cons_of_mem _ he)

/-- **A continuation without commitments keeps the first word.** -/
theorem firstWord_append_of {h g : List Ev} (hg : ∀ e ∈ g, ∀ ht w W, e ≠ .commit ht w W) :
    firstWord (h ++ g) = firstWord h := by
  unfold firstWord
  rw [commits_append_hist, commits_eq_nil hg, List.append_nil]

/-- The events after a history along its group are neither reads nor commitments. -/
theorem events_of_noBnd {h g : List Ev} (hn : NoBnd h (h ++ g)) :
    ∀ e ∈ g, (∀ x, e ≠ .read x) ∧ ∀ ht w W, e ≠ .commit ht w W := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hb := hn (h.length + i + 1) (by omega) (by simp; omega)
  have ht : (h ++ g).take (h.length + i + 1) = (h ++ g).take (h.length + i) ++ [g[i]] := by
    rw [List.take_add_one, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi]
    rfl
  rw [ht] at hb
  refine ⟨fun x hx ↦ hb (hx ▸ boundary_append_read _ x), fun ht w W hc ↦
    hb (hc ▸ boundary_append_commit _ ht w W)⟩

/-- **The keys of a history are those of its boundary along the group.** -/
theorem segmentKeys_of_noBnd {h h' : List Ev} (hp : h <+: h') (hn : NoBnd h h') :
    segmentKeys prog h' = segmentKeys prog h := by
  obtain ⟨g, rfl⟩ := hp
  have he := events_of_noBnd hn
  unfold segmentKeys
  rw [announcedOf_append prog fun e hm ↦ (he e hm).1, firstWord_append_of fun e hm ↦ (he e hm).2]

/-! ## The number of keys -/

theorem tau_le {s : Sizes} {ρ : ℕ} (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) :
    s.τ 5 ≤ 24 := by
  have h1 := (blocks prog s).offset_add_pow_le_total (keccakBlock prog s)
  rw [size_keccakBlock] at h1
  have h2 := blocks_fits prog s
  have h3 : leanIsaμ prog s ≤ 30 := by
    rw [← stackLog_verifierLayout]
    exact (Doom.admissible_bounds hw).1.2
  have h4 : 2 ^ (s.τ 5 + 6) ≤ 2 ^ 30 :=
    le_trans (by omega) (h2.trans (Nat.pow_le_pow_right (by norm_num) h3))
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h4
  omega

theorem rowKeys_card_le (s : Sizes) (q : Column (verifierLayout prog s).stackLog) :
    (rowKeys prog s q).card ≤ 2 * 2 ^ s.τ 5 := by
  unfold rowKeys
  refine (Finset.card_biUnion_le).trans ?_
  have : ∀ m : Fin 2, ((Finset.range (2 ^ s.τ 5)).image fun x ↦
      (m, inState (s.τ 5) (qkOf (verifierLayout prog s) q) m.val x)).card ≤ 2 ^ s.τ 5 :=
    fun m ↦ Finset.card_image_le.trans (by simp)
  calc ∑ m : Fin 2, _ ≤ ∑ _m : Fin 2, 2 ^ s.τ 5 := Finset.sum_le_sum fun m _ ↦ this m
    _ = 2 * 2 ^ s.τ 5 := by simp

theorem candKeys_eq (s : Sizes) [DecidableEq (Column (verifierLayout prog s).stackLog)]
    (L : List (Column (verifierLayout prog s).stackLog)) :
    candKeys prog s L = L.toFinset.biUnion (rowKeys prog s) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    unfold candKeys at ih ⊢
    rw [List.foldr_cons, ih, List.toFinset_cons, Finset.biUnion_insert]

/-- **At most `2^37` keys at every history.** -/
theorem segmentKeys_card_le (h : List Ev) : (segmentKeys prog h).card ≤ 2 ^ 37 := by
  classical
  unfold segmentKeys
  rcases ha : announcedOf prog h with _ | a
  · exact Nat.zero_le _
  rcases hs : sizesOf a.1 with _ | s
  · simp only [Option.bind_some, hs, Option.bind_none, Option.getD_none, Finset.card_empty,
      Nat.zero_le]
  rcases hW : firstWord h with _ | W
  · simp only [Option.bind_some, hs, Option.map_none, Option.getD_none, Finset.card_empty,
      Nat.zero_le]
  simp only [Option.bind_some, hs, Option.map_some, Option.getD_some]
  obtain ⟨⟨a', l₁, l₂⟩, hr, ha'⟩ := Option.map_eq_some_iff.1 ha
  replace hr : (readAnnouncedSizes (bytecodeWords prog)).retSplit h = some (a, l₁, l₂) := by
    rw [hr, show a' = a from ha']
  obtain ⟨-, hret⟩ := VerifierProgram.retSplit_eq_some_iff.1 hr
  obtain ⟨s', hg⟩ := Sound.good_of_readSizes prog hret
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans (Doom.sizesOf_good hg))
  have hw : Whir.Admissible (verifierLayout prog s).stackLog a.2 := hg.1 ▸ hg.2.2.1
  have hτ := tau_le prog hw
  obtain ⟨hfin, hcard⟩ := Sound.candidates_bound hw W
  have hL : (stackCands prog s a.2 W).toFinset.card ≤ 2 ^ 12 := by
    rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard (fun q hq ↦ ?_) hfin) hcard
    exact (Doom.mem_candList_thrOf hw W q).1 (List.mem_toFinset.1 hq)
  rw [candKeys_eq]
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ q ∈ (stackCands prog s a.2 W).toFinset, (rowKeys prog s q).card
      ≤ ∑ _q ∈ (stackCands prog s a.2 W).toFinset, 2 * 2 ^ 24 :=
        Finset.sum_le_sum fun q _ ↦ (rowKeys_card_le prog s q).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hτ))
    _ = (stackCands prog s a.2 W).toFinset.card * (2 * 2 ^ 24) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ 12 * (2 * 2 ^ 24) := Nat.mul_le_mul_right _ hL
    _ = 2 ^ 37 := by norm_num

end
end Recursion.Seg
