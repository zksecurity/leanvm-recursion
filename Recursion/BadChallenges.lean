/-
  Recursion.BadChallenges

  An escape on a smaller list at a group without openings is a bad challenge of the transcript
  read on a larger, collision-free list.
-/

module

public import RecursionStatement.BadChallenges
public import Recursion.Escape
public import Recursion.Core
public import Recursion.Rom.Mono

/-!
# Escapes on a smaller list

With more hash answers a compiled run makes the same moves, and with injective answers every word
it extracts lists at least the columns of the word extracted with fewer answers, each with the same
leaf (`extract_listsFewer`). So the run read on `L` reads fewer columns than the run read on
`L' ⊇ L` (`listedHistory_readsFewer`), when `L'` has no collision. The program's position, the
boundaries and the openings do not depend on the words (`after_eq_of_readsFewer`,
`boundary_iff_of_readsFewer`), and a group without a prover move has the same events in both
readings (`eq_of_readsFewer_noCommit`).

**`leavesDoom_badChallenges`**: an escape on `L` at a group without openings is, read on `L'`, a
group at a reachable boundary among the bad challenges on it, the reading on `L` the witness.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom

@[expose] public section

/-! ## Readings -/

theorem evListsFewer_refl (e : Ev) : EvListsFewer e e := .inl rfl

theorem readsFewer_refl (h : List Ev) : ReadsFewer h h :=
  List.forall₂_same.mpr fun e _ ↦ evListsFewer_refl e

theorem ReadsFewer.append {h₀ h t₀ t : List Ev} (hh : ReadsFewer h₀ h) (ht : ReadsFewer t₀ t) :
    ReadsFewer (h₀ ++ t₀) (h ++ t) :=
  List.rel_append hh ht

theorem ReadsFewer.snoc {h₀ h : List Ev} (hh : ReadsFewer h₀ h) (e : Ev) :
    ReadsFewer (h₀ ++ [e]) (h ++ [e]) :=
  hh.append (List.Forall₂.cons (evListsFewer_refl e) .nil)

theorem ReadsFewer.length_eq {h₀ h : List Ev} (hh : ReadsFewer h₀ h) : h₀.length = h.length :=
  List.Forall₂.length_eq hh

theorem ReadsFewer.take {h₀ h : List Ev} (hh : ReadsFewer h₀ h) (n : ℕ) :
    ReadsFewer (h₀.take n) (h.take n) :=
  List.forall₂_take n hh

theorem ReadsFewer.drop {h₀ h : List Ev} (hh : ReadsFewer h₀ h) (n : ℕ) :
    ReadsFewer (h₀.drop n) (h.drop n) :=
  List.forall₂_drop n hh

/-- One event past histories whose programs agree: the programs agree. -/
theorem after_cons_eq {α : Type} (p : VerifierProgram α) {e₀ e : Ev} (he : EvListsFewer e₀ e)
    {l₀ l : List Ev} (hl : ∀ q : VerifierProgram α, q.after l₀ = q.after l) :
    p.after (e₀ :: l₀) = p.after (e :: l) := by
  rcases he with rfl | ⟨ht, w, W, W', rfl, rfl, -⟩ <;> cases p <;> (try cases e₀) <;>
    simp only [VerifierProgram.after, hl]

/-- The program after a history does not depend on its words. -/
theorem after_eq_of_readsFewer {α : Type} {h₀ h : List Ev} (hh : ReadsFewer h₀ h) :
    ∀ p : VerifierProgram α, p.after h₀ = p.after h := by
  induction hh with
  | nil => exact fun _ ↦ rfl
  | cons he _ ih => exact fun p ↦ after_cons_eq p he ih

/-- Two events that list fewer columns one than the other end a history alike. -/
theorem boundary_snoc_iff {h₀ h : List Ev} {e₀ e : Ev} (he : EvListsFewer e₀ e) :
    Boundary (h₀ ++ [e₀]) ↔ Boundary (h ++ [e]) := by
  rcases he with rfl | ⟨ht, w, W, W', rfl, rfl, -⟩
  · cases e₀ with
    | read x => exact iff_of_true (boundary_append_read _ _) (boundary_append_read _ _)
    | grind b => exact iff_of_true (boundary_append_grind _ _) (boundary_append_grind _ _)
    | commit ht w W =>
      exact iff_of_true (boundary_append_commit _ _ _ _) (boundary_append_commit _ _ _ _)
    | sample c =>
      exact iff_of_false (not_boundary_append_sample _ _) (not_boundary_append_sample _ _)
    | query rows =>
      exact iff_of_false (not_boundary_append_query _ _) (not_boundary_append_query _ _)
  · exact iff_of_true (boundary_append_commit _ _ _ _) (boundary_append_commit _ _ _ _)

/-- Boundaries do not depend on the words. -/
theorem boundary_iff_of_readsFewer {h₀ h : List Ev} (hh : ReadsFewer h₀ h) :
    Boundary h₀ ↔ Boundary h := by
  rcases List.eq_nil_or_concat h₀ with rfl | ⟨l₀, e₀, rfl⟩
  · rw [List.forall₂_nil_left_iff.mp hh]
  · rw [List.concat_eq_append] at hh ⊢
    have hlen := hh.length_eq
    simp only [List.length_append, List.length_singleton] at hlen
    have hsplit : h = h.take l₀.length ++ h.drop l₀.length := (List.take_append_drop _ _).symm
    have hd := hh.drop l₀.length
    rw [List.drop_left] at hd
    rcases hdh : h.drop l₀.length with _ | ⟨e, t⟩
    · rw [hdh] at hd
      cases hd
    · rw [hdh] at hd
      obtain ⟨he, ht⟩ := List.forall₂_cons.mp hd
      rw [List.forall₂_nil_left_iff.mp ht] at hdh
      rw [hsplit, hdh]
      exact boundary_snoc_iff he

/-- An opening of a history that reads more columns is an opening of the history that reads
fewer. -/
theorem query_mem_of_readsFewer {h₀ h : List Ev} (hh : ReadsFewer h₀ h) {rows : List (List K)}
    (hq : Ev.query rows ∈ h) : Ev.query rows ∈ h₀ := by
  induction hh with
  | nil => exact hq
  | cons he _ ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · rcases he with rfl | ⟨ht, w, W, W', -, he, -⟩
      · exact List.mem_cons_self
      · cases he
    · exact List.mem_cons_of_mem _ (ih hq)

/-- Histories without commitments that list fewer columns one than the other are equal. -/
theorem eq_of_readsFewer_noCommit {h₀ h : List Ev} (hh : ReadsFewer h₀ h)
    (hc : ∀ e ∈ h₀, ∀ ht w W, e ≠ Ev.commit ht w W) : h₀ = h := by
  induction hh with
  | nil => rfl
  | cons he _ ih =>
    rcases he with rfl | ⟨ht, w, W, W', rfl, -, -⟩
    · rw [ih fun e he ↦ hc e (List.mem_cons_of_mem _ he)]
    · exact absurd rfl (hc _ List.mem_cons_self ht w W)

/-! ## Extraction with more answers -/

variable {H H' : Bytes → Option Digest} {F : KeccakState → Option KeccakState}

/-- **With more, injective, answers a root's word lists more columns**, each with the same
leaf. -/
theorem extract_listsFewer (hH : ∀ x v, H x = some v → H' x = some v) (hinj : AnswersInj H')
    (r : Digest) (ht w : ℕ) : ListsFewer (extract H r ht w) (extract H' r ht w) := by
  intro p
  unfold extract pickLeaf
  by_cases hex : ∃ o, openOneWithHash (m := Option) H r ht w p o = some true
  · have hex' : ∃ o, openOneWithHash (m := Option) H' r ht w p o = some true :=
      ⟨_, openOne_mono hH (Classical.choose_spec hex)⟩
    right
    rw [dite_eq_left hex, dite_eq_left hex']
    exact leaf_eq_of_openOne hinj (openOne_mono hH (Classical.choose_spec hex))
      (Classical.choose_spec hex')
  · left
    rw [dite_eq_right hex]

/-- **With more, injective, answers a compiled run makes the same moves**, and its history reads
at least the columns. -/
theorem xrun_readsFewer (hH : ∀ x v, H x = some v → H' x = some v) (hinj : AnswersInj H')
    {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) {h₀ h : List Ev} {a : α}
      {s' : VerifierProgramState} {hist₀ : List Ev},
      xrun H F p s h₀ = some (a, s', hist₀) → ReadsFewer h₀ h →
        ∃ hist, xrun H' F p s h = some (a, s', hist) ∧ ReadsFewer hist₀ hist
  | .ret a, s, h₀, h, _, _, _, hx, hh => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨h, rfl, hh⟩
  | .fail, s, h₀, h, _, _, _, hx, _ => by simp [xrun] at hx
  | .read k, s, h₀, h, _, _, _, hx, hh => by
    simp only [xrun] at hx ⊢
    split at hx
    · simp at hx
    · simp only [Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨sp, hsp, hx⟩ := hx
      obtain ⟨hist, hr, hf⟩ := xrun_readsFewer hH hinj _ _ hx (hh.snoc _)
      exact ⟨hist, ⟨sp, hsp, hr⟩, hf⟩
  | .sample k, s, h₀, h, _, _, _, hx, hh => by
    simp only [xrun, Option.bind_eq_some_iff] at hx ⊢
    obtain ⟨q, hq, hx⟩ := hx
    obtain ⟨hist, hr, hf⟩ := xrun_readsFewer hH hinj _ _ hx (hh.snoc _)
    exact ⟨hist, ⟨q, hq, hr⟩, hf⟩
  | .grind bits k, s, h₀, h, _, _, _, hx, hh => by
    simp only [xrun] at hx ⊢
    split at hx
    · simp at hx
    · simp only [Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨sp, hsp, q, hq, hx⟩ := hx
      split at hx
      · rename_i hp
        obtain ⟨hist, hr, hf⟩ := xrun_readsFewer hH hinj _ _ hx (hh.snoc _)
        refine ⟨hist, ⟨sp, hsp, q, hq, ?_⟩, hf⟩
        simp only [hp, ↓reduceIte]
        exact hr
      · simp at hx
  | .commit height width k, s, h₀, h, _, _, _, hx, hh => by
    simp only [xrun] at hx ⊢
    split at hx
    · simp only [Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨sp0, h0, sp1, h1, hx⟩ := hx
      split at hx
      · rename_i root _
        have hc : ReadsFewer (h₀ ++ [Ev.commit height width (extract H root height width)])
            (h ++ [Ev.commit height width (extract H' root height width)]) :=
          hh.append (List.Forall₂.cons (.inr ⟨_, _, _, _, rfl, rfl,
            extract_listsFewer hH hinj root height width⟩) .nil)
        obtain ⟨hist, hr, hf⟩ := xrun_readsFewer hH hinj _ _ hx hc
        exact ⟨hist, ⟨sp0, h0, sp1, h1, hr⟩, hf⟩
      · simp at hx
    · simp at hx
  | .query i ps k, s, h₀, h, _, _, _, hx, hh => by
    simp only [xrun] at hx ⊢
    split at hx
    · next root ht w phase rest hroot _ =>
      split at hx
      · next rows ho =>
        obtain ⟨hist, hr, hf⟩ := xrun_readsFewer hH hinj _ _ hx (hh.snoc _)
        refine ⟨hist, ?_, hf⟩
        simp only [Recursion.Rom.openPhase_moves (fun _ _ h ↦ openOne_mono hH h) _ _ ho]
        exact hr
      · simp at hx
    · simp at hx

/-! ## The listed histories -/

variable (prog : LeanIsaProgram) (input : PublicInput) {hash : Bytes → Option Digest}
  {perm : KeccakState → Option KeccakState}

theorem listedTable_mono {L L' : List Bytes} (hL : L ⊆ L') :
    ∀ x v, listedTable prog hash L x = some v → listedTable prog hash L' x = some v := by
  intro x v hx
  obtain ⟨hxL, hx⟩ := listedAnswers_eq_some.mp hx
  refine listedAnswers_eq_some.mpr ⟨?_, hx⟩
  rcases List.mem_cons.mp hxL with rfl | hxL
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hL hxL)

/-- A history read on a list without a collision is an interactive run. -/
theorem reachable_listedHistory {L : List Bytes} (hinj : AnswersInj (listedTable prog hash L))
    (π : Proof) : (programOf prog input).Reachable (listedHistory (seededLeanVm prog input) hash perm L π) := by
  unfold listedHistory extractedHistory extractedFrom
  split
  · split
    · rename_i hx
      exact reachable_xrun hinj _ _ [] hx (by simp [RootsInv, commits]) .nil
        (by simp [VerifierProgram.after])
    · exact .nil
  · exact .nil

/-- **The history read on `L` reads fewer columns than the one read on `L' ⊇ L`**, when `L'` has
no collision, unless the run on `L` stops. -/
theorem listedHistory_readsFewer {L L' : List Bytes} (hL : L ⊆ L')
    (hinj : AnswersInj (listedTable prog hash L')) (π : Proof) :
    listedHistory (seededLeanVm prog input) hash perm L π = [] ∨
      ReadsFewer (listedHistory (seededLeanVm prog input) hash perm L π)
        (listedHistory (seededLeanVm prog input) hash perm L' π) := by
  unfold listedHistory extractedHistory extractedFrom
  split
  · rename_i seed hseed
    rw [Recursion.Rom.seedRun_mono (listedTable_mono prog hL) (fun _ _ h ↦ h) hseed]
    split
    · rename_i hx
      obtain ⟨hist, hr, hf⟩ := xrun_readsFewer (listedTable_mono prog hL) hinj _ _ hx
        (readsFewer_refl [])
      simp only [hr]
      exact .inr hf
    · exact .inl rfl
  · exact .inl rfl

/-! ## The escape -/

/-- **An escape on a smaller list is a bad challenge of the larger one.** -/
theorem leavesDoom_badChallenges : EscapeInBadChallenges (seededLeanVm prog input) := by
  intro hash perm L L' π h h_e hL hcol hesc hopen
  obtain ⟨hpre, hb, ⟨hh, hnb, p, hpa, hmove⟩, hD, hD'⟩ := hesc
  have hinj' : AnswersInj (listedTable prog hash L') := by
    by_contra hn
    exact hcol (collision_of_not_answersInj hn)
  have hinj : AnswersInj (listedTable prog hash L) := fun x y v hx hy ↦
    hinj' x y v (listedTable_mono prog hL x v hx) (listedTable_mono prog hL y v hy)
  set hist := listedHistory (seededLeanVm prog input) hash perm L π
  set hist' := listedHistory (seededLeanVm prog input) hash perm L' π
  have hne : hist ≠ [] := by
    intro h0
    rw [h0, List.prefix_nil] at hpre
    subst hpre
    rw [List.prefix_nil] at hh
    subst hh
    exact hD' hD
  have hf : ReadsFewer hist hist' :=
    (listedHistory_readsFewer prog input hL hinj' π).resolve_left hne
  have hlen := hf.length_eq
  have hhe : h_e = hist.take h_e.length := (List.prefix_iff_eq_take.mp hpre)
  have hhh : h = h_e.take h.length := List.prefix_iff_eq_take.mp hh
  have hle : h.length ≤ h_e.length := hh.length_le
  have hle' : h_e.length ≤ hist.length := hpre.length_le
  -- The two readings of the group.
  have hfe : ReadsFewer h_e (hist'.take h_e.length) := by
    have := hf.take h_e.length
    rwa [← hhe] at this
  have hf0 : ReadsFewer h (hist'.take h.length) := by
    have := hfe.take h.length
    rwa [← hhh, List.take_take, min_eq_left hle] at this
  have hlen0 : (hist'.take h.length).length = h.length := by
    rw [List.length_take]; omega
  have hpre0 : hist'.take h.length <+: hist'.take h_e.length := by
    rw [List.prefix_iff_eq_take, hlen0, List.take_take, min_eq_left hle]
  -- The group has no commitment, so both readings have the same events after the boundary.
  have hnc : ∀ e ∈ h_e.drop h.length, ∀ ht w W, e ≠ Ev.commit ht w W := by
    intro e he ht w W rfl
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
    rw [List.getElem_drop] at hie
    have hi' : h.length + i < h_e.length := by rw [List.length_drop] at hi; omega
    have hbnd := hnb (h.length + i + 1) (by omega) (by omega)
    apply hbnd
    rw [List.take_add_one, List.getElem?_eq_getElem hi', hie]
    exact boundary_append_commit _ _ _ _
  have hdrop : (hist'.take h_e.length).drop (hist'.take h.length).length =
      h_e.drop h.length := by
    rw [hlen0]
    exact (eq_of_readsFewer_noCommit (hfe.drop h.length) hnc).symm
  have hreach' : (programOf prog input).Reachable (hist'.take h_e.length) :=
    reachable_of_prefix (reachable_listedHistory prog input hinj' π) (List.take_prefix _ _)
  refine ⟨hist'.take h.length, hist'.take h_e.length, List.take_prefix _ _, hfe, hlen0, hpre0,
    (boundary_iff_of_readsFewer hf0).mp hb, ⟨hpre0, ?_, p, ?_, hmove⟩, hreach', hpre0, ?_,
    h, hf0, reachable_of_prefix (reachable_listedHistory prog input hinj π)
      (hh.trans hpre), hD, ?_⟩
  · intro n hn1 hn2
    rw [hlen0] at hn1
    rw [List.length_take, min_eq_left (by omega)] at hn2
    have := hfe.take n
    rw [← boundary_iff_of_readsFewer this]
    exact hnb n hn1 hn2
  · rw [← after_eq_of_readsFewer hfe]
    exact hpa
  · rintro ⟨rows, hq⟩
    rw [hdrop] at hq
    exact hopen ⟨rows, hq⟩
  · rw [hdrop, List.prefix_iff_eq_append.mp hh]
    exact hD'

end
end Recursion
