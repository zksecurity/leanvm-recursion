/-
  Recursion.Extractor.Larger

  Readings compose (lemma T), and a group whose challenges are bad on the history read on a list is
  such a group on every larger list without a collision.
-/

module

public import RecursionStatement.Erasure
public import Recursion.BadChallenges

/-!
# The bad sets on a larger list

**Lemma T** (`readsFewer_trans`): a reading of a reading of `h` is a reading of `h`. Commitment by
commitment, a column of the first word is empty or holds the second's leaf, and a column of the
second is empty or holds the third's.

**R on a larger list** (`badGroup_larger`, the statement `BadGroupOnLargerList`): for lists
`L ⊆ L'` without a collision among the inputs of `L'`, the history read on `L` reads fewer columns
than the history read on `L'` (`listedHistory_readsFewer`). A group with challenges bad on its
boundary `h` read on `L` has, by definition, a reachable reading of `h` that the challenges take
out of doom; by lemma T it is a reading of the boundary read on `L'`, and the group's events, which
contain no commitment, are the same on both (`eq_of_readsFewer_noCommit`). This is the
repository's `leavesDoom_badChallenges` with a reading as the witness.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom

@[expose] public section

/-! ## Lemma T -/

theorem listsFewer_trans {W₀ W₁ W₂ : Word} (h₁ : ListsFewer W₀ W₁) (h₂ : ListsFewer W₁ W₂) :
    ListsFewer W₀ W₂ := by
  intro p
  rcases h₁ p with h | h
  · exact .inl h
  · rcases h₂ p with h' | h'
    · exact .inl (h.trans h')
    · exact .inr (h.trans h')

theorem evListsFewer_trans {e₀ e₁ e₂ : Ev} (h₁ : EvListsFewer e₀ e₁) (h₂ : EvListsFewer e₁ e₂) :
    EvListsFewer e₀ e₂ := by
  rcases h₁ with rfl | ⟨ht, w, W, W', rfl, rfl, hW⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨ht', w', V, V', he, rfl, hV⟩
    · exact .inr ⟨ht, w, W, W', rfl, rfl, hW⟩
    · simp only [Ev.commit.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact .inr ⟨ht, w, W, V', rfl, rfl, listsFewer_trans hW hV⟩

/-- **Lemma T: readings compose.** -/
theorem readsFewer_trans {h₀ h₁ h₂ : List Ev} (h01 : ReadsFewer h₀ h₁) (h12 : ReadsFewer h₁ h₂) :
    ReadsFewer h₀ h₂ := by
  induction h01 generalizing h₂ with
  | nil => exact h12
  | cons he _ ih =>
    cases h12 with
    | cons he' ht' => exact List.Forall₂.cons (evListsFewer_trans he he') (ih ht')

/-! ## R on a larger list -/

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **R on a larger list.** -/
theorem badGroup_larger : BadGroupOnLargerList (seededLeanVm prog input) := by
  intro hash perm L L' π h h_e hL hcol hpre hb hg hbad
  obtain ⟨hh, hopen, h₀, hf₀, hr₀, hD, hD'⟩ := hbad
  have hinj' : AnswersInj (listedTable prog hash L') := by
    by_contra hn
    exact hcol (collision_of_not_answersInj hn)
  set hist := listedHistory (seededLeanVm prog input) hash perm L π
  set hist' := listedHistory (seededLeanVm prog input) hash perm L' π
  have hne : hist ≠ [] := by
    intro h0
    rw [h0, List.prefix_nil] at hpre
    subst hpre
    rw [List.prefix_nil] at hh
    subst hh
    rw [List.forall₂_nil_right_iff.mp hf₀] at hD hD'
    exact hD' hD
  have hf : ReadsFewer hist hist' :=
    (listedHistory_readsFewer prog input hL hinj' π).resolve_left hne
  have hhe : h_e = hist.take h_e.length := List.prefix_iff_eq_take.mp hpre
  have hhh : h = h_e.take h.length := List.prefix_iff_eq_take.mp hh
  have hle : h.length ≤ h_e.length := hh.length_le
  have hle' : h_e.length ≤ hist.length := hpre.length_le
  have hlen := hf.length_eq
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
  obtain ⟨_, hnb, p, hpa, hmove⟩ := hg
  -- The group has no commitment.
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
    h₀, readsFewer_trans hf₀ hf0, hr₀, hD, ?_⟩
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
  · rw [hdrop]
    exact hD'

end
end Recursion
