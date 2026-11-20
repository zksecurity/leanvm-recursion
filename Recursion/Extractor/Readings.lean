/-
  Recursion.Extractor.Readings

  Readings of a history that keep given columns of every commitment, and lemma A: a reading that
  keeps every column its history opens is reachable.
-/

module

public import Recursion.Extractor.Trace
public import Recursion.Escape
public import Recursion.BadChallenges

/-!
# Readings with given columns

A word read at the columns `S` (`keepWord`) holds the word's leaf at every position whose column,
the position modulo `2^height`, is in `S`, and the empty leaf elsewhere: a word of `Lean` is a
function of all positions with the period `2^height`, and a reading has that period too. The
reading of a history keeping the columns `keep j` of its `j`-th commitment (`readKeep`) has the
same events, every commitment's word read at its columns. It reads fewer columns than the history
(`readsFewer_readKeep`), its prefixes are the readings of the prefixes (`readKeep_take`), and its
`j`-th commitment is the history's read at `keep j` (`commits_readKeep`).

**Lemma A** (`reachable_readKeep`): a reading of a reachable history that keeps, at every opening,
the opened columns of the opened commitment, is reachable.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open Recursion.Density
open VerifierProgram

@[expose] public section

open Classical in
/-- **The word `W` of a commitment of height `ht` read at the columns `S`.** -/
noncomputable def keepWord (ht : ℕ) (S : ℕ → Prop) (W : Word) : Word :=
  fun p ↦ if S (p % 2 ^ ht) then W p else []

theorem keepWord_of {ht : ℕ} {S : ℕ → Prop} {W : Word} {p : ℕ} (h : S (p % 2 ^ ht)) :
    keepWord ht S W p = W p := by
  simp [keepWord, h]

theorem keepWord_of_not {ht : ℕ} {S : ℕ → Prop} {W : Word} {p : ℕ} (h : ¬ S (p % 2 ^ ht)) :
    keepWord ht S W p = [] := by
  simp [keepWord, h]

theorem listsFewer_keepWord (ht : ℕ) (S : ℕ → Prop) (W : Word) : ListsFewer (keepWord ht S W) W :=
  fun p ↦ by
    by_cases h : S (p % 2 ^ ht)
    · exact .inr (keepWord_of h)
    · exact .inl (keepWord_of_not h)

theorem partShaped_keepWord {w ht : ℕ} {S : ℕ → Prop} {W : Word} (hW : PartShaped w W) :
    PartShaped w (keepWord ht S W) := fun p ↦ by
  by_cases h : S (p % 2 ^ ht)
  · rw [keepWord_of h]; exact hW p
  · exact .inl (keepWord_of_not h)

/-- **The reading keeping the columns `keep j` of the `j`-th commitment**, the commitments
counted from `j`. -/
noncomputable def readKeepFrom (keep : ℕ → ℕ → Prop) : ℕ → List Ev → List Ev
  | _, [] => []
  | j, Ev.read x :: es => Ev.read x :: readKeepFrom keep j es
  | j, Ev.sample c :: es => Ev.sample c :: readKeepFrom keep j es
  | j, Ev.grind b :: es => Ev.grind b :: readKeepFrom keep j es
  | j, Ev.query rows :: es => Ev.query rows :: readKeepFrom keep j es
  | j, Ev.commit ht w W :: es =>
    Ev.commit ht w (keepWord ht (keep j) W) :: readKeepFrom keep (j + 1) es

/-- **The reading of a history keeping the columns `keep j` of its `j`-th commitment.** -/
noncomputable def readKeep (keep : ℕ → ℕ → Prop) (h : List Ev) : List Ev := readKeepFrom keep 0 h

section Keep

variable (keep : ℕ → ℕ → Prop)

theorem readKeepFrom_append (a b : List Ev) :
    ∀ j, readKeepFrom keep j (a ++ b) =
      readKeepFrom keep j a ++ readKeepFrom keep (j + (commits a).length) b := by
  induction a with
  | nil => intro j; simp [readKeepFrom, commits]
  | cons e es ih =>
    intro j
    cases e with
    | commit ht w W =>
      simp only [List.cons_append, readKeepFrom, commits, ih, List.length_cons]
      rw [show j + 1 + (commits es).length = j + ((commits es).length + 1) by omega]
    | _ => simp only [List.cons_append, readKeepFrom, commits, ih]

theorem readsFewer_readKeepFrom : ∀ (j : ℕ) (h : List Ev), ReadsFewer (readKeepFrom keep j h) h
  | _, [] => List.Forall₂.nil
  | j, Ev.read _ :: es => .cons (.inl rfl) (readsFewer_readKeepFrom j es)
  | j, Ev.sample _ :: es => .cons (.inl rfl) (readsFewer_readKeepFrom j es)
  | j, Ev.grind _ :: es => .cons (.inl rfl) (readsFewer_readKeepFrom j es)
  | j, Ev.query _ :: es => .cons (.inl rfl) (readsFewer_readKeepFrom j es)
  | j, Ev.commit ht w W :: es =>
    .cons (.inr ⟨ht, w, _, W, rfl, rfl, listsFewer_keepWord _ _ _⟩)
      (readsFewer_readKeepFrom (j + 1) es)

/-- **A reading reads fewer columns.** -/
theorem readsFewer_readKeep (h : List Ev) : ReadsFewer (readKeep keep h) h :=
  readsFewer_readKeepFrom keep 0 h

theorem sameEv_of_evListsFewer {e₀ e : Ev} (he : EvListsFewer e₀ e) : SameEv e₀ e := by
  rcases he with rfl | ⟨ht, w, W, W', rfl, rfl, -⟩
  · exact .inl rfl
  · exact .inr ⟨ht, w, W, W', rfl, rfl⟩

theorem sameH_of_readsFewer {h₀ h : List Ev} (hh : ReadsFewer h₀ h) : SameH h₀ h :=
  hh.imp fun _ _ he ↦ sameEv_of_evListsFewer he

theorem readKeepFrom_take : ∀ (j n : ℕ) (h : List Ev),
    (readKeepFrom keep j h).take n = readKeepFrom keep j (h.take n)
  | _, 0, h => by cases h <;> simp [readKeepFrom]
  | _, _ + 1, [] => by simp [readKeepFrom]
  | j, n + 1, e :: es => by
    cases e <;> simp only [readKeepFrom, List.take_succ_cons, readKeepFrom_take]

/-- **The prefix of a reading is the reading of the prefix.** -/
theorem readKeep_take (n : ℕ) (h : List Ev) :
    (readKeep keep h).take n = readKeep keep (h.take n) :=
  readKeepFrom_take keep 0 n h

theorem length_readKeep (h : List Ev) : (readKeep keep h).length = h.length :=
  (readsFewer_readKeep keep h).length_eq

theorem commits_readKeepFrom : ∀ (j : ℕ) (h : List Ev) (i : ℕ),
    (commits (readKeepFrom keep j h))[i]? =
      ((commits h)[i]?).map fun c ↦ (c.1, c.2.1, keepWord c.1 (keep (j + i)) c.2.2)
  | _, [], _ => by simp [readKeepFrom, commits]
  | j, Ev.read _ :: es, i => by simp only [readKeepFrom, commits, commits_readKeepFrom]
  | j, Ev.sample _ :: es, i => by simp only [readKeepFrom, commits, commits_readKeepFrom]
  | j, Ev.grind _ :: es, i => by simp only [readKeepFrom, commits, commits_readKeepFrom]
  | j, Ev.query _ :: es, i => by simp only [readKeepFrom, commits, commits_readKeepFrom]
  | j, Ev.commit ht w W :: es, i => by
    rcases i with _ | i
    · simp [readKeepFrom, commits]
    · simp only [readKeepFrom, commits, List.getElem?_cons_succ, commits_readKeepFrom]
      rw [show j + 1 + i = j + (i + 1) by omega]

/-- **The `i`-th commitment of a reading** is the history's, read at `keep i`. -/
theorem commits_readKeep (h : List Ev) (i : ℕ) :
    (commits (readKeep keep h))[i]? =
      ((commits h)[i]?).map fun c ↦ (c.1, c.2.1, keepWord c.1 (keep i) c.2.2) := by
  show (commits (readKeepFrom keep 0 h))[i]? = _
  rw [commits_readKeepFrom]
  simp

theorem length_commits_readKeepFrom : ∀ (j : ℕ) (h : List Ev),
    (commits (readKeepFrom keep j h)).length = (commits h).length
  | _, [] => rfl
  | j, Ev.read _ :: es => by simp only [readKeepFrom, commits, length_commits_readKeepFrom]
  | j, Ev.sample _ :: es => by simp only [readKeepFrom, commits, length_commits_readKeepFrom]
  | j, Ev.grind _ :: es => by simp only [readKeepFrom, commits, length_commits_readKeepFrom]
  | j, Ev.query _ :: es => by simp only [readKeepFrom, commits, length_commits_readKeepFrom]
  | j, Ev.commit ht w W :: es => by
    simp only [readKeepFrom, commits, List.length_cons, length_commits_readKeepFrom]

theorem length_commits_readKeep (h : List Ev) :
    (commits (readKeep keep h)).length = (commits h).length :=
  length_commits_readKeepFrom keep 0 h

/-! ## Lemma A -/

/-- **Lemma A: a reading that keeps the opened columns is reachable.** If at every opening of `h`
the opened positions' columns of the opened commitment are kept, the reading of a reachable `h`
is reachable. -/
theorem reachable_readKeep {α : Type} {P : VerifierProgram α} :
    ∀ {h : List Ev}, P.Reachable h →
      (∀ n i ps (k : List (List K) → VerifierProgram α), n < h.length →
        P.after (h.take n) = some (.query i ps k) → ∀ c, (commits (h.take n))[i]? = some c →
          ∀ p ∈ ps, keep i (p % 2 ^ c.1)) →
      P.Reachable (readKeep keep h) := by
  intro h hr
  induction hr with
  | nil => intro _; exact .nil
  | @read h k x hr ha ih =>
    intro hq
    have ih' := ih fun n i ps k hn hn' ↦ by
      have := hq n i ps k (by simp; omega) (by rwa [List.take_append_of_le_length (by omega)])
      rwa [List.take_append_of_le_length (by omega)] at this
    rw [readKeep, readKeepFrom_append]
    simp only [readKeepFrom]
    refine .read (k := k) x ih' ?_
    rw [← readKeep, after_eq_of_readsFewer (readsFewer_readKeep keep h)]
    exact ha
  | @sample h k c hr ha ih =>
    intro hq
    have ih' := ih fun n i ps k hn hn' ↦ by
      have := hq n i ps k (by simp; omega) (by rwa [List.take_append_of_le_length (by omega)])
      rwa [List.take_append_of_le_length (by omega)] at this
    rw [readKeep, readKeepFrom_append]
    simp only [readKeepFrom]
    refine .sample (k := k) c ih' ?_
    rw [← readKeep, after_eq_of_readsFewer (readsFewer_readKeep keep h)]
    exact ha
  | @grind h b k hr ha ih =>
    intro hq
    have ih' := ih fun n i ps k hn hn' ↦ by
      have := hq n i ps k (by simp; omega) (by rwa [List.take_append_of_le_length (by omega)])
      rwa [List.take_append_of_le_length (by omega)] at this
    rw [readKeep, readKeepFrom_append]
    simp only [readKeepFrom]
    refine .grind (k := k) ih' ?_
    rw [← readKeep, after_eq_of_readsFewer (readsFewer_readKeep keep h)]
    exact ha
  | @commit h ht w k word hr ha hw ih =>
    intro hq
    have ih' := ih fun n i ps k hn hn' ↦ by
      have := hq n i ps k (by simp; omega) (by rwa [List.take_append_of_le_length (by omega)])
      rwa [List.take_append_of_le_length (by omega)] at this
    rw [readKeep, readKeepFrom_append]
    simp only [readKeepFrom, Nat.zero_add]
    refine .commit (k := k) _ ih' ?_ (partShaped_keepWord hw)
    rw [← readKeep, after_eq_of_readsFewer (readsFewer_readKeep keep h)]
    exact ha
  | @query h i ps k rows hr ha hans ih =>
    intro hq
    have ih' := ih fun n i ps k hn hn' ↦ by
      have := hq n i ps k (by simp; omega) (by rwa [List.take_append_of_le_length (by omega)])
      rwa [List.take_append_of_le_length (by omega)] at this
    rw [readKeep, readKeepFrom_append]
    simp only [readKeepFrom]
    rw [show readKeepFrom keep 0 h = readKeep keep h from rfl]
    refine .query (i := i) (ps := ps) (k := k) ih' ?_ ?_
    · rw [after_eq_of_readsFewer (readsFewer_readKeep keep h)]
      exact ha
    · obtain ⟨ht, w, W, hc, rfl, hlen⟩ := length_of_answer hans
      have hkeep := hq h.length i ps k (by simp)
        (by rw [List.take_append_of_le_length le_rfl, List.take_length]; exact ha) (ht, w, W)
        (by rw [List.take_append_of_le_length le_rfl, List.take_length]; exact hc)
      have hc' : (commits (readKeep keep h))[i]? = some (ht, w, keepWord ht (keep i) W) := by
        rw [commits_readKeep, hc]; rfl
      have hall : (ps.all fun p ↦ (keepWord ht (keep i) W (p % 2 ^ ht)).length == w) = true := by
        simp only [List.all_eq_true, beq_iff_eq]
        intro p hp
        rw [keepWord_of (by rw [Nat.mod_mod]; exact hkeep p hp)]
        exact hlen p hp
      simp only [answer, hc', Option.bind_some, hall, ↓reduceIte, Option.some.injEq]
      refine List.map_congr_left fun p hp ↦ ?_
      rw [keepWord_of (by rw [Nat.mod_mod]; exact hkeep p hp)]

end Keep

end
end Recursion
