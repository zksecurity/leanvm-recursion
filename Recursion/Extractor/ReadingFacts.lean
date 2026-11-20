/-
  Recursion.Extractor.ReadingFacts

  What a reading's committed words list: the history's leaves at the kept columns, and nothing
  else; and the positions of a trace in order.
-/

module

public import Recursion.Extractor.Walk

/-!
# The words of a reading, and the order of a trace

**Commitments of prefixes and readings.** A commitment of a prefix is the history's
(`commits_take_getElem?`). Readings of histories with the same commitments have the same
commitments (`commits_readKeep_congr`), and a reading depends on the kept columns of its own
commitments only (`readKeep_congr`). At a kept column a reading's word is the history's
(`wordOf_readKeep_of`); a column a reading lists is kept (`kept_of_mem_listedO`).

**Counting.** Columns of a word of `2^ht` columns that are all residues of positions of a list
number at most its length (`card_le_of_residues`).

**The trace in order** (`Trace.e_lt_b`, `Trace.g_le_g`, `Trace.e_le_e`): the levels' points come
one after the other, so an interval between two points that avoids every query group's inside has
no query node (`Trace.queryFree`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open Recursion.Density
open VerifierProgram

@[expose] public section

/-! ## Commitments of prefixes and readings -/

theorem commits_take_getElem? {h : List Ev} {n i : ℕ} {c : ℕ × ℕ × Word}
    (hc : (commits (h.take n))[i]? = some c) : (commits h)[i]? = some c := by
  rw [← List.take_append_drop n h, Compile.commits_append, List.getElem?_append_left]
  · exact hc
  · by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hc
    cases hc

theorem length_commits_take_le (h : List Ev) (n : ℕ) :
    (commits (h.take n)).length ≤ (commits h).length := by
  rw [← List.take_append_drop n h, Compile.commits_append, List.length_append]
  simp only [List.take_append_drop]
  omega

theorem commits_readKeep_congr (keep : ℕ → ℕ → Prop) {h₁ h₂ : List Ev}
    (h : commits h₁ = commits h₂) : commits (readKeep keep h₁) = commits (readKeep keep h₂) := by
  apply List.ext_getElem?
  intro i
  rw [commits_readKeep, commits_readKeep, h]

theorem readKeepFrom_congr {keep keep' : ℕ → ℕ → Prop} : ∀ (j : ℕ) (h : List Ev),
    (∀ k < (commits h).length, keep (j + k) = keep' (j + k)) →
      readKeepFrom keep j h = readKeepFrom keep' j h
  | _, [], _ => rfl
  | j, Ev.read _ :: es, hk => by
    simp only [readKeepFrom, readKeepFrom_congr j es (fun k hk' ↦ hk k (by simpa [commits] using hk'))]
  | j, Ev.sample _ :: es, hk => by
    simp only [readKeepFrom, readKeepFrom_congr j es (fun k hk' ↦ hk k (by simpa [commits] using hk'))]
  | j, Ev.grind _ :: es, hk => by
    simp only [readKeepFrom, readKeepFrom_congr j es (fun k hk' ↦ hk k (by simpa [commits] using hk'))]
  | j, Ev.query _ :: es, hk => by
    simp only [readKeepFrom, readKeepFrom_congr j es (fun k hk' ↦ hk k (by simpa [commits] using hk'))]
  | j, Ev.commit ht w W :: es, hk => by
    have h0 := hk 0 (by simp [commits])
    have hrest : readKeepFrom keep (j + 1) es = readKeepFrom keep' (j + 1) es :=
      readKeepFrom_congr (j + 1) es fun k hk' ↦ by
        have := hk (k + 1) (by simp [commits]; omega)
        rwa [show j + (k + 1) = j + 1 + k by omega] at this
    simp only [Nat.add_zero] at h0
    simp only [readKeepFrom, h0, hrest]

/-- **A reading depends on the kept columns of its own commitments only.** -/
theorem readKeep_congr {keep keep' : ℕ → ℕ → Prop} {h : List Ev}
    (hk : ∀ k < (commits h).length, keep k = keep' k) : readKeep keep h = readKeep keep' h :=
  readKeepFrom_congr 0 h fun k hk' ↦ by simpa using hk k hk'

theorem wordOf_readKeep {keep : ℕ → ℕ → Prop} {h : List Ev} {i ht wd : ℕ} {W : Word}
    (hc : (commits h)[i]? = some (ht, wd, W)) :
    wordOf (commits (readKeep keep h)) i = keepWord ht (keep i) W := by
  rw [wordOf, commits_readKeep, hc]
  rfl

theorem wordOf_eq_of_some {cs : List (ℕ × ℕ × Word)} {i ht wd : ℕ} {W : Word}
    (hc : cs[i]? = some (ht, wd, W)) : wordOf cs i = W := by
  rw [wordOf, hc]; rfl

/-- At a kept column, a reading's word is the history's. -/
theorem wordOf_readKeep_of {keep : ℕ → ℕ → Prop} {h : List Ev} {i ht wd : ℕ} {W : Word}
    (hc : (commits h)[i]? = some (ht, wd, W)) {v : ℕ} (hv : keep i (v % 2 ^ ht)) :
    wordOf (commits (readKeep keep h)) i v = wordOf (commits h) i v := by
  rw [wordOf_readKeep hc, keepWord_of hv, wordOf_eq_of_some hc]

/-- **A column a reading lists is kept.** -/
theorem kept_of_mem_listedO {keep : ℕ → ℕ → Prop} {h : List Ev} {i ht wd : ℕ} {W : Word}
    (hc : (commits h)[i]? = some (ht, wd, W)) (hwd : 0 < wd) {n : ℕ} {v : Fin n}
    (hv : v ∈ listedO i (commits (readKeep keep h)) n) : keep i (v.val % 2 ^ ht) := by
  have hc' : (commits (readKeep keep h))[i]? = some (ht, wd, keepWord ht (keep i) W) := by
    rw [commits_readKeep, hc]; rfl
  rw [mem_listedO hc'] at hv
  by_contra hk
  rw [keepWord_of_not hk] at hv
  simp at hv
  omega

/-- **A kept column is listed by the reading exactly when the history lists it.** -/
theorem mem_listedO_readKeep_iff {keep : ℕ → ℕ → Prop} {h : List Ev} {i ht wd : ℕ} {W : Word}
    (hc : (commits h)[i]? = some (ht, wd, W)) {n : ℕ} {v : Fin n} (hv : keep i (v.val % 2 ^ ht)) :
    v ∈ listedO i (commits (readKeep keep h)) n ↔ v ∈ listedO i (commits h) n := by
  have hc' : (commits (readKeep keep h))[i]? = some (ht, wd, keepWord ht (keep i) W) := by
    rw [commits_readKeep, hc]; rfl
  rw [mem_listedO hc', mem_listedO hc, keepWord_of hv]

/-! ## Counting -/

/-- **Columns that are residues of positions of a list** number at most its length. -/
theorem card_le_of_residues {n ht : ℕ} (qs : List ℕ) (T : Finset (Fin n))
    (hT : ∀ v ∈ T, ∃ p ∈ qs, p % 2 ^ ht = v.val) : T.card ≤ qs.length := by
  classical
  have hsub : T.image (fun v ↦ v.val) ⊆ (qs.map fun p ↦ p % 2 ^ ht).toFinset := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨p, hp, hpv⟩ := hT v hv
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨p, hp, hpv⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
  exact h1.trans ((List.toFinset_card_le _).trans (by simp))

/-! ## The trace in order -/

namespace Trace

variable {prog : LeanIsaProgram} {input : PublicInput} {H : List Ev} (t : Trace prog input H)

theorem e_lt_b {j k : ℕ} (hjk : j < k) (hk : k ≤ t.o.mids.length) : t.T.e j < t.T.b k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | rfl
    · have h1 := ih h (by omega)
      have h2 := t.ordB k (by omega)
      have h3 := t.ordE k (by omega)
      omega
    · exact t.ordE j (by omega)

theorem g_lt_g {j k : ℕ} (hjk : j < k) (hk : k ≤ t.o.mids.length) : t.T.g j < t.T.g k := by
  have h1 := t.e_lt_b hjk hk
  have h2 := t.ordB j (by omega)
  have h3 := t.ordB k hk
  omega

theorem g_le_g {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ t.o.mids.length) : t.T.g j ≤ t.T.g k := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | h
  · exact le_rfl
  · exact (t.g_lt_g h hk).le

theorem e_le_e {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ t.o.mids.length) : t.T.e j ≤ t.T.e k := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | h
  · exact le_rfl
  · have h1 := t.e_lt_b h hk
    have h3 := t.ordB k hk
    omega

theorem a0_lt_b {k : ℕ} (hk : k ≤ t.o.mids.length) : t.a0 < t.T.b k := by
  have h0 := t.ordA
  rcases Nat.eq_zero_or_pos k with rfl | h
  · omega
  · have := t.e_lt_b h hk
    have := t.ordB 0 (Nat.zero_le _)
    omega

/-- **An interval that avoids every query group's inside has no query node.** -/
theorem queryFree {a b : ℕ}
    (h : ∀ k ≤ t.o.mids.length, b ≤ t.T.g k + 1 ∨ t.T.e k ≤ a) : QueryFree prog input H a b := by
  intro n hn1 hn2 j ps kk hq
  obtain ⟨k, hk, -, h1, h2, -⟩ := t.query n j ps kk hq
  rcases h k hk with h' | h' <;> omega

end Trace

end
end Recursion
