/-
  Recursion.ErasureCost.Build

  An index of pairs built in one go: the entries sorted by key, the hits of one key merged, in a
  sorted map of one level.
-/

module

public import LeanVM.Cost.Extractor.Transcript
public import Recursion.ErasureCost.Marked
import all LeanVM.Protocol.Extraction.Fast.Lookup
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# An index built in one go

leanVM's preimage index (`preimageIndex`) enters the pairs one at a time into a sorted map of up to
`log₂ n + 1` levels, looking each key up before entering it. The pairs are known in full when the
index is built, so here they are sorted once:

* `pairEntries pairs`: each pair's key (`hitKey`: its digest's words and its length) with its byte
  string as a hit;
* `mergeHits a b`: two lists sorted strictly by key merged, the hits of a key both hold merged
  (`Hits.merge`);
* `splitHalves l`: the entries at even and at odd positions;
* `sortHits l`: a merge sort, the hits of equal keys merged;
* **`buildIndex pairs`**: a sorted map of one level holding the sorted entries. The level's weight,
  which only the insertion of a key reads, is `1`.

**`buildIndex_getD`**: at every key it answers what the pairs answer there (`hitsOf`), as leanVM's
preimage index does; so `preimageIn (buildIndex pairs) = preimageIn (preimageIndex pairs)`
(`preimageIn_buildIndex`). A lookup in it is one binary search.
-/

namespace Recursion.ErasureCost

open LeanVM.Extraction.Fast LeanVM.Protocol LeanVM.Protocol.Compile

public section

attribute [local instance] lexOrd

/-- **An entry of the index**: a key and what the pairs with that key answer. -/
abbrev IndexEntry : Type := (List UInt64 × ℕ) × Hits

/-- **Two lists sorted strictly by key merged**; on a key both hold, the hits merged. -/
@[expose] def mergeHits : List IndexEntry → List IndexEntry → List IndexEntry
  | [], b => b
  | a, [] => a
  | x :: a, y :: b =>
    match compare x.1 y.1 with
    | .lt => x :: mergeHits a (y :: b)
    | .eq => (x.1, x.2.merge y.2) :: mergeHits a b
    | .gt => y :: mergeHits (x :: a) b

/-- **The entries at even and at odd positions.** -/
@[expose] def splitHalves : List IndexEntry → List IndexEntry × List IndexEntry
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: l => ((x :: (splitHalves l).1), (y :: (splitHalves l).2))

theorem length_splitHalves : ∀ l : List IndexEntry,
    (splitHalves l).1.length = (l.length + 1) / 2 ∧ (splitHalves l).2.length = l.length / 2
  | [] => by simp [splitHalves]
  | [x] => by simp [splitHalves]
  | x :: y :: l => by
    have := length_splitHalves l
    simp only [splitHalves, List.length_cons]
    omega

@[simp] theorem length_splitHalves_fst (l : List IndexEntry) :
    (splitHalves l).1.length = (l.length + 1) / 2 := (length_splitHalves l).1

@[simp] theorem length_splitHalves_snd (l : List IndexEntry) :
    (splitHalves l).2.length = l.length / 2 := (length_splitHalves l).2

/-- **A merge sort** of entries by key, the hits of equal keys merged. -/
@[expose] def sortHits : List IndexEntry → List IndexEntry
  | [] => []
  | [x] => [x]
  | x :: y :: l =>
    mergeHits (sortHits (splitHalves (x :: y :: l)).1) (sortHits (splitHalves (x :: y :: l)).2)
termination_by l => l.length
decreasing_by
  all_goals
    have := length_splitHalves (x :: y :: l)
    simp only [List.length_cons] at this ⊢
    omega

/-- **The pairs' entries**: each pair's key with its byte string as a hit. -/
@[expose] def pairEntries : List (Bytes × Digest) → List IndexEntry
  | [] => []
  | p :: l => (hitKey p, .one p.1) :: pairEntries l

/-! ## Order -/

theorem mem_mergeHits {a b : List IndexEntry} {z : IndexEntry} (h : z ∈ mergeHits a b) :
    (∃ e ∈ a, e.1 = z.1) ∨ (∃ e ∈ b, e.1 = z.1) := by
  induction a, b using mergeHits.induct with
  | case1 b => simp only [mergeHits] at h; exact .inr ⟨z, h, rfl⟩
  | case2 a ha => simp only [mergeHits] at h; exact .inl ⟨z, h, rfl⟩
  | case3 x a y b hc ih =>
    simp only [mergeHits, hc] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨z, List.mem_cons_self, rfl⟩
    · rcases ih h with ⟨e, he, hz⟩ | ⟨e, he, hz⟩
      · exact .inl ⟨e, List.mem_cons_of_mem _ he, hz⟩
      · exact .inr ⟨e, he, hz⟩
  | case4 x a y b hc ih =>
    simp only [mergeHits, hc] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨x, List.mem_cons_self, rfl⟩
    · rcases ih h with ⟨e, he, hz⟩ | ⟨e, he, hz⟩
      · exact .inl ⟨e, List.mem_cons_of_mem _ he, hz⟩
      · exact .inr ⟨e, List.mem_cons_of_mem _ he, hz⟩
  | case5 x a y b hc ih =>
    simp only [mergeHits, hc] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr ⟨z, List.mem_cons_self, rfl⟩
    · rcases ih h with ⟨e, he, hz⟩ | ⟨e, he, hz⟩
      · exact .inl ⟨e, he, hz⟩
      · exact .inr ⟨e, List.mem_cons_of_mem _ he, hz⟩

theorem ascending_mergeHits {a b : List IndexEntry} (ha : Ascending a) (hb : Ascending b) :
    Ascending (mergeHits a b) := by
  induction a, b using mergeHits.induct with
  | case1 b => simpa [mergeHits] using hb
  | case2 a _ => simpa [mergeHits] using ha
  | case3 x a y b hc ih =>
    simp only [Ascending, List.pairwise_cons] at ha hb
    simp only [mergeHits, hc, Ascending, List.pairwise_cons]
    refine ⟨fun z hz ↦ ?_, ih ha.2 (List.pairwise_cons.2 hb)⟩
    rcases mem_mergeHits hz with ⟨e, he, hze⟩ | ⟨e, he, hze⟩
    · rw [← hze]; exact ha.1 e he
    · rcases List.mem_cons.1 he with rfl | he
      · rw [← hze]; exact hc
      · rw [← hze]; exact Std.TransCmp.lt_trans hc (hb.1 e he)
  | case4 x a y b hc ih =>
    simp only [Ascending, List.pairwise_cons] at ha hb
    simp only [mergeHits, hc, Ascending, List.pairwise_cons]
    refine ⟨fun z hz ↦ ?_, ih ha.2 hb.2⟩
    rcases mem_mergeHits hz with ⟨e, he, hze⟩ | ⟨e, he, hze⟩
    · rw [← hze]; exact ha.1 e he
    · have hxy : x.1 = y.1 := Std.LawfulEqOrd.eq_of_compare hc
      rw [← hze, hxy]; exact hb.1 e he
  | case5 x a y b hc ih =>
    simp only [Ascending, List.pairwise_cons] at ha hb
    simp only [mergeHits, hc, Ascending, List.pairwise_cons]
    have hyx : compare y.1 x.1 = .lt := Std.OrientedCmp.gt_iff_lt.1 hc
    refine ⟨fun z hz ↦ ?_, ih (List.pairwise_cons.2 ha) hb.2⟩
    rcases mem_mergeHits hz with ⟨e, he, hze⟩ | ⟨e, he, hze⟩
    · rcases List.mem_cons.1 he with rfl | he
      · rw [← hze]; exact hyx
      · rw [← hze]; exact Std.TransCmp.lt_trans hyx (ha.1 e he)
    · rw [← hze]; exact hb.1 e he

theorem ascending_sortHits : ∀ l : List IndexEntry, Ascending (sortHits l)
  | [] => by simp [sortHits, Ascending]
  | [x] => by simp [sortHits, Ascending]
  | x :: y :: l => by
    have := length_splitHalves (x :: y :: l)
    rw [sortHits]
    exact ascending_mergeHits (ascending_sortHits _) (ascending_sortHits _)
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

/-- **The index built in one go**: a sorted map of one level holding the pairs' entries sorted by
key, the hits of equal keys merged. -/
@[expose] def buildIndex (pairs : List (Bytes × Digest)) : SortedMap (List UInt64 × ℕ) Hits :=
  ⟨[⟨1, (sortHits (pairEntries pairs)).toArray,
    by simpa using ascending_sortHits (pairEntries pairs)⟩]⟩

/-! ## What it answers -/

theorem Hits.merge_comm (a b : Hits) : a.merge b = b.merge a := by
  cases a with
  | none => cases b <;> rfl
  | many => cases b <;> rfl
  | one x =>
    cases b with
    | none => rfl
    | many => rfl
    | one y => by_cases h : x = y <;> simp [Hits.merge, h, eq_comm]

instance : Std.Associative Hits.merge := ⟨Hits.merge_assoc⟩

instance : Std.Commutative Hits.merge := ⟨Hits.merge_comm⟩

/-- What the entries answer at the key `k`: the hits of the entries with that key, merged. -/
def hitsAt (l : List IndexEntry) (k : List UInt64 × ℕ) : Hits :=
  l.foldr (fun e h ↦ (if e.1 = k then e.2 else .none).merge h) .none

theorem hitsAt_pairEntries (pairs : List (Bytes × Digest)) (k : List UInt64 × ℕ) :
    hitsAt (pairEntries pairs) k = hitsOf pairs k := by
  induction pairs with
  | nil => rfl
  | cons p l ih =>
    simp only [pairEntries, hitsAt, List.foldr_cons] at ih ⊢
    rw [ih, hitsOf]

theorem hitsAt_append (a b : List IndexEntry) (k : List UInt64 × ℕ) :
    hitsAt (a ++ b) k = (hitsAt a k).merge (hitsAt b k) := by
  induction a with
  | nil => simp [hitsAt]
  | cons x a ih =>
    simp only [hitsAt, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Hits.merge_assoc]

theorem hitsAt_mergeHits (a b : List IndexEntry) (k : List UInt64 × ℕ) :
    hitsAt (mergeHits a b) k = (hitsAt a k).merge (hitsAt b k) := by
  induction a, b using mergeHits.induct with
  | case1 b => simp [mergeHits, hitsAt]
  | case2 a _ => simp [mergeHits, hitsAt]
  | case3 x a y b hc ih =>
    simp only [mergeHits, hc]
    simp only [hitsAt, List.foldr_cons] at ih ⊢
    rw [ih, Hits.merge_assoc]
  | case4 x a y b hc ih =>
    have hxy : x.1 = y.1 := Std.LawfulEqOrd.eq_of_compare hc
    simp only [mergeHits, hc]
    simp only [hitsAt, List.foldr_cons] at ih ⊢
    rw [ih, ← hxy]
    by_cases hk : x.1 = k
    · simp only [hk, ↓reduceIte]
      rw [Hits.merge_assoc, Hits.merge_assoc, ← Hits.merge_assoc y.2, Hits.merge_comm y.2,
        Hits.merge_assoc]
    · simp only [hk, ↓reduceIte, Hits.none_merge]
  | case5 x a y b hc ih =>
    simp only [mergeHits, hc]
    simp only [hitsAt, List.foldr_cons] at ih ⊢
    rw [ih]
    ac_rfl

theorem hitsAt_splitHalves : ∀ (l : List IndexEntry) (k : List UInt64 × ℕ),
    hitsAt l k = (hitsAt (splitHalves l).1 k).merge (hitsAt (splitHalves l).2 k)
  | [], k => by simp [splitHalves, hitsAt]
  | [x], k => by simp [splitHalves, hitsAt]
  | x :: y :: l, k => by
    have := hitsAt_splitHalves l k
    simp only [splitHalves, hitsAt, List.foldr_cons] at this ⊢
    rw [this]
    ac_rfl

theorem hitsAt_sortHits : ∀ (l : List IndexEntry) (k : List UInt64 × ℕ),
    hitsAt (sortHits l) k = hitsAt l k
  | [], k => by simp [sortHits]
  | [x], k => by simp [sortHits]
  | x :: y :: l, k => by
    have := length_splitHalves (x :: y :: l)
    rw [sortHits, hitsAt_mergeHits, hitsAt_sortHits _ k, hitsAt_sortHits _ k,
      ← hitsAt_splitHalves]
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

theorem hitsAt_ascending : ∀ (l : List IndexEntry), Ascending l → ∀ k,
    hitsAt l k = (lookup l k).getD .none
  | [], _, k => rfl
  | e :: l, hl, k => by
    simp only [Ascending, List.pairwise_cons] at hl
    simp only [hitsAt, List.foldr_cons] at *
    rw [lookup_cons]
    by_cases he : e.1 = k
    · have hnone : lookup l k = none := lookup_eq_none fun e' he' hk ↦ by
        have := hl.1 e' he'
        rw [he, hk] at this
        simp at this
      have := hitsAt_ascending l hl.2 k
      simp only [hitsAt] at this
      rw [this, hnone]
      simp [he]
    · have := hitsAt_ascending l hl.2 k
      simp only [hitsAt] at this
      rw [this]
      simp [he]

/-- **The index answers what the pairs answer** at every key. -/
theorem buildIndex_getD (pairs : List (Bytes × Digest)) (k : List UInt64 × ℕ) :
    (buildIndex pairs).getD k .none = hitsOf pairs k := by
  rw [SortedMap.getD, SortedMap.get?_eq, buildIndex]
  simp only [List.findSome?_cons, List.findSome?_nil]
  rw [← hitsAt_pairEntries, ← hitsAt_sortHits, hitsAt_ascending _ (ascending_sortHits _)]
  cases lookup (sortHits (pairEntries pairs)) k <;> rfl

/-- **Its preimages are leanVM's preimage index's.** -/
theorem preimageIn_buildIndex (pairs : List (Bytes × Digest)) :
    preimageIn (buildIndex pairs) = preimageIn (preimageIndex pairs) := by
  funext d len
  rw [preimageIn_preimageIndex, preimage_eq_hitsOf, preimageIn, buildIndex_getD]

/-! ## Its shape -/

theorem length_mergeHits_le (a b : List IndexEntry) :
    (mergeHits a b).length ≤ a.length + b.length := by
  induction a, b using mergeHits.induct with
  | case1 b => simp [mergeHits]
  | case2 a _ => simp [mergeHits]
  | case3 x a y b hc ih => simp only [mergeHits, hc, List.length_cons] at ih ⊢; omega
  | case4 x a y b hc ih => simp only [mergeHits, hc, List.length_cons] at ih ⊢; omega
  | case5 x a y b hc ih => simp only [mergeHits, hc, List.length_cons] at ih ⊢; omega

theorem mem_splitHalves : ∀ {l : List IndexEntry} {e : IndexEntry},
    e ∈ (splitHalves l).1 ∨ e ∈ (splitHalves l).2 → e ∈ l
  | [], e, h => by simp [splitHalves] at h
  | [x], e, h => by simpa [splitHalves] using h
  | x :: y :: l, e, h => by
    simp only [splitHalves, List.mem_cons] at h ⊢
    rcases h with (h | h) | (h | h)
    · exact .inl h
    · exact .inr (.inr (mem_splitHalves (.inl h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (mem_splitHalves (.inr h)))

theorem length_sortHits_le : ∀ l : List IndexEntry, (sortHits l).length ≤ l.length
  | [] => by simp [sortHits]
  | [x] => by simp [sortHits]
  | x :: y :: l => by
    have := length_splitHalves (x :: y :: l)
    rw [sortHits]
    have h1 := length_sortHits_le (splitHalves (x :: y :: l)).1
    have h2 := length_sortHits_le (splitHalves (x :: y :: l)).2
    have := length_mergeHits_le (sortHits (splitHalves (x :: y :: l)).1)
      (sortHits (splitHalves (x :: y :: l)).2)
    simp only [List.length_cons] at *
    omega
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

theorem keys_sortHits (Q : List UInt64 × ℕ → Prop) : ∀ (l : List IndexEntry),
    (∀ e ∈ l, Q e.1) → ∀ e ∈ sortHits l, Q e.1
  | [], _ => by simp [sortHits]
  | [x], hl => by simpa [sortHits] using hl
  | x :: y :: l, hl => by
    have := length_splitHalves (x :: y :: l)
    intro e he
    rw [sortHits] at he
    rcases mem_mergeHits he with ⟨e', he', hee⟩ | ⟨e', he', hee⟩
    · rw [← hee]
      exact keys_sortHits Q _ (fun z hz ↦ hl z (mem_splitHalves (.inl hz))) e' he'
    · rw [← hee]
      exact keys_sortHits Q _ (fun z hz ↦ hl z (mem_splitHalves (.inr hz))) e' he'
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

theorem length_pairEntries (pairs : List (Bytes × Digest)) :
    (pairEntries pairs).length = pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p l ih => simp [pairEntries, ih]

theorem mem_pairEntries {pairs : List (Bytes × Digest)} {e : IndexEntry}
    (he : e ∈ pairEntries pairs) : ∃ p ∈ pairs, e.1 = hitKey p := by
  induction pairs with
  | nil => simp [pairEntries] at he
  | cons p l ih =>
    simp only [pairEntries, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨p, List.mem_cons_self, rfl⟩
    · obtain ⟨q, hq, h⟩ := ih he
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- **The index's shape**: one level, at most as many entries as pairs, each key the key of a
pair. -/
theorem buildIndex_shape (pairs : List (Bytes × Digest)) :
    (buildIndex pairs).levels.length = 1 ∧
      (∀ l ∈ (buildIndex pairs).levels, l.entries.size ≤ pairs.length) ∧
      ∀ l ∈ (buildIndex pairs).levels, ∀ e ∈ l.entries, ∃ p ∈ pairs, e.1 = hitKey p := by
  refine ⟨rfl, fun l hl ↦ ?_, fun l hl e he ↦ ?_⟩
  · simp only [buildIndex, List.mem_singleton] at hl
    subst hl
    simp only [List.size_toArray]
    have := length_sortHits_le (pairEntries pairs)
    rw [length_pairEntries] at this
    exact this
  · simp only [buildIndex, List.mem_singleton] at hl
    subst hl
    simp only [List.mem_toArray] at he
    exact keys_sortHits (fun k ↦ ∃ p ∈ pairs, k = hitKey p) _
      (fun e he ↦ mem_pairEntries he) e he

cost_compile mergeHitsC measure fun a b ↦ a.length + b.length := mergeHits
cost_compile splitHalvesC measure fun l ↦ l.length := splitHalves
cost_compile sortHitsC measure fun l ↦ l.length := sortHits
cost_compile pairEntriesC measure fun l ↦ l.length := pairEntries
cost_compile buildIndexC := buildIndex

end

end Recursion.ErasureCost
