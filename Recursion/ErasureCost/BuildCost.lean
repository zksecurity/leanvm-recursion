/-
  Recursion.ErasureCost.BuildCost

  The price of the index built in one go.
-/

module

public import Recursion.ErasureCost.Build
public import LeanVM.Cost.Bounds.Transcript
public import RecursionStatement.ErasureCost

/-!
# The price of the index built in one go

Entries are good (`EntryOk`) when their key is a preimage key (four words, a length below `2^64`)
and their hit's byte string has at most `512` bytes.

* `mergeHits_cost`: two lists merged, `158` an entry and `7720` for each pair of entries of one key,
  whose hits are merged;
* `sortHits_cost`: the merge sort of at most `2^D` entries, `240` an entry a level, with `7720` an
  entry for the merges of hits;
* **`buildIndexC_cost`**: the index of `N ≤ 2^D` pairs of at most `512` bytes, within
  `buildIndexPrice N D`;
* `OneLevel D idx`: an index of at most one level, of at most `2^D − 2` entries, keyed by preimage
  keys, the shape a lookup's price needs; the index built in one go has it (`oneLevel_buildIndex`).
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Extractor LeanVM.Extraction.Fast
open LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Cost.Auto.LeanVM.Extraction.Fast

public section

attribute [local instance] lexOrd

/-- **A good entry**: a preimage key, and a hit's byte string of at most `512` bytes. -/
abbrev EntryOk (e : IndexEntry) : Prop := PreKey e.1 ∧ ∀ x, e.2 = .one x → x.length ≤ 512

theorem entryOk_merge {x y : IndexEntry} (hx : EntryOk x) (hy : EntryOk y) :
    ∀ z, x.2.merge y.2 = .one z → z.length ≤ 512 := by
  intro z hz
  rcases hx with ⟨-, hx⟩
  rcases hy with ⟨-, hy⟩
  revert hx hy hz
  cases x.2 <;> cases y.2 <;> simp only [Hits.merge] <;> intros <;> (try split_ifs at *) <;>
    simp_all

theorem entryOk_mergeHits {a b : List IndexEntry} (ha : ∀ e ∈ a, EntryOk e)
    (hb : ∀ e ∈ b, EntryOk e) : ∀ e ∈ mergeHits a b, EntryOk e := by
  induction a, b using mergeHits.induct with
  | case1 b => simpa [mergeHits] using hb
  | case2 a _ => simpa [mergeHits] using ha
  | case3 x a y b hc ih =>
    simp only [mergeHits, hc, List.mem_cons, forall_eq_or_imp] at ha hb ⊢
    exact ⟨ha.1, ih ha.2 (by simpa [List.mem_cons, forall_eq_or_imp] using hb)⟩
  | case4 x a y b hc ih =>
    simp only [mergeHits, hc, List.mem_cons, forall_eq_or_imp] at ha hb ⊢
    exact ⟨⟨ha.1.1, entryOk_merge ha.1 hb.1⟩, ih ha.2 hb.2⟩
  | case5 x a y b hc ih =>
    simp only [mergeHits, hc, List.mem_cons, forall_eq_or_imp] at ha hb ⊢
    exact ⟨hb.1, ih (by simpa [List.mem_cons, forall_eq_or_imp] using ha) hb.2⟩

theorem entryOk_sortHits (l : List IndexEntry) (hl : ∀ e ∈ l, EntryOk e) :
    ∀ e ∈ sortHits l, EntryOk e := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rw [sortHits]
    split
    · exact hl
    · exact entryOk_mergeHits
        (ih _ (by simp only [List.length_take]; omega) _
          (fun x hx ↦ hl x (List.mem_of_mem_take hx)) rfl)
        (ih _ (by simp only [List.length_drop]; omega) _
          (fun x hx ↦ hl x (List.mem_of_mem_drop hx)) rfl)

variable (P : MachineProgram)

/-- Two hits merged, their byte strings of at most `512` bytes: at most `7700`. -/
theorem hitsMerge_cost_le (hP : Includes P hitsMergeC.costDeps) (h h' : Hits)
    (hh : ∀ x, h = .one x → x.length ≤ 512) (hh' : ∀ x, h' = .one x → x.length ≤ 512) :
    machineCost P hitsMergeC.costIdx [encodeValue h, encodeValue h'] ≤ 7700 := by
  cases h with
  | none => rw [hitsMergeC.costEq_none P hP]; omega
  | many => rw [hitsMergeC.costEq_many P hP]; cases h' <;> simp
  | one x =>
    rw [hitsMergeC.costEq_one P hP]
    have hx := hh x rfl
    cases h' with
    | none => simp
    | many => simp
    | one y =>
      have := bytesBeq_cost P (by includes) x y
      have hy := hh' y rfl
      dsimp only
      split_ifs <;> omega

/-- Two preimage keys' words compared: at most `111`. -/
theorem keyCompare_cost (hP : Includes P Auto.List.compareLex.c112.costDeps)
    (hS : Includes P searchPreC.lam0.costDeps) (a b : List UInt64 × ℕ) (hb : b.1.length = 4) :
    machineCost P Auto.List.compareLex.c112.costIdx [.closure searchPreC.lam0.costIdx [],
      encodeValue a.1, encodeValue b.1] ≤ 111 := by
  have := compareLex_cost P hP _ (.closure searchPreC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (searchPreC.lam0.costSpec P hS a b)) 9
    (fun a b ↦ by
      rw [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero]
      exact cmpWord_cost P hS a b) a.1 b.1
  rw [hb] at this
  omega

/-- **Two lists merged**, good entries: `158` an entry and `7720` for each entry that a merge of
equal keys removes. -/
theorem mergeHits_cost (hP : Includes P mergeHitsC.costDeps) :
    ∀ (a b : List IndexEntry), (∀ e ∈ a, EntryOk e) → (∀ e ∈ b, EntryOk e) →
      machineCost P mergeHitsC.costIdx [encodeValue a, encodeValue b] + 7720 * (mergeHits a b).length ≤
        7878 * (a.length + b.length) + 7 := by
  intro a b
  induction a, b using mergeHits.induct with
  | case1 b =>
    intro _ _
    rw [mergeHitsC.costEq P hP]
    simp [mergeHits]
    omega
  | case2 a ha =>
    intro _ _
    rw [mergeHitsC.costEq P hP]
    obtain ⟨x, a, rfl⟩ := List.exists_cons_of_ne_nil ha
    simp [mergeHits]
    omega
  | case3 x a y b hc ih =>
    intro ha hb
    rw [mergeHitsC.costEq_cons P hP]
    simp only [List.mem_cons, forall_eq_or_imp] at ha hb
    have h1 := keyCompare_cost P (by includes) (by includes) x.1 y.1 hb.1.1.1
    have h2 := ih ha.2 (by simpa [List.mem_cons, forall_eq_or_imp] using hb)
    have hl1 : limbCount x.1.2 = 1 := limbs_of_lt ha.1.1.2
    have hl2 : limbCount y.1.2 = 1 := limbs_of_lt hb.1.1.2
    simp only [mergeHits, hc, List.length_cons] at h2 ⊢
    rw [hl1, hl2]
    cases hco : compareOn (fun x ↦ x.1) x.1 y.1 <;> simp only [max_self] <;> (try split_ifs) <;> omega
  | case4 x a y b hc ih =>
    intro ha hb
    rw [mergeHitsC.costEq_cons P hP]
    simp only [List.mem_cons, forall_eq_or_imp] at ha hb
    have h1 := keyCompare_cost P (by includes) (by includes) x.1 y.1 hb.1.1.1
    have h2 := ih ha.2 hb.2
    have h3 := hitsMerge_cost_le P (by includes) x.2 y.2 ha.1.2 hb.1.2
    have hl1 : limbCount x.1.2 = 1 := limbs_of_lt ha.1.1.2
    have hl2 : limbCount y.1.2 = 1 := limbs_of_lt hb.1.1.2
    simp only [mergeHits, hc, List.length_cons] at h2 ⊢
    rw [hl1, hl2]
    cases hco : compareOn (fun x ↦ x.1) x.1 y.1 <;> simp only [max_self] <;> (try split_ifs) <;> omega
  | case5 x a y b hc ih =>
    intro ha hb
    rw [mergeHitsC.costEq_cons P hP]
    simp only [List.mem_cons, forall_eq_or_imp] at ha hb
    have h1 := keyCompare_cost P (by includes) (by includes) x.1 y.1 hb.1.1.1
    have h2 := ih (by simpa [List.mem_cons, forall_eq_or_imp] using ha) hb.2
    have hl1 : limbCount x.1.2 = 1 := limbs_of_lt ha.1.1.2
    have hl2 : limbCount y.1.2 = 1 := limbs_of_lt hb.1.1.2
    simp only [mergeHits, hc, List.length_cons] at h2 ⊢
    rw [hl1, hl2]
    cases hco : compareOn (fun x ↦ x.1) x.1 y.1 <;> simp only [max_self] <;> (try split_ifs) <;> omega

/-- **The merge sort** of at most `2^D` good entries: `240` an entry a level and `7720` an entry,
less `7720` an entry of the result. -/
theorem sortHits_cost (hP : Includes P sortHitsC.costDeps) :
    ∀ (D : ℕ) (l : List IndexEntry), l.length ≤ 2 ^ D → l.length < 2 ^ 64 →
      (∀ e ∈ l, EntryOk e) →
      machineCost P sortHitsC.costIdx [encodeValue l] + 7720 * (sortHits l).length ≤
        240 * l.length * D + 7720 * l.length + 19 := by
  intro D
  induction D with
  | zero =>
    intro l hl hn _
    have h1 : l.length ≤ 1 := by simpa using hl
    have hsl : sortHits l = l := by rw [sortHits]; simp [h1]
    rw [sortHitsC.costEq P hP, hsl]
    have := length_cost P (by includes) l hn
    rw [limbs_of_lt hn]
    simp only [h1, ↓reduceDIte]
    omega
  | succ D ih =>
    intro l hl hn hok
    rw [sortHitsC.costEq P hP]
    have hlen := length_cost P (by includes) l hn
    rw [limbs_of_lt hn]
    by_cases h1 : l.length ≤ 1
    · have hsl : sortHits l = l := by rw [sortHits]; simp [h1]
      rw [hsl]
      simp only [h1, ↓reduceDIte]
      have : 0 ≤ 240 * l.length * (D + 1) := Nat.zero_le _
      omega
    · simp only [h1, ↓reduceDIte]
      set n := l.length with hnl
      have hp : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
      have ht := take_cost P (by includes) (n / 2) l (by omega)
      have hd := drop_cost P (by includes) (n / 2) l (by omega)
      have hta : (l.take (n / 2)).length = n / 2 := by simp only [List.length_take]; omega
      have hdr : (l.drop (n / 2)).length = n - n / 2 := by rw [List.length_drop]
      have ia := ih (l.take (n / 2)) (by omega) (by omega)
        (fun x hx ↦ hok x (List.mem_of_mem_take hx))
      have ib := ih (l.drop (n / 2)) (by omega) (by omega)
        (fun x hx ↦ hok x (List.mem_of_mem_drop hx))
      have hm := mergeHits_cost P (by includes) (sortHits (l.take (n / 2)))
        (sortHits (l.drop (n / 2)))
        (entryOk_sortHits _ (fun x hx ↦ hok x (List.mem_of_mem_take hx)))
        (entryOk_sortHits _ (fun x hx ↦ hok x (List.mem_of_mem_drop hx)))
      have hsa := length_sortHits_le (l.take (n / 2))
      have hsb := length_sortHits_le (l.drop (n / 2))
      rw [hta] at ia hsa
      rw [hdr] at ib hsb
      have hs : sortHits l = mergeHits (sortHits (l.take (n / 2))) (sortHits (l.drop (n / 2))) := by
        rw [sortHits.eq_1 l]
        split_ifs with h
        · exact absurd h h1
        · rfl
      rw [hs]
      have hZ : 240 * n * (D + 1) =
          240 * (n / 2) * D + 240 * (n - n / 2) * D + 240 * n := by
        have : n = n / 2 + (n - n / 2) := by omega
        conv_lhs => rw [this]
        ring_nf
        omega
      rw [hZ]
      omega

/-- The pairs' entries: per pair its key and `18`, a key of at most `512` bytes `4120`. -/
theorem pairEntries_cost (hP : Includes P pairEntriesC.costDeps) :
    ∀ pairs : List (Bytes × Digest), (∀ p ∈ pairs, p.1.length ≤ 512) →
      machineCost P pairEntriesC.costIdx [encodeValue pairs] ≤ 4138 * pairs.length + 3
  | [], _ => by rw [pairEntriesC.costEq_nil P hP]; simp
  | p :: l, hl => by
    rw [pairEntriesC.costEq_cons P hP]
    have h1 := hitKey_cost P (by includes) p (by have := hl p List.mem_cons_self; omega)
    have h2 := pairEntries_cost hP l (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
    have h3 := hl p List.mem_cons_self
    simp only [List.length_cons]
    omega

theorem entryOk_pairEntries (pairs : List (Bytes × Digest)) (hp : ∀ p ∈ pairs, p.1.length ≤ 512) :
    ∀ e ∈ pairEntries pairs, EntryOk e := by
  induction pairs with
  | nil => simp [pairEntries]
  | cons p l ih =>
    simp only [pairEntries, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨preKey_hitKey p (by have := hp p List.mem_cons_self; omega), fun x hx ↦ ?_⟩,
      ih fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)⟩
    cases hx
    exact hp p List.mem_cons_self

/-- **The index built in one go** of `N ≤ 2^D` pairs of at most `512` bytes: within
`buildIndexPrice N D`. -/
theorem buildIndexC_cost (hP : Includes P buildIndexC.costDeps) (pairs : List (Bytes × Digest))
    (D : ℕ) (hN : pairs.length ≤ 2 ^ D) (hn : pairs.length < 2 ^ 64)
    (hp : ∀ p ∈ pairs, p.1.length ≤ 512) :
    machineCost P buildIndexC.costIdx [encodeValue pairs] ≤ buildIndexPrice pairs.length D := by
  rw [buildIndexC.costEq P hP]
  have h1 := length_cost P (by includes) pairs hn
  have h2 := pairEntries_cost P (by includes) pairs hp
  have h3 := sortHits_cost P (by includes) D (pairEntries pairs) (by rw [length_pairEntries]; exact hN)
    (by rw [length_pairEntries]; exact hn) (entryOk_pairEntries pairs hp)
  rw [length_pairEntries] at h3
  unfold buildIndexPrice
  have e : pairs.length * (240 * D + 11870) = 240 * pairs.length * D + 11870 * pairs.length := by
    ring
  omega

/-! ## The shape a lookup needs -/

/-- **An index of one level** of at most `2^D − 2` entries, keyed by preimage keys (four words and a
length below `2^64`). -/
abbrev OneLevel (D : ℕ) (idx : SortedMap (List UInt64 × ℕ) Hits) : Prop :=
  idx.levels.length ≤ 1 ∧ (∀ l ∈ idx.levels, l.entries.size + 2 ≤ 2 ^ D) ∧ KeysIn PreKey idx.levels

/-- **The index built in one go has one level** of at most its pairs' entries. -/
theorem oneLevel_buildIndex (pairs : List (Bytes × Digest)) (hp : ∀ p ∈ pairs, p.1.length < 2 ^ 64)
    {D : ℕ} (hN : pairs.length + 2 ≤ 2 ^ D) : OneLevel D (buildIndex pairs) := by
  obtain ⟨h1, h2, h3⟩ := buildIndex_shape pairs
  refine ⟨h1.le, fun l hl ↦ (Nat.add_le_add_right (h2 l hl) 2).trans hN, fun l hl e he ↦ ?_⟩
  obtain ⟨p, hp', hk⟩ := h3 l hl e he
  rw [hk]
  exact preKey_hitKey p (hp p hp')

end

end Recursion.ErasureCost
