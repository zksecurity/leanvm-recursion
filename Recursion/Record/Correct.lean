/-
  Recursion.Record.Correct

  The record reader computes the list read off the record, and, where the record's answers are the
  permutation's, its pairs are the list's inputs with their keyed digests.
-/

module

public import Recursion.Record.Read
public import Recursion.Prepare.Correct
public import LeanVM.Wire.ReadWrite
public import LeanVM.Protocol.Compile.Rom.Encoding
public import LeanVM.Protocol.Extraction.Fast.Unpad
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# The reader reads the list

* `capKey_eq`, `capacityKey_cap8`: the reader's capacity is `capacityKey`, which determines the
  capacity lanes;
* `rateXorFast_eq`, `lanesBytes_eq`: the reader's rate XOR and bytes of lanes;
* `sortFirst_callEntries`: the sorted entries are the answer table's (`answerTable`), with their
  capacities; a binary search in them finds the first call of the record of a capacity;
* `walkLanes_eq`: the reader's walk is the chain of `chainLanes`;
* `chainInputFast_eq`: the input a chain spells, read off its lanes, is `chainInput`'s;
* **`readPairs_fst`**: the pairs' inputs are the list read off the record (`recordList`);
* **`readPairs_eq`**: where every forward call of the record is answered by Keccak-f[1600], the
  pairs are the list's inputs, each with its keyed digest under the seed: the chain's last answer is
  the sponge of the input's blocks from the key's state.
-/

namespace Recursion.Record

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Extraction.Fast Recursion.Salted
open Recursion.Prepare Recursion.ErasureTree Recursion.TreeProgram

public section

/-! ## Capacities -/

theorem lane_toArray (s : KeccakState) (i : ℕ) : s.toArray.getD i 0 = Keccak.lane s i := rfl

theorem range_eight : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

theorem capKey_eq (s : KeccakState) : capKey s = capacityKey s := by
  unfold capKey capacityKey
  simp only [lane_toArray]
  rw [range_eight]
  simp only [List.map_cons, List.map_nil, hornerKey]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.shiftLeft_eq]
  generalize (2 : ℕ) ^ 64 = B
  ring

/-- **Digits below the base determine the number**, for lists of one length. -/
theorem ofDigits_inj {b : ℕ} (hb : 0 < b) : ∀ {L L' : List ℕ}, L.length = L'.length →
    (∀ d ∈ L, d < b) → (∀ d ∈ L', d < b) → Nat.ofDigits b L = Nat.ofDigits b L' → L = L'
  | [], [], _, _, _, _ => rfl
  | a :: L, a' :: L', hl, h, h', he => by
    simp only [Nat.ofDigits_cons] at he
    have ha := h a List.mem_cons_self
    have ha' := h' a' List.mem_cons_self
    have h1 : a = a' := by
      have := congrArg (· % b) he
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
    have h2 : Nat.ofDigits b L = Nat.ofDigits b L' := by
      subst h1
      have := congrArg (· / b) he
      simpa [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt ha] using this
    rw [h1, ofDigits_inj hb (by simpa using hl) (fun d hd ↦ h d (List.mem_cons_of_mem _ hd))
      (fun d hd ↦ h' d (List.mem_cons_of_mem _ hd)) h2]

/-- **The capacity as a number determines the capacity lanes**, lanes `17` to `24`. -/
theorem capacityKey_lane {s x : KeccakState} (h : capacityKey s = capacityKey x) (i : ℕ)
    (hi : 17 ≤ i) : Keccak.lane s i = Keccak.lane x i := by
  have hL := ofDigits_inj (b := 2 ^ 64) (by positivity) (by simp)
    (fun d hd ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hd
      exact (Keccak.lane s (17 + j)).toNat_lt)
    (fun d hd ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hd
      exact (Keccak.lane x (17 + j)).toNat_lt) h
  by_cases h25 : i < 25
  · have := congrArg (fun l : List ℕ ↦ l[i - 17]?) hL
    simp only [List.getElem?_map, List.getElem?_range (show i - 17 < 8 by omega),
      Option.map_some, Option.some.injEq, show 17 + (i - 17) = i by omega] at this
    exact UInt64.toNat_inj.mp this
  · simp [Keccak.lane, Array.getD, show ¬ i < 25 from h25]

/-! ## Rates and bytes -/

theorem rateXorFast_eq (s x : KeccakState) : rateXorFast s x = rateXor s x := by
  simp only [rateXorFast, rateXor, lane_toArray, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append]

theorem lanesBytes_eq : ∀ ws : List UInt64, lanesBytes ws = ws.flatMap wordBytes
  | [] => rfl
  | w :: ws => by
    rw [lanesBytes, lanesBytes_eq ws, List.flatMap_cons]
    rfl

/-- **The block from the state `s` to the input `x`**: the bytes of the rate of `x` XOR the rate
of `s`. -/
@[expose] def blockFrom (s x : KeccakState) : Bytes := (rateXor s x).flatMap wordBytes

theorem length_lanesBytes : ∀ ws : List UInt64, (lanesBytes ws).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by rw [lanesBytes]; simp only [List.length_cons, length_lanesBytes ws]; ring

theorem length_blockFrom (s x : KeccakState) : (blockFrom s x).length = 136 := by
  rw [blockFrom, ← lanesBytes_eq, length_lanesBytes]
  simp [rateXor]

/-- **The block and the state before it give the input**, where the two have one capacity. -/
theorem xorBlock_blockFrom {s x : KeccakState} (hc : capacityKey s = capacityKey x) :
    xorBlock s (blockFrom s x) = x := by
  apply Vector.ext
  intro i hi
  rw [← LeanVM.Rpm.lane_eq_getElem _ _ hi, ← LeanVM.Rpm.lane_eq_getElem _ _ hi]
  by_cases h17 : i < 17
  · rw [xorBlock, LeanVM.Protocol.Compile.Rom.lane_ofFn _ _ hi]
    simp only [h17, ↓reduceIte]
    have hw := LeanVM.Wire.lanes_flatMap_wordBytes [] (rateXor s x)
    rw [List.append_nil] at hw
    have hi' := congrArg (fun l : List UInt64 ↦ l[i]?) hw
    simp only [rateXor, List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_range h17, Option.map_some] at hi'
    have hl : littleEndianLane (blockFrom s x) i = Keccak.lane s i ^^^ Keccak.lane x i := by
      simpa [blockFrom, rateXor] using hi'
    rw [hl, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  · rw [xorBlock, LeanVM.Protocol.Compile.Rom.lane_ofFn _ _ hi]
    simp only [h17, ↓reduceIte]
    exact capacityKey_lane hc i (by omega)

/-! ## The answer table -/

section Table

variable {β : Type}

theorem lookup_cons' (x : ℕ × β) (l : List (ℕ × β)) (k : ℕ) :
    lookup (x :: l) k = if x.1 = k then some x.2 else lookup l k := lookup_cons x l k

theorem lookup_cons_self (x : ℕ × β) (l : List (ℕ × β)) : lookup (x :: l) x.1 = some x.2 := by
  rw [lookup_cons']; simp

theorem lookup_cons_ne {x : ℕ × β} (l : List (ℕ × β)) {k : ℕ} (h : x.1 ≠ k) :
    lookup (x :: l) k = lookup l k := by
  rw [lookup_cons']; simp [h]

theorem lookup_append (a b : List (ℕ × β)) (k : ℕ) :
    lookup (a ++ b) k = (lookup a k).or (lookup b k) := by
  induction a with
  | nil => simp [lookup_nil]
  | cons x a ih =>
    rw [List.cons_append, lookup_cons', lookup_cons', ih]
    split <;> simp

theorem lookup_none_of_lt {x : ℕ × β} {l : List (ℕ × β)} (h : Ascending (x :: l)) :
    lookup l x.1 = none := by
  apply lookup_eq_none
  intro e he hk
  have := List.rel_of_pairwise_cons h he
  rw [hk] at this
  exact absurd this (by simp)

theorem lt_of_ascending {x e : ℕ × β} {l : List (ℕ × β)} (h : Ascending (x :: l)) (he : e ∈ l) :
    x.1 < e.1 := by
  have := List.rel_of_pairwise_cons h he
  exact Nat.compare_eq_lt.mp this

theorem lookup_none_of_le {x : ℕ × β} {l : List (ℕ × β)} (h : Ascending (x :: l)) {k : ℕ}
    (hk : k < x.1) : lookup (x :: l) k = none := by
  rw [lookup_cons_ne _ (by omega)]
  apply lookup_eq_none
  intro e he hek
  have := lt_of_ascending h he
  omega

/-- **Ascending lists with the same lookups are equal.** -/
theorem ascending_ext : ∀ {a b : List (ℕ × β)}, Ascending a → Ascending b →
    (∀ k, lookup a k = lookup b k) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by
    have := h y.1
    rw [lookup_nil, lookup_cons_self] at this
    cases this
  | x :: a, [], _, _, h => by
    have := h x.1
    rw [lookup_nil, lookup_cons_self] at this
    cases this
  | x :: a, y :: b, ha, hb, h => by
    have hxy : x.1 = y.1 := by
      rcases Nat.lt_trichotomy x.1 y.1 with hl | he | hl
      · have := h x.1
        rw [lookup_none_of_le hb hl, lookup_cons_self] at this
        cases this
      · exact he
      · have := h y.1
        rw [lookup_none_of_le ha hl, lookup_cons_self] at this
        cases this
    have hv : x.2 = y.2 := by
      have := h x.1
      rw [lookup_cons_self, hxy, lookup_cons_self] at this
      exact Option.some.inj this
    have htail : a = b := ascending_ext (List.Pairwise.of_cons ha) (List.Pairwise.of_cons hb)
      (fun k ↦ by
        by_cases hk : k = x.1
        · subst hk
          rw [lookup_none_of_lt ha, hxy, lookup_none_of_lt hb]
        · have := h k
          rwa [lookup_cons_ne _ (Ne.symm hk), lookup_cons_ne _ (by rw [← hxy]; exact Ne.symm hk)]
            at this)
    rw [Prod.ext hxy hv, htail]

end Table

theorem mergeFirst_eq : ∀ a b : List TableEntry, mergeFirst a b = mergeNewer a b
  | [], b => by simp [mergeFirst, mergeNewer]
  | x :: a, [] => by simp [mergeFirst, mergeNewer]
  | x :: a, y :: b => by
    rw [mergeFirst, mergeNewer]
    rcases Nat.lt_trichotomy x.1 y.1 with h | h | h
    · simp only [h, ↓reduceIte, Nat.compare_eq_lt.mpr h, mergeFirst_eq a (y :: b)]
    · simp [h, mergeFirst_eq a b]
    · simp only [show ¬ x.1 < y.1 by omega, show x.1 ≠ y.1 by omega, ↓reduceIte,
        Nat.compare_eq_gt.mpr h, mergeFirst_eq (x :: a) b]
termination_by a b => a.length + b.length

theorem lookup_mergeFirst {a b : List TableEntry} (ha : Ascending a) (k : ℕ) :
    lookup (mergeFirst a b) k = lookup (a ++ b) k := by
  rw [mergeFirst_eq, lookup_mergeNewer ha, lookup_append]

theorem mergePairs_spec : ∀ rs : List (List TableEntry), (∀ r ∈ rs, Ascending r) →
    (∀ r ∈ mergePairs rs, Ascending r) ∧ ∀ k, lookup (mergePairs rs).flatten k = lookup rs.flatten k
  | a :: b :: rest, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨ih1, ih2⟩ := mergePairs_spec rest h.2.2
    refine ⟨?_, fun k ↦ ?_⟩
    · simp only [mergePairs, List.mem_cons, forall_eq_or_imp]
      exact ⟨by rw [mergeFirst_eq]; exact ascending_mergeNewer h.1 h.2.1, ih1⟩
    · simp only [mergePairs, List.flatten_cons, lookup_append, lookup_mergeFirst h.1, ih2,
        Option.or_assoc]
  | [], _ => by simp [mergePairs]
  | [r], h => by simpa [mergePairs] using h

theorem length_mergePairs : ∀ rs : List (List TableEntry),
    (mergePairs rs).length = (rs.length + 1) / 2
  | a :: b :: rest => by
    simp only [mergePairs, List.length_cons, length_mergePairs rest]
    omega
  | [] => rfl
  | [r] => by simp [mergePairs]

theorem mergeRuns_spec : ∀ (n : ℕ) (rs : List (List TableEntry)), (∀ r ∈ rs, Ascending r) →
    (rs.length ≤ n + 1 → Ascending (mergeRuns n rs)) ∧
      ∀ k, lookup (mergeRuns n rs) k = lookup rs.flatten k
  | _, [], _ => by simp [mergeRuns, Ascending, lookup_nil]
  | _, [r], h => by simpa [mergeRuns] using h
  | 0, a :: b :: rest, _ => by
    refine ⟨fun hl ↦ ?_, fun k ↦ rfl⟩
    simp at hl
  | n + 1, a :: b :: rest, h => by
    obtain ⟨h1, h2⟩ := mergePairs_spec (a :: b :: rest) h
    obtain ⟨i1, i2⟩ := mergeRuns_spec n _ h1
    refine ⟨fun hl ↦ i1 ?_, fun k ↦ ?_⟩
    · rw [length_mergePairs]
      simp only [List.length_cons] at hl ⊢
      omega
    · show lookup (mergeRuns n (mergePairs (a :: b :: rest))) k = _
      rw [i2, h2]

theorem singletons_ascending (l : List TableEntry) : ∀ r ∈ l.map (fun e ↦ [e]), Ascending r := by
  intro r hr
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
  simp [Ascending]

theorem ascending_sortFirst (l : List TableEntry) : Ascending (sortFirst l) :=
  (mergeRuns_spec l.length _ (singletons_ascending l)).1 (by simp)

theorem lookup_sortFirst (l : List TableEntry) (k : ℕ) : lookup (sortFirst l) k = lookup l k := by
  rw [sortFirst, (mergeRuns_spec l.length _ (singletons_ascending l)).2]
  congr 1
  induction l with
  | nil => rfl
  | cons e l ih => simp [ih]

/-- **An entry of a forward call**: its answer's capacity, its input's capacity, its input and its
answer. -/
@[expose] def entryOf (c : KeccakState × KeccakState) : TableEntry :=
  (capacityKey c.2, capacityKey c.1, c.1, c.2)

theorem callEntries_eq : ∀ record : PermutationTranscript,
    callEntries record = (forwardCalls record).map entryOf
  | [] => rfl
  | (.forward x, y) :: r => by
    simp only [callEntries, forwardCalls, List.map_cons, callEntries_eq r, entryOf, capKey_eq]
  | (.inverse _, _) :: r => by simp only [callEntries, forwardCalls, callEntries_eq r]

theorem lookup_map_entryOf (calls : List (KeccakState × KeccakState)) (k : ℕ) :
    lookup (calls.map entryOf) k =
      ((calls.find? fun c ↦ capacityKey c.2 = k)).map fun c ↦ (entryOf c).2 := by
  induction calls with
  | nil => rfl
  | cons c calls ih =>
    rw [List.map_cons, lookup_cons', ih, List.find?_cons]
    by_cases h : capacityKey c.2 = k <;> simp [entryOf, h]

theorem sorted_capacities (calls : List (KeccakState × KeccakState)) :
    ((calls.map fun c ↦ capacityKey c.2).dedup.mergeSort).Pairwise (· < ·) := by
  have hs := List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (calls.map fun c ↦ capacityKey c.2).dedup
  have hn : ((calls.map fun c ↦ capacityKey c.2).dedup.mergeSort).Nodup :=
    (List.mergeSort_perm _ _).symm.nodup_iff.mp (List.nodup_dedup _)
  refine (hs.and hn).imp ?_
  intro a b ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1
  omega

/-- **The sorted entries are the answer table's.** -/
theorem sortFirst_callEntries (record : PermutationTranscript) :
    sortFirst (callEntries record) = (answerTable (forwardCalls record)).map entryOf := by
  set calls := forwardCalls record
  set ks := (calls.map fun c ↦ capacityKey c.2).dedup.mergeSort
  have hks : ∀ k ∈ ks, ∃ c, calls.find? (fun c ↦ capacityKey c.2 = k) = some c := by
    intro k hk
    have : k ∈ calls.map fun c ↦ capacityKey c.2 := by
      have := (List.mergeSort_perm _ (fun a b : ℕ ↦ decide (a ≤ b))).mem_iff.mp hk
      exact List.mem_dedup.mp this
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp this
    exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨c, hc, by simp⟩)
  -- the answer table's entries in increasing order of capacity, with their lookups
  have key : ∀ (ks' : List ℕ), ks'.Pairwise (· < ·) → (∀ k ∈ ks', ∃ c,
      calls.find? (fun c ↦ capacityKey c.2 = k) = some c) →
      Ascending ((ks'.filterMap fun k ↦ calls.find? fun c ↦ capacityKey c.2 = k).map entryOf) ∧
      ∀ k, lookup ((ks'.filterMap fun k ↦ calls.find? fun c ↦ capacityKey c.2 = k).map entryOf) k =
        if k ∈ ks' then ((calls.find? fun c ↦ capacityKey c.2 = k)).map fun c ↦ (entryOf c).2
        else none := by
    intro ks'
    induction ks' with
    | nil => intro _ _; exact ⟨by simp [Ascending], fun k ↦ by simp [lookup_nil]⟩
    | cons k₀ ks' ih =>
      intro hp hall
      obtain ⟨c₀, hc₀⟩ := hall k₀ List.mem_cons_self
      have hk₀ : capacityKey c₀.2 = k₀ := by
        have := List.find?_some hc₀
        simpa using this
      obtain ⟨ha, hl⟩ := ih (List.Pairwise.of_cons hp)
        (fun k hk ↦ hall k (List.mem_cons_of_mem _ hk))
      rw [List.filterMap_cons, hc₀]
      dsimp only
      refine ⟨?_, fun k ↦ ?_⟩
      · rw [List.map_cons]
        refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, ha⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
        obtain ⟨k, hk, hck⟩ := List.mem_filterMap.mp hc
        have hkc : capacityKey c.2 = k := by
          have := List.find?_some hck
          simpa using this
        have := List.rel_of_pairwise_cons hp hk
        simp only [entryOf, hk₀, hkc]
        exact Nat.compare_eq_lt.mpr this
      · rw [List.map_cons, lookup_cons', hl k]
        by_cases hk : k₀ = k
        · subst hk
          have hn : k₀ ∉ ks' := fun h ↦ by
            have := List.rel_of_pairwise_cons hp h
            omega
          simp [entryOf, hk₀, hc₀]
        · simp only [entryOf, hk₀, hk, ↓reduceIte, List.mem_cons]
          by_cases h' : k ∈ ks' <;> simp [h', Ne.symm hk]
  obtain ⟨hasc, hlook⟩ := key ks (sorted_capacities calls) hks
  apply ascending_ext (ascending_sortFirst _) hasc
  intro k
  rw [lookup_sortFirst, callEntries_eq, lookup_map_entryOf, hlook]
  split
  · rfl
  · next hk =>
    have : calls.find? (fun c ↦ capacityKey c.2 = k) = none := by
      rw [List.find?_eq_none]
      intro c hc hck
      apply hk
      have : k ∈ (calls.map fun c ↦ capacityKey c.2).dedup :=
        List.mem_dedup.mpr (List.mem_map.mpr ⟨c, hc, by simpa using hck⟩)
      exact (List.mergeSort_perm _ (fun a b : ℕ ↦ decide (a ≤ b))).mem_iff.mpr this
    rw [this]
    rfl

/-! ## The chains -/

theorem searchPos_spec (t : Array TableEntry) (k : ℕ) : ∀ lo hi j : ℕ,
    searchPos t k lo hi = some j → ∃ e, t[j]? = some e ∧ e.1 = k := by
  intro lo hi
  induction h : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    intro j hj
    rw [searchPos] at hj
    by_cases hlh : lo < hi
    · simp only [hlh, ↓reduceIte] at hj
      rcases ht : t[(lo + hi) / 2]? with _ | e
      · rw [ht] at hj; cases hj
      · rw [ht] at hj
        dsimp only at hj
        split at hj
        · exact ih _ (by omega) _ _ rfl j hj
        · split at hj
          · next hk => cases hj; exact ⟨e, ht, hk⟩
          · exact ih _ (by omega) _ _ rfl j hj
    · simp [hlh] at hj

theorem searchPos_none (t : Array TableEntry) (k : ℕ) : ∀ lo hi : ℕ,
    searchPos t k lo hi = none → searchIn t k lo hi = none := by
  intro lo hi
  induction h : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    intro hn
    rw [searchPos] at hn
    rw [searchIn]
    by_cases hlh : lo < hi
    · simp only [hlh, ↓reduceIte] at hn ⊢
      rcases ht : t[(lo + hi) / 2]? with _ | e
      · rfl
      · rw [ht] at hn
        dsimp only at hn ⊢
        rcases Nat.lt_trichotomy e.1 k with hk | hk | hk
        · simp only [hk, ↓reduceIte, Nat.compare_eq_lt.mpr hk] at hn ⊢
          exact ih _ (by omega) _ _ rfl hn
        · simp [hk] at hn
        · simp only [show ¬ e.1 < k by omega, show e.1 ≠ k by omega, ↓reduceIte,
            Nat.compare_eq_gt.mpr hk] at hn ⊢
          exact ih _ (by omega) _ _ rfl hn
    · simp only [hlh, ↓reduceIte]

/-- **The table of a record's entries.** -/
abbrev tableOf (record : PermutationTranscript) : List TableEntry := sortFirst (callEntries record)

theorem lookup_tableOf (record : PermutationTranscript) (k : ℕ) :
    lookup (tableOf record) k =
      ((forwardCalls record).find? fun c ↦ capacityKey c.2 = k).map fun c ↦ (entryOf c).2 := by
  rw [lookup_sortFirst, callEntries_eq, lookup_map_entryOf]

/-- **An entry of the table at a position has the lookup of its key.** -/
theorem lookup_of_getElem {l : List TableEntry} (hl : Ascending l) {j : ℕ} {e : TableEntry}
    (he : l[j]? = some e) : lookup l e.1 = some e.2 := by
  induction l generalizing j with
  | nil => simp at he
  | cons x l ih =>
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      exact lookup_cons_self _ _
    · simp only [List.getElem?_cons_succ] at he
      have hx : x.1 < e.1 := lt_of_ascending hl (List.mem_of_getElem? he)
      rw [lookup_cons_ne _ (by omega)]
      exact ih (List.Pairwise.of_cons hl) he

/-- **The reader's chain is the chain**: at the table's entry at a position, with the parents of the
table's entries, the chain from the key's state to the entry's input is `chainLanes`. -/
theorem chainAt_eq (record : PermutationTranscript) (st : KeccakState) :
    let l := tableOf record
    let t := l.toArray
    let par := (l.map (parentOf t (capacityKey st))).toArray
    ∀ (n i : ℕ) (e : TableEntry), l[i]? = some e →
      chainAt t par st n i = chainLanes (forwardCalls record) st n e.2.2.1 := by
  intro l t par n
  have hasc : Ascending l := ascending_sortFirst _
  induction n with
  | zero => intro i e _; rfl
  | succ n ih =>
    intro i e he
    have hte : t[i]? = some e := by simpa [t] using he
    have hpe : par[i]? = some (parentOf t (capacityKey st) e) := by
      simp [par, he]
    rw [chainAt, hte, hpe, chainLanes]
    have hek : e.2.1 = capacityKey e.2.2.1 := by
      obtain ⟨c, -, hc⟩ : ∃ c ∈ answerTable (forwardCalls record), entryOf c = e := by
        have hmem := List.mem_of_getElem? he
        rw [show l = tableOf record from rfl, tableOf, sortFirst_callEntries] at hmem
        exact List.mem_map.mp hmem
      rw [← hc]; rfl
    unfold parentOf
    by_cases hk : capacityKey e.2.2.1 = capacityKey st
    · simp only [hek, hk, ↓reduceIte, rateXorFast_eq]
    · simp only [hek, hk, ↓reduceIte]
      rcases hs : searchPos t (capacityKey e.2.2.1) 0 t.size with _ | j
      · have hn := searchPos_none t _ 0 t.size hs
        rw [searchIn_eq t (by simpa [t] using hasc)] at hn
        simp only [t] at hn
        rw [lookup_tableOf] at hn
        have hf := Option.map_eq_none_iff.mp hn
        simp [hf]
      · obtain ⟨f, hf, hfk⟩ := searchPos_spec t _ 0 t.size j hs
        have hfl : l[j]? = some f := by simpa [t] using hf
        have hlk := lookup_of_getElem hasc hfl
        rw [hfk, lookup_tableOf] at hlk
        obtain ⟨c, hc, hcf⟩ := Option.map_eq_some_iff.mp hlk
        simp only [Option.map_some, hf]
        rw [ih j f hfl, hc]
        simp only [Option.bind_some]
        have hc2 : capacityKey c.2 = capacityKey e.2.2.1 := by simpa using List.find?_some hc
        have : f = entryOf c := Prod.ext (by simp [entryOf, hc2, hfk]) hcf.symm
        subst this
        simp [entryOf, rateXorFast_eq]

/-! ## The input a chain spells -/

theorem lanesBytes_append : ∀ a b : List UInt64, lanesBytes (a ++ b) = lanesBytes a ++ lanesBytes b
  | [], _ => rfl
  | w :: a, b => by rw [List.cons_append, lanesBytes, lanesBytes, lanesBytes_append a b]; rfl

theorem lanesBytes_take : ∀ (L : List UInt64) (k : ℕ),
    (lanesBytes L).take (8 * k) = lanesBytes (L.take k)
  | [], _ => by simp [lanesBytes]
  | _ :: _, 0 => by simp [lanesBytes]
  | w :: L, k + 1 => by
    rw [List.take_succ_cons, lanesBytes, lanesBytes, show 8 * (k + 1) = 8 * k + 8 by ring]
    simp only [List.take_succ_cons, lanesBytes_take L k]

theorem lanesBytes_drop : ∀ (L : List UInt64) (k : ℕ),
    (lanesBytes L).drop (8 * k) = lanesBytes (L.drop k)
  | [], _ => by simp [lanesBytes]
  | _ :: _, 0 => by simp
  | w :: L, k + 1 => by
    rw [List.drop_succ_cons, lanesBytes, show 8 * (k + 1) = 8 * k + 8 by ring]
    simp only [List.drop_succ_cons, lanesBytes_drop L k]

theorem lanesBytes_inj {a b : List UInt64} (h : lanesBytes a = lanesBytes b) : a = b := by
  have hl : a.length = b.length := by
    have := congrArg List.length h
    rw [length_lanesBytes, length_lanesBytes] at this
    omega
  have ha := LeanVM.Wire.lanes_flatMap_wordBytes [] a
  have hb := LeanVM.Wire.lanes_flatMap_wordBytes [] b
  rw [List.append_nil, ← lanesBytes_eq] at ha hb
  rw [← ha, ← hb, h, hl]

/-- **The bytes after a message of `n < 136` bytes** in its padded last block. -/
@[expose] def padTail (n : ℕ) : Bytes :=
  ((List.replicate (136 - n) (0 : UInt8)).modify 0 (· ^^^ 0x01)).modify (135 - n) (· ^^^ 0x80)

theorem padBlock_eq (rem : Bytes) (h : rem.length < 136) :
    padBlock rem = rem ++ padTail rem.length := by
  apply List.ext_getElem
  · simp [padBlock, padTail, rate]
  · intro i h1 h2
    simp only [padBlock, padTail, rate, padFirst, padLast, List.getElem_modify, List.getElem_append,
      List.getElem_replicate]
    split_ifs <;> first | omega | rfl

/-- **The padding of the bytes of `k` lanes**, for `k` lanes leaving `8`, `14` or `13` lanes in the
last block: the bytes of the lanes and of their padding's lanes. -/
theorem keccakPadded_lanes (M : List UInt64) {q r : ℕ} (hM : M.length = 17 * q + r)
    (hr : r = 8 ∨ r = 14 ∨ r = 13) :
    keccakPadded (lanesBytes M) = lanesBytes (M ++ padLanes (17 - r)) := by
  have hlen : (lanesBytes M).length = 8 * M.length := length_lanesBytes M
  have hq : 136 * ((lanesBytes M).length / 136) = 8 * (17 * q) := by
    rw [hlen, hM]
    rcases hr with rfl | rfl | rfl <;> omega
  unfold keccakPadded
  rw [show rate = 136 from rfl, hq, lanesBytes_take, lanesBytes_drop]
  have hd : (M.drop (17 * q)).length = r := by rw [List.length_drop]; omega
  rw [padBlock_eq _ (by rw [length_lanesBytes, hd]; rcases hr with rfl | rfl | rfl <;> omega),
    length_lanesBytes, hd]
  have ht : padTail (8 * r) = lanesBytes (padLanes (17 - r)) := by
    rcases hr with rfl | rfl | rfl <;> decide
  rw [ht, ← List.append_assoc, ← lanesBytes_append, ← lanesBytes_append, List.take_append_drop,
    lanesBytes_append]

theorem unpadded_iff (bs m : Bytes) : keccakUnpadded bs = some m ↔ keccakPadded m = bs := by
  rw [← keccakUnpaddedFast_eq, keccakUnpaddedFast]
  constructor
  · intro h
    split at h
    · next h' => cases h; exact h'
    · cases h
  · intro h
    have hs : Common.stripPad bs = m := by rw [← h, stripPad_keccakPadded]
    simp only [hs, h, ↓reduceIte]

theorem chainInput_eq_some {lanes : List UInt64} {m : Bytes} :
    chainInput lanes = some m ↔ keccakPadded m = lanesBytes lanes ∧
      (m.length = 64 ∨ m.length = 384 ∨ m.length = 512) := by
  rw [chainInput, Option.filter_eq_some_iff, unpadded_iff, lanesBytes_eq]
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- **The input a chain spells, read off its lanes, is `chainInput`'s.** -/
theorem chainInputFast_eq (L : List UInt64) : (chainInputFast L).map Prod.fst = chainInput L := by
  -- `chainInput` gives an input only at `17`, `51` or `68` lanes
  have hshape : ∀ m, chainInput L = some m →
      (L.length = 17 ∧ m.length = 64) ∨ (L.length = 51 ∧ m.length = 384) ∨
        (L.length = 68 ∧ m.length = 512) := by
    intro m hm
    obtain ⟨hp, hl⟩ := chainInput_eq_some.mp hm
    have h1 := congrArg List.length hp
    rw [length_keccakPadded, length_lanesBytes] at h1
    rcases hl with h | h | h <;> rw [h] at h1 <;> omega
  -- at `n` lanes, of which `k` the message's
  have hcase : ∀ (k q r : ℕ), L.length = 17 * (q + 1) → k = 17 * q + r →
      (r = 8 ∨ r = 14 ∨ r = 13) → (8 * k = 64 ∨ 8 * k = 384 ∨ 8 * k = 512) →
      Option.map Prod.fst (if L.drop k == padLanes (L.length - k) then
        some (lanesBytes (L.take k), 8 * k) else none) = chainInput L := by
    intro k q r hn hk hr hk8
    have hlk : (L.take k).length = 17 * q + r := by rw [List.length_take]; omega
    have hj : L.length - k = 17 - r := by omega
    split
    · next h =>
      rw [beq_iff_eq] at h
      simp only [Option.map_some]
      symm
      refine chainInput_eq_some.mpr ⟨?_, ?_⟩
      · rw [keccakPadded_lanes _ hlk hr, ← hj, ← h, List.take_append_drop]
      · rw [length_lanesBytes, hlk]
        omega
    · next h =>
      simp only [Option.map_none]
      symm
      rcases hm : chainInput L with _ | m
      · rfl
      · exfalso
        apply h
        obtain ⟨hp, -⟩ := chainInput_eq_some.mp hm
        have hml : m.length = 8 * k := by
          rcases hshape m hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            rcases hr with rfl | rfl | rfl <;> omega
        have hmt : m = lanesBytes (L.take k) := by
          rw [← lanesBytes_take, ← hml, ← hp, keccakPadded_take_length]
        rw [hmt, keccakPadded_lanes _ hlk hr] at hp
        have := lanesBytes_inj hp
        rw [beq_iff_eq, hj]
        have hd := congrArg (List.drop k) this
        rw [List.drop_append_of_le_length (by rw [List.length_take]; omega),
          List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.nil_append] at hd
        exact hd.symm
  unfold chainInputFast
  dsimp only
  by_cases h17 : L.length = 17
  · have := hcase 8 0 8 (by omega) rfl (by omega) (by omega)
    simpa [h17] using this
  by_cases h51 : L.length = 51
  · have := hcase 48 2 14 (by omega) rfl (by omega) (by omega)
    simpa [h51] using this
  by_cases h68 : L.length = 68
  · have := hcase 64 3 13 (by omega) rfl (by omega) (by omega)
    simpa [h68] using this
  simp only [h17, h51, h68, ↓reduceIte, Option.map_none]
  rcases hm : chainInput L with _ | m
  · rfl
  · rcases hshape m hm with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> contradiction

theorem ite_of_true {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_of_false {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- **The length the reader gives with an input is the input's.** -/
theorem chainInputFast_length {L : List UInt64} {p : Bytes × ℕ} (h : chainInputFast L = some p) :
    p.2 = p.1.length := by
  unfold chainInputFast at h
  dsimp only at h
  have key : ∀ k, k ≤ L.length → ∀ j, (if (L.drop k == padLanes j) = true then
      some (lanesBytes (L.take k), 8 * k) else none) = some p → p.2 = p.1.length := by
    intro k hk j hs
    by_cases hb : (L.drop k == padLanes j) = true
    · rw [ite_of_true hb, Option.some.injEq] at hs
      subst hs
      rw [length_lanesBytes, List.length_take]
      simp only
      omega
    · rw [ite_of_false hb] at hs
      cases hs
  by_cases h17 : L.length = 17
  · rw [ite_of_true h17, ite_of_false (by decide)] at h
    exact key 8 (by omega) _ h
  by_cases h51 : L.length = 51
  · rw [ite_of_false h17, ite_of_true h51, ite_of_false (by decide)] at h
    exact key 48 (by omega) _ h
  by_cases h68 : L.length = 68
  · rw [ite_of_false h17, ite_of_false h51, ite_of_true h68, ite_of_false (by decide)] at h
    exact key 64 (by omega) _ h
  rw [ite_of_false h17, ite_of_false h51, ite_of_false h68, ite_of_true rfl] at h
  cases h

theorem chainInputFast_eq_some {L : List UInt64} {p : Bytes × ℕ} (h : chainInputFast L = some p) :
    chainInput L = some p.1 ∧ p.2 = p.1.length := by
  refine ⟨?_, chainInputFast_length h⟩
  rw [← chainInputFast_eq, h]
  rfl

theorem chainInputFast_eq_none {L : List UInt64} (h : chainInputFast L = none) :
    chainInput L = none := by
  rw [← chainInputFast_eq, h]
  rfl

/-! ## The reading -/

/-- **The triple read off a call** of the answer table: the input its chain spells, the digest of
its answer, the input's length. -/
@[expose] def tripleOf (calls : List (KeccakState × KeccakState)) (st : KeccakState)
    (c : KeccakState × KeccakState) : Option (Bytes × Digest × ℕ) :=
  ((chainLanes calls st 4 c.1).bind chainInput).map fun m ↦ (m, digestOf c.2, m.length)

theorem readFrom_eq (record : PermutationTranscript) (st : KeccakState) :
    let l := tableOf record
    let t := l.toArray
    let par := (l.map (parentOf t (capacityKey st))).toArray
    ∀ i, i ≤ l.length → readFrom t par st i (l.drop i) =
      (l.drop i).filterMap fun e ↦ tripleOf (forwardCalls record) st (e.2.2.1, e.2.2.2) := by
  intro l t par i hi
  induction h : l.length - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rcases hd : l.drop i with _ | ⟨e, rest⟩
    · rfl
    · have he : l[i]? = some e := by
        rw [← List.head?_drop, hd]; rfl
      have hrest : l.drop (i + 1) = rest := by
        rw [← List.drop_drop, hd]; rfl
      have hlt : i < l.length := by
        rcases List.getElem?_eq_some_iff.mp he with ⟨hlt, -⟩; exact hlt
      rw [readFrom, List.filterMap_cons, chainAt_eq record st 4 i e he, tripleOf, ← hrest,
        ih _ (by omega) (i + 1) (by omega) rfl]
      rcases hX : (chainLanes (forwardCalls record) st 4 e.2.2.1).bind chainInputFast with _ | m
      · have : (chainLanes (forwardCalls record) st 4 e.2.2.1).bind chainInput = none := by
          rcases hc : chainLanes (forwardCalls record) st 4 e.2.2.1 with _ | lanes
          · rfl
          · rw [hc, Option.bind_some] at hX
            simpa using chainInputFast_eq_none hX
        simp [this]
      · obtain ⟨lanes, hl, hm⟩ := Option.bind_eq_some_iff.mp hX
        obtain ⟨h1, h2⟩ := chainInputFast_eq_some hm
        simp only [hl, Option.bind_some, h1, Option.map_some, h2]

/-- **The triples read off a record**: for each call of the answer table, the input its chain
spells with the digest of the call's answer and the input's length. -/
theorem readTriples_eq_map (st : KeccakState) (record : PermutationTranscript) :
    readTriples st record =
      (answerTable (forwardCalls record)).filterMap (tripleOf (forwardCalls record) st) := by
  have h := readFrom_eq record st 0 (Nat.zero_le _)
  simp only [List.drop_zero] at h
  have hr : readTriples st record = readFrom (tableOf record).toArray
      ((tableOf record).map (parentOf (tableOf record).toArray (capacityKey st))).toArray st 0
      (tableOf record) := by
    unfold readTriples
    rw [capKey_eq]
  rw [hr, h, tableOf, sortFirst_callEntries, List.filterMap_map]
  exact congrArg (List.filterMap · _) (funext fun c ↦ by
    simp only [Function.comp_apply, entryOf, Prod.mk.eta])

/-- **The inputs read off a record are the list read off it.** -/
theorem readTriples_fst (seed : Digest) (record : PermutationTranscript) :
    (readTriples (keyStateUnder seed) record).map (·.1) = recordList seed record := by
  rw [readTriples_eq_map, List.map_filterMap]
  unfold recordList
  dsimp only
  refine congrArg (List.filterMap · _) (funext fun c ↦ ?_)
  simp only [tripleOf, Option.map_map, Function.comp_def, Option.map_id']

/-! ## The digests -/

theorem spongeWith_append (f : KeccakState → KeccakState) (st : KeccakState)
    (a : List (List UInt8)) (b : List UInt8) :
    spongeWith f st (a ++ [b]) = f (xorBlock (spongeWith f st a) b) := by
  rw [spongeWith, List.foldl_append, List.foldl_cons, List.foldl_nil, xorBlockArr_eq]
  rfl

/-- **A chain's lanes are the blocks of a sponge**: where every call of `calls` is answered by
Keccak-f[1600], the lanes of a chain from `st` to `x` are the bytes of some whole blocks and of the
block from their sponge's state to `x`, which has the capacity of `x`. -/
theorem chainLanes_sponge {calls : List (KeccakState × KeccakState)}
    (hcalls : ∀ c ∈ calls, c.2 = keccakF1600 c.1) (st : KeccakState) :
    ∀ (n : ℕ) (x : KeccakState) (lanes : List UInt64), chainLanes calls st n x = some lanes →
      ∃ pre : List (List UInt8), (∀ b ∈ pre, b.length = 136) ∧
        lanesBytes lanes = pre.flatten ++ blockFrom (spongeWith keccakF1600 st pre) x ∧
        capacityKey (spongeWith keccakF1600 st pre) = capacityKey x
  | 0, _, _, h => by cases h
  | n + 1, x, lanes, h => by
    rw [chainLanes] at h
    split at h
    · next hk =>
      cases h
      exact ⟨[], by simp, by simp [blockFrom, lanesBytes_eq, spongeWith], by simp [spongeWith, hk]⟩
    · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
      have hcm := List.mem_of_find?_eq_some hc
      have hck : capacityKey c.2 = capacityKey x := by simpa using List.find?_some hc
      obtain ⟨pre, hpre, hbytes, hcap⟩ := chainLanes_sponge hcalls st n c.1 l' hl'
      refine ⟨pre ++ [blockFrom (spongeWith keccakF1600 st pre) c.1], ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hpre b hb
        · rw [List.mem_singleton.mp hb, length_blockFrom]
      · have hs : spongeWith keccakF1600 st
            (pre ++ [blockFrom (spongeWith keccakF1600 st pre) c.1]) = c.2 := by
          rw [spongeWith_append, xorBlock_blockFrom hcap, hcalls c hcm]
        rw [hs, lanesBytes_append, hbytes, List.flatten_append, List.flatten_singleton]
        simp only [blockFrom, lanesBytes_eq, List.append_assoc]
      · have hs : spongeWith keccakF1600 st
            (pre ++ [blockFrom (spongeWith keccakF1600 st pre) c.1]) = c.2 := by
          rw [spongeWith_append, xorBlock_blockFrom hcap, hcalls c hcm]
        rw [hs, hck]

theorem toBlocks_spec : ∀ m : Bytes,
    (toBlocks m).flatten = keccakPadded m ∧ ∀ b ∈ toBlocks m, b.length = 136 := by
  intro m
  induction h : m.length using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rw [toBlocks]
    split
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      refine ⟨?_, fun b hb ↦ ?_⟩
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, keccakPadded, rate]
        rw [show m.length / 136 = 0 by omega]
        simp
      · rw [List.mem_singleton.mp hb]
        exact LeanVM.Rpm.length_padBlock m (by omega)
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      obtain ⟨ih1, ih2⟩ := ih (m.drop 136).length (by simp only [List.length_drop]; omega)
        (m.drop 136) rfl
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rw [List.flatten_cons, ih1]
        simp only [keccakPadded, rate, List.length_drop]
        have hq : m.length / 136 = (m.length - 136) / 136 + 1 := by omega
        rw [hq, show 136 * ((m.length - 136) / 136 + 1) = 136 + 136 * ((m.length - 136) / 136) by
          ring, List.take_add, List.drop_drop, List.append_assoc]
      · rcases List.mem_cons.mp hb with rfl | hb
        · simp only [List.length_take]; omega
        · exact ih2 b hb

theorem flatten_inj {n : ℕ} (hn : 0 < n) : ∀ {a b : List (List UInt8)},
    (∀ x ∈ a, x.length = n) → (∀ x ∈ b, x.length = n) → a.flatten = b.flatten → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, hb, h => by
    have := congrArg List.length h
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at this
    have := hb y List.mem_cons_self
    omega
  | x :: a, [], ha, _, h => by
    have := congrArg List.length h
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at this
    have := ha x List.mem_cons_self
    omega
  | x :: a, y :: b, ha, hb, h => by
    rw [List.flatten_cons, List.flatten_cons] at h
    have hx := ha x List.mem_cons_self
    have hy := hb y List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hx, hy])
    rw [h1, flatten_inj hn (fun z hz ↦ ha z (List.mem_cons_of_mem _ hz))
      (fun z hz ↦ hb z (List.mem_cons_of_mem _ hz)) h2]

/-- **A chain's digest is the keyed digest of the input it spells**: where every call of `calls`
is answered by Keccak-f[1600], the answer to the input `x` of a chain of `calls` from the key's
state that spells `m` is the keyed digest of `m`. -/
theorem chain_digest {calls : List (KeccakState × KeccakState)}
    (hcalls : ∀ c ∈ calls, c.2 = keccakF1600 c.1) (seed : Digest) {n : ℕ} {x : KeccakState}
    {lanes : List UInt64} {m : Bytes} (hl : chainLanes calls (keyStateUnder seed) n x = some lanes)
    (hm : chainInput lanes = some m) :
    digestOf (keccakF1600 x) = keyedHash seed m := by
  obtain ⟨pre, hpre, hbytes, hcap⟩ := chainLanes_sponge hcalls _ n x lanes hl
  obtain ⟨hp, -⟩ := chainInput_eq_some.mp hm
  obtain ⟨hflat, hlen⟩ := toBlocks_spec m
  have hblocks : toBlocks m =
      pre ++ [blockFrom (spongeWith keccakF1600 (keyStateUnder seed) pre) x] := by
    refine flatten_inj (n := 136) (by norm_num) hlen ?_ ?_
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hpre b hb
      · rw [List.mem_singleton.mp hb, length_blockFrom]
    · rw [hflat, hp, hbytes, List.flatten_append, List.flatten_singleton]
  rw [← keyedDigest_eq, keyedDigest_eq_sponge, ← keyStateUnder_eq, hblocks, spongeWith_append,
    xorBlock_blockFrom hcap]
  rfl

/-! ## The pairs and the index -/

theorem mem_answerTable {calls : List (KeccakState × KeccakState)} {c : KeccakState × KeccakState}
    (h : c ∈ answerTable calls) : c ∈ calls := by
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp h
  exact List.mem_of_find?_eq_some hk

theorem length_answerTable_le (calls : List (KeccakState × KeccakState)) :
    (answerTable calls).length ≤ calls.length := by
  unfold answerTable
  dsimp only
  refine (List.length_filterMap_le _ _).trans ?_
  rw [List.length_mergeSort]
  exact (List.dedup_sublist _).length_le.trans (by rw [List.length_map])

theorem length_forwardCalls_le : ∀ record : PermutationTranscript,
    (forwardCalls record).length ≤ record.length
  | [] => le_rfl
  | (.forward _, _) :: r => by
    simp only [forwardCalls, List.length_cons]; have := length_forwardCalls_le r; omega
  | (.inverse _, _) :: r => by
    simp only [forwardCalls, List.length_cons]; have := length_forwardCalls_le r; omega

/-- **The list has at most one input a call of the record.** -/
theorem length_recordList_le (seed : Digest) (record : PermutationTranscript) :
    (recordList seed record).length ≤ record.length :=
  (List.length_filterMap_le _ _).trans
    ((length_answerTable_le _).trans (length_forwardCalls_le record))

/-- **The list's inputs have `64`, `384` or `512` bytes.** -/
theorem length_of_mem_recordList {seed : Digest} {record : PermutationTranscript} {m : Bytes}
    (h : m ∈ recordList seed record) : m.length = 64 ∨ m.length = 384 ∨ m.length = 512 := by
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp h
  obtain ⟨lanes, -, hm⟩ := Option.bind_eq_some_iff.mp hc
  exact (chainInput_eq_some.mp hm).2


/-- **Where the record's forward calls are answered by Keccak-f[1600], the triples are the list's
inputs, each with its keyed digest and its length.** -/
theorem readTriples_eq (seed : Digest) (record : PermutationTranscript)
    (hcalls : ∀ c ∈ forwardCalls record, c.2 = keccakF1600 c.1) :
    readTriples (keyStateUnder seed) record =
      (recordList seed record).map fun m ↦ (m, keyedHash seed m, m.length) := by
  rw [readTriples_eq_map, recordList, List.map_filterMap]
  apply List.filterMap_congr
  intro c hc
  rcases hX : (chainLanes (forwardCalls record) (keyStateUnder seed) 4 c.1).bind chainInput with
    _ | m
  · simp [tripleOf, hX]
  · obtain ⟨lanes, hl, hm⟩ := Option.bind_eq_some_iff.mp hX
    have hd := chain_digest hcalls seed hl hm
    rw [← hcalls c (mem_answerTable hc)] at hd
    simp only [tripleOf, hX, Option.map_some, hd]

/-! ## Distinct inputs -/

/-- **A chain's lanes determine its input**, where every call is answered by Keccak-f[1600]. -/
theorem chainLanes_inj {calls : List (KeccakState × KeccakState)}
    (hcalls : ∀ c ∈ calls, c.2 = keccakF1600 c.1) (st : KeccakState) {n n' : ℕ}
    {x x' : KeccakState} {lanes : List UInt64} (h : chainLanes calls st n x = some lanes)
    (h' : chainLanes calls st n' x' = some lanes) : x = x' := by
  obtain ⟨pre, hpre, hb, hc⟩ := chainLanes_sponge hcalls st n x lanes h
  obtain ⟨pre', hpre', hb', hc'⟩ := chainLanes_sponge hcalls st n' x' lanes h'
  have hblocks : pre ++ [blockFrom (spongeWith keccakF1600 st pre) x] =
      pre' ++ [blockFrom (spongeWith keccakF1600 st pre') x'] := by
    refine flatten_inj (n := 136) (by norm_num) ?_ ?_ ?_
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hpre b hb
      · rw [List.mem_singleton.mp hb, length_blockFrom]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hpre' b hb
      · rw [List.mem_singleton.mp hb, length_blockFrom]
    · rw [List.flatten_append, List.flatten_singleton, List.flatten_append,
        List.flatten_singleton, ← hb, ← hb']
  obtain ⟨hp, hl⟩ := List.append_inj' hblocks rfl
  have hl' : blockFrom (spongeWith keccakF1600 st pre) x =
      blockFrom (spongeWith keccakF1600 st pre') x' := by simpa using hl
  rw [← xorBlock_blockFrom hc, ← xorBlock_blockFrom hc', hl', hp]

theorem nodup_filterMap_of {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') →
      (l.filterMap f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hl, h => by
    rw [List.nodup_cons] at hl
    have ih := nodup_filterMap_of hl.2 fun x hx y hy ↦ h x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)
    rw [List.filterMap_cons]
    rcases hfa : f a with _ | b
    · exact ih
    · refine List.nodup_cons.mpr ⟨fun hb ↦ ?_, ih⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      exact hl.1 (h a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') b hfa hfa' ▸ ha')

theorem nodup_answerTable (calls : List (KeccakState × KeccakState)) :
    (answerTable calls).Nodup := by
  unfold answerTable
  dsimp only
  refine nodup_filterMap_of ?_ ?_
  · exact (List.mergeSort_perm _ (fun a b : ℕ ↦ decide (a ≤ b))).symm.nodup_iff.mp
      (List.nodup_dedup _)
  · intro k _ k' _ c hc hc'
    have h1 : capacityKey c.2 = k := by simpa using List.find?_some hc
    have h2 : capacityKey c.2 = k' := by simpa using List.find?_some hc'
    rw [← h1, ← h2]

/-- **Where the record's forward calls are answered by Keccak-f[1600], the list's inputs are
distinct**: an input determines its chain's lanes, which determine the call. -/
theorem nodup_recordList (seed : Digest) (record : PermutationTranscript)
    (hcalls : ∀ c ∈ forwardCalls record, c.2 = keccakF1600 c.1) :
    (recordList seed record).Nodup := by
  refine nodup_filterMap_of (nodup_answerTable _) ?_
  intro c hc c' hc' m hm hm'
  obtain ⟨lanes, hl, hi⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨lanes', hl', hi'⟩ := Option.bind_eq_some_iff.mp hm'
  have hp := (chainInput_eq_some.mp hi).1
  have hp' := (chainInput_eq_some.mp hi').1
  have hll : lanes = lanes' := lanesBytes_inj (hp.symm.trans hp')
  subst hll
  have hx := chainLanes_inj hcalls _ hl hl'
  exact Prod.ext hx (by rw [hcalls c (mem_answerTable hc), hcalls c' (mem_answerTable hc'), hx])

/-! ## The index -/

section Index

open Recursion.ErasureCost

attribute [local instance] lexOrd

/-- **The inputs of an index's single hits.** -/
@[expose] def singles (l : List IndexEntry) : List Bytes :=
  l.filterMap fun e ↦ match e.2 with
    | .one m => some m
    | _ => none

/-- **The input of a single hit.** -/
@[expose] def singleOf : Hits → List Bytes
  | .one m => [m]
  | _ => []

/-- **Entries with distinct single hits and no empty one.** -/
abbrev HitsOk (l : List IndexEntry) : Prop := (singles l).Nodup ∧ ∀ e ∈ l, e.2 ≠ .none

theorem singles_cons (e : IndexEntry) (l : List IndexEntry) :
    singles (e :: l) = singleOf e.2 ++ singles l := by
  simp only [singles, List.filterMap_cons]
  rcases e with ⟨k, _ | m | _⟩ <;> rfl

theorem singles_append (a b : List IndexEntry) : singles (a ++ b) = singles a ++ singles b := by
  simp [singles, List.filterMap_append]

theorem perm_of_count {l₁ l₂ : List Bytes} (h : ∀ m, l₁.count m = l₂.count m) : l₁.Perm l₂ :=
  List.perm_iff_count.mpr h

theorem nodup_of_subperm {l₁ l₂ : List Bytes} (h : l₁.Subperm l₂) (h2 : l₂.Nodup) : l₁.Nodup := by
  obtain ⟨l, hp, hs⟩ := h
  exact hp.nodup_iff.mp (h2.sublist hs)

theorem singleOf_merge_subperm (h h' : Hits) :
    (singleOf (h.merge h')).Subperm (singleOf h ++ singleOf h') := by
  rcases h with _ | x | _ <;> rcases h' with _ | y | _ <;> simp only [Hits.merge, singleOf]
  all_goals first
    | exact List.Subperm.refl _
    | exact List.nil_subperm
    | (split_ifs <;> simp [List.nil_subperm])

theorem singles_mergeHits_subperm : ∀ a b : List IndexEntry,
    (singles (mergeHits a b)).Subperm (singles a ++ singles b)
  | [], b => by simpa [mergeHits, singles] using List.Subperm.refl _
  | x :: a, [] => by simpa [mergeHits, singles] using List.Subperm.refl _
  | x :: a, y :: b => by
    rw [mergeHits]
    split
    · rw [singles_cons, singles_cons, List.append_assoc]
      exact (List.subperm_append_left _).mpr (singles_mergeHits_subperm a (y :: b))
    · rw [singles_cons, singles_cons, singles_cons]
      refine ((singleOf_merge_subperm x.2 y.2).append (singles_mergeHits_subperm a b)).trans ?_
      exact (perm_of_count fun m ↦ by simp only [List.count_append]; omega).subperm
    · rw [singles_cons, singles_cons]
      have := singles_mergeHits_subperm (x :: a) b
      rw [singles_cons] at this
      refine ((List.subperm_append_left (singleOf y.2)).mpr this).trans ?_
      exact (perm_of_count fun m ↦ by simp only [List.count_append, singles_cons]; omega).subperm
termination_by a b => a.length + b.length

theorem singles_splitHalves : ∀ l : List IndexEntry,
    (singles (splitHalves l).1 ++ singles (splitHalves l).2).Perm (singles l)
  | [] => by simp [splitHalves, singles]
  | [x] => by simp [splitHalves, singles]
  | x :: y :: l => by
    have ih := singles_splitHalves l
    simp only [splitHalves, singles_cons]
    refine perm_of_count fun m ↦ ?_
    have := ih.count_eq m
    simp only [List.count_append] at this ⊢
    omega

theorem merge_ne_none {h h' : Hits} (h1 : h ≠ .none) (h2 : h' ≠ .none) : h.merge h' ≠ .none := by
  rcases h with _ | x | _ <;> rcases h' with _ | y | _ <;> simp_all [Hits.merge]
  all_goals first | done | (split_ifs <;> simp)

theorem noneFree_mergeHits : ∀ {a b : List IndexEntry}, (∀ e ∈ a, e.2 ≠ .none) →
    (∀ e ∈ b, e.2 ≠ .none) → ∀ e ∈ mergeHits a b, e.2 ≠ .none
  | [], b, _, hb => by simpa [mergeHits] using hb
  | x :: a, [], ha, _ => by simpa [mergeHits] using ha
  | x :: a, y :: b, ha, hb => by
    simp only [List.mem_cons, forall_eq_or_imp] at ha hb
    rw [mergeHits]
    split
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨ha.1, noneFree_mergeHits ha.2 (by simpa [List.mem_cons, forall_eq_or_imp] using hb)⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨merge_ne_none ha.1 hb.1, noneFree_mergeHits ha.2 hb.2⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hb.1, noneFree_mergeHits (by simpa [List.mem_cons, forall_eq_or_imp] using ha) hb.2⟩
termination_by a b => a.length + b.length

theorem singles_sortHits_subperm : ∀ l : List IndexEntry, (singles (sortHits l)).Subperm (singles l)
  | [] => by simpa [sortHits] using List.Subperm.refl _
  | [x] => by simpa [sortHits] using List.Subperm.refl _
  | x :: y :: l => by
    have := length_splitHalves (x :: y :: l)
    rw [sortHits]
    refine (singles_mergeHits_subperm _ _).trans ?_
    refine ((singles_sortHits_subperm _).append (singles_sortHits_subperm _)).trans ?_
    exact (singles_splitHalves _).subperm
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

theorem noneFree_sortHits : ∀ l : List IndexEntry, (∀ e ∈ l, e.2 ≠ .none) →
    ∀ e ∈ sortHits l, e.2 ≠ .none
  | [], _ => by simp [sortHits]
  | [x], h => by simpa [sortHits] using h
  | x :: y :: l, h => by
    have := length_splitHalves (x :: y :: l)
    rw [sortHits]
    exact noneFree_mergeHits (noneFree_sortHits _ fun e he ↦ h e (mem_splitHalves (.inl he)))
      (noneFree_sortHits _ fun e he ↦ h e (mem_splitHalves (.inr he)))
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

/-- **Merging into several hits is merging the hits**, where the single hits are distinct. -/
theorem mergeMany_eq : ∀ (a b : List IndexEntry), HitsOk (a ++ b) → mergeMany a b = mergeHits a b
  | [], b, _ => by simp [mergeMany, mergeHits]
  | x :: a, [], _ => by simp [mergeMany, mergeHits]
  | x :: a, y :: b, h => by
    have hsub : ∀ {c : List IndexEntry}, c.Sublist (x :: a ++ y :: b) → HitsOk c := fun hc ↦
      ⟨((hc.filterMap _).nodup h.1), fun e he ↦ h.2 e (hc.subset he)⟩
    rcases hc : compare x.1 y.1
    · simp only [mergeMany, mergeHits, hc]
      rw [mergeMany_eq a (y :: b) (hsub (by simp))]
    · simp only [mergeMany, mergeHits, hc]
      rw [mergeMany_eq a b (hsub (List.Sublist.append (List.sublist_cons_self _ _)
        (List.sublist_cons_self _ _)))]
      have hx := h.2 x (by simp)
      have hy := h.2 y (by simp)
      have hm : x.2.merge y.2 = .many := by
        rcases hxe : x.2 with _ | m | _
        · exact absurd hxe hx
        · rcases hye : y.2 with _ | m' | _
          · exact absurd hye hy
          · have hn := h.1
            rw [singles_append, singles_cons, singles_cons, hxe, hye] at hn
            simp only [singleOf, List.cons_append, List.nil_append] at hn
            have hne : m ≠ m' := by
              intro he
              subst he
              simp [List.nodup_cons] at hn
            simp [Hits.merge, hne]
          · simp [Hits.merge]
        · rcases y.2 <;> simp [Hits.merge]
      rw [hm]
    · simp only [mergeMany, mergeHits, hc]
      rw [mergeMany_eq (x :: a) b (hsub (by simp))]
termination_by a b => a.length + b.length

/-- **The merge sort into several hits is the merge sort merging the hits**, where the single hits
are distinct. -/
theorem sortMany_eq : ∀ l : List IndexEntry, HitsOk l → sortMany l = sortHits l
  | [], _ => by simp [sortMany, sortHits]
  | [x], _ => by simp [sortMany, sortHits]
  | x :: y :: l, h => by
    have := length_splitHalves (x :: y :: l)
    have hp := singles_splitHalves (x :: y :: l)
    have hn := hp.nodup_iff.mpr h.1
    have h1 : HitsOk (splitHalves (x :: y :: l)).1 :=
      ⟨List.Nodup.of_append_left hn, fun e he ↦ h.2 e (mem_splitHalves (.inl he))⟩
    have h2 : HitsOk (splitHalves (x :: y :: l)).2 :=
      ⟨List.Nodup.of_append_right hn, fun e he ↦ h.2 e (mem_splitHalves (.inr he))⟩
    rw [sortMany, sortHits, sortMany_eq _ h1, sortMany_eq _ h2]
    refine mergeMany_eq _ _ ⟨?_, ?_⟩
    · rw [singles_append]
      exact nodup_of_subperm ((singles_sortHits_subperm _).append (singles_sortHits_subperm _)) hn
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact noneFree_sortHits _ h1.2 e he
      · exact noneFree_sortHits _ h2.2 e he
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

/-- **The fast index of distinct inputs is the index built in one go** of their pairs. -/
theorem fastIndex_eq (L : List Bytes) (H : Bytes → Digest) (hL : L.Nodup) :
    fastIndex (L.map fun m ↦ (m, H m, m.length)) = buildIndex (L.map fun m ↦ (m, H m)) := by
  have he : ∀ L' : List Bytes, (L'.map fun m ↦ (m, H m, m.length)).map pairEntryOf =
      pairEntries (L'.map fun m ↦ (m, H m)) := by
    intro L'
    induction L' with
    | nil => rfl
    | cons m L ih => simp only [List.map_cons, pairEntries, pairEntryOf, hitKey, ← ih]
  have hs : ∀ L' : List Bytes, singles (pairEntries (L'.map fun m ↦ (m, H m))) = L' := by
    intro L'
    induction L' with
    | nil => rfl
    | cons m L ih =>
      simp only [List.map_cons, pairEntries, singles_cons, singleOf, List.singleton_append, ih]
  have hn : ∀ L' : List Bytes, ∀ e ∈ pairEntries (L'.map fun m ↦ (m, H m)), e.2 ≠ .none := by
    intro L'
    induction L' with
    | nil => simp [pairEntries]
    | cons m L ih =>
      simp only [List.map_cons, pairEntries, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simp, ih⟩
  have hok : HitsOk (pairEntries (L.map fun m ↦ (m, H m))) := ⟨by rw [hs]; exact hL, hn L⟩
  unfold fastIndex buildIndex
  simp only [he, sortMany_eq _ hok]

end Index

/-! ## The reader -/

/-- **The index of the list under the keyed hash** of a list of inputs of the lengths the
inversions read is the index built in one go of the inputs with their keyed digests. -/
theorem keyedIndexOf_eq (prog : LeanIsaProgram) (seed : Digest) (L : List Bytes)
    (hL : ∀ m ∈ L, m.length = 64 ∨ m.length = 384 ∨ m.length = 512) :
    keyedIndexOf (ivInput prog) seed L =
      ErasureCost.buildIndex (L.map fun m ↦ (m, keyedHash seed m)) := by
  rw [keyedIndexOf, keyedEvaluationsOf_eq_map (readLength_ivInput prog), List.filter_eq_self.mpr]
  · simp only [keyedDigest_eq]
  · intro m hm
    simpa using hL m hm

/-- **The record reader reads the list off the record and builds its index**: on the prepared root
of a root output and a record whose forward calls are answered by Keccak-f[1600], the reader
returns the prepared output of the tree output with the list read off the record, its index the
index of the list under the keyed hash, and the list. -/
theorem readRecord_eq (prog : LeanIsaProgram) (seed : Digest) (o : RootOutput)
    (record : PermutationTranscript)
    (hcalls : ∀ c ∈ forwardCalls record, c.2 = keccakF1600 c.1) :
    readRecord (preparedRoot seed o) record =
      (preparedOutput seed ⟨o.statement, o.proof, recordList seed record, o.daRoot⟩
          (keyedIndexOf (ivInput prog) seed (recordList seed record)),
        recordList seed record) := by
  have ht := readTriples_eq seed record hcalls
  have hn := nodup_recordList seed record hcalls
  unfold readRecord preparedRoot preparedOutput
  simp only [ht, fastIndex_eq _ _ hn,
    keyedIndexOf_eq prog seed _ fun m hm ↦ length_of_mem_recordList hm]
  simp [Function.comp_def]


end

end Recursion.Record
