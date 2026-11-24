/-
  Recursion.Record.Price

  The record reader's price: a number of steps for each call of the record, in the levels of its
  sorted tables.
-/

module

public import Recursion.Record.Correct
public import Recursion.ErasureCost.BuildCost

/-!
# The record reader's price

Prices are steps of leanVM's cost machine. A capacity is a number of eight limbs (`capKey_lt`), so
that a comparison of two costs at most `8` steps; a position in a table of fewer than `2^64` entries
is one limb. For a record of `N` calls, `N + 2 ≤ 2^D`:

* `capKey_cost`: a capacity, `280`;
* `callEntries_cost`: the entries, `600` a call;
* `mergeFirst_cost`, `sortFirst_cost`: the merge sort, `100` an entry a level and `10` an entry;
* `searchPos_cost`, `parentOf_cost`: a binary search, `70` a level and `10`, and a parent;
* `chainAt_cost`: a chain of at most four calls, its parents read off an array;
* `chainInputFast_cost`: the input a chain spells, read off its lanes;
* `sortMany_cost`: the index's merge sort, `210` an entry a level;
* **`readRecord_cost`**: the reader, at most `readCallPrice D` steps a call of the record and
  `readFixedPrice`.
-/

namespace Recursion.Record

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction.Fast Recursion.Salted

public section

variable (P : MachineProgram)

/-! ## Capacities -/

theorem hornerKey_lt : ∀ (ws : List UInt64) (acc j : ℕ), acc < 2 ^ (64 * j) →
    hornerKey ws acc < 2 ^ (64 * (j + ws.length))
  | [], acc, j, h => by simpa [hornerKey] using h
  | w :: ws, acc, j, h => by
    rw [hornerKey]
    have h1 : w.toNat + acc <<< 64 < 2 ^ (64 * (j + 1)) := by
      rw [Nat.shiftLeft_eq, show 64 * (j + 1) = 64 * j + 64 by ring, pow_add]
      have := w.toNat_lt
      nlinarith
    have := hornerKey_lt ws _ (j + 1) h1
    simpa [show j + 1 + ws.length = j + (ws.length + 1) by ring] using this

theorem hornerKey_cost (hP : Includes P Auto.Recursion.Record.hornerKey.c1136.costDeps) :
    ∀ (ws : List UInt64) (acc j : ℕ), acc < 2 ^ (64 * j) → j + ws.length ≤ 8 →
      machineCost P Auto.Recursion.Record.hornerKey.c1136.costIdx
          [encodeValue ws, encodeValue acc] ≤ 27 * ws.length + 3
  | [], acc, j, _, _ => by rw [Auto.Recursion.Record.hornerKey.c1136.costEq_nil P hP]; simp
  | w :: ws, acc, j, h, hj => by
    rw [Auto.Recursion.Record.hornerKey.c1136.costEq_cons P hP]
    simp only [List.length_cons] at hj
    have h1 : w.toNat + acc <<< 64 < 2 ^ (64 * (j + 1)) := by
      rw [Nat.shiftLeft_eq, show 64 * (j + 1) = 64 * j + 64 by ring, pow_add]
      have := w.toNat_lt
      nlinarith
    have h2 : acc <<< 64 < 2 ^ (64 * (j + 1)) := by
      rw [Nat.shiftLeft_eq, show 64 * (j + 1) = 64 * j + 64 by ring, pow_add]
      nlinarith
    have ih := hornerKey_cost hP ws _ (j + 1) h1 (by omega)
    have l1 := (limbs_le_iff (L := j + 1) (by omega)).2 h1
    have l2 := (limbs_le_iff (L := j + 1) (by omega)).2 h2
    have l3 := (limbs_le_iff (L := j + 1) (by omega)).2
      (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have l4 := limbs_of_lt w.toNat_lt
    simp only [List.length_cons]
    omega

/-- **A capacity is a number of eight limbs.** -/
theorem limbs_capKey (s : KeccakState) : limbCount (capKey s) ≤ 8 := by
  have := hornerKey_lt [s.toArray.getD 24 0, s.toArray.getD 23 0, s.toArray.getD 22 0,
    s.toArray.getD 21 0, s.toArray.getD 20 0, s.toArray.getD 19 0, s.toArray.getD 18 0,
    s.toArray.getD 17 0] 0 0 (by norm_num)
  have h := (limbs_le_iff (L := 0 + 8) (by norm_num)).2 this
  exact h

/-- **A capacity**: at most `280`. -/
theorem capKey_cost (hP : Includes P capKeyC.costDeps) (s : KeccakState) :
    machineCost P capKeyC.costIdx [encodeValue s] ≤ 280 := by
  rw [capKeyC.costEq P hP]
  have := hornerKey_cost P (by includes) [s.toArray.getD 24 0, s.toArray.getD 23 0,
    s.toArray.getD 22 0, s.toArray.getD 21 0, s.toArray.getD 20 0, s.toArray.getD 19 0,
    s.toArray.getD 18 0, s.toArray.getD 17 0] 0 0 (by norm_num) (by simp)
  simp only [List.length_cons, List.length_nil] at this
  omega

theorem callEntries_cost' (hP : Includes P Auto.Recursion.Record.callEntries.c1139.costDeps) :
    ∀ record : PermutationTranscript,
      machineCost P Auto.Recursion.Record.callEntries.c1139.costIdx [encodeValue record] ≤
        600 * record.length + 3
  | [] => by rw [Auto.Recursion.Record.callEntries.c1139.costEq_nil P hP]; simp
  | (q, y) :: r => by
    rw [Auto.Recursion.Record.callEntries.c1139.costEq_cons P hP]
    have ih := callEntries_cost' hP r
    have h1 := capKey_cost P (by includes) y
    cases q with
    | forward x =>
      have h2 := capKey_cost P (by includes) x
      simp only [List.length_cons]
      omega
    | inverse _ =>
      simp only [List.length_cons]
      omega

/-- **The entries of a record**: at most `600` a call. -/
theorem callEntries_cost (hP : Includes P callEntriesC.costDeps) (record : PermutationTranscript) :
    machineCost P callEntriesC.costIdx [encodeValue record] ≤ 600 * record.length + 3 := by
  rcases record with _ | ⟨⟨q, y⟩, r⟩
  · rw [callEntriesC.costEq_nil P hP]; simp
  · rw [callEntriesC.costEq_cons P hP]
    have ih := callEntries_cost' P (by includes) r
    have h1 := capKey_cost P (by includes) y
    cases q with
    | forward x =>
      have h2 := capKey_cost P (by includes) x
      simp only [List.length_cons]
      omega
    | inverse _ =>
      simp only [List.length_cons]
      omega

/-- **The entries' capacities have eight limbs.** -/
abbrev KeysWithin (l : List TableEntry) : Prop := ∀ e ∈ l, limbCount e.1 ≤ 8

theorem keysWithin_callEntries : ∀ record : PermutationTranscript, KeysWithin (callEntries record)
  | [] => by simp [KeysWithin, callEntries]
  | (.forward x, y) :: r => by
    simp only [KeysWithin, callEntries, List.mem_cons, forall_eq_or_imp]
    exact ⟨limbs_capKey y, keysWithin_callEntries r⟩
  | (.inverse _, _) :: r => by simpa [callEntries] using keysWithin_callEntries r

/-! ## The answer table -/

theorem mem_mergeFirst {a b : List TableEntry} {z : TableEntry} (h : z ∈ mergeFirst a b) :
    z ∈ a ∨ z ∈ b := by
  rw [mergeFirst_eq] at h
  exact mem_mergeNewer h

theorem length_mergeFirst_le :
    ∀ a b : List TableEntry, (mergeFirst a b).length ≤ a.length + b.length
  | [], b => by simp [mergeFirst]
  | x :: a, [] => by simp [mergeFirst]
  | x :: a, y :: b => by
    rw [mergeFirst]
    have h1 := length_mergeFirst_le a (y :: b)
    have h2 := length_mergeFirst_le a b
    have h3 := length_mergeFirst_le (x :: a) b
    simp only [List.length_cons] at *
    split_ifs <;> simp only [List.length_cons] <;> omega
termination_by a b => a.length + b.length

/-- **Two lists merged**: at most `45` an entry and `5`. -/
theorem mergeFirst_cost (hP : Includes P mergeFirstC.costDeps) :
    ∀ (a b : List TableEntry), KeysWithin a → KeysWithin b →
      machineCost P mergeFirstC.costIdx [encodeValue a, encodeValue b] ≤
        45 * (a.length + b.length) + 5
  | [], b, _, _ => by rw [mergeFirstC.costEq P hP]; simp
  | x :: a, [], _, _ => by rw [mergeFirstC.costEq P hP]; simp; omega
  | x :: a, y :: b, ha, hb => by
    rw [mergeFirstC.costEq_cons P hP]
    simp only [KeysWithin, List.mem_cons, forall_eq_or_imp] at ha hb
    have h1 := mergeFirst_cost hP a (y :: b) ha.2 (by simpa [KeysWithin] using hb)
    have h2 := mergeFirst_cost hP a b ha.2 hb.2
    have h3 := mergeFirst_cost hP (x :: a) b (by simpa [KeysWithin] using ha) hb.2
    have hx := ha.1
    have hy := hb.1
    simp only [List.length_cons] at h1 h2 h3 ⊢
    split_ifs <;> omega
termination_by a b => a.length + b.length

theorem keysWithin_mergeFirst {a b : List TableEntry} (ha : KeysWithin a) (hb : KeysWithin b) :
    KeysWithin (mergeFirst a b) := fun e he ↦ (mem_mergeFirst he).elim (ha e) (hb e)

/-- **A number below `2^128` has at most two limbs.** -/
theorem limbs_two {x : ℕ} (h : x < 2 ^ 128) : limbCount x ≤ 2 :=
  (limbs_le_iff (by norm_num)).2 (by simpa using h)

/-- `List.length` of a list of fewer than `2^127` elements: at most `10` an element and `3`. -/
theorem length_cost2 (hP : Includes P Auto.List.length.c128.costDeps) {α : Type}
    [MachineEncoding α] : ∀ l : List α, l.length < 2 ^ 127 →
      machineCost P Auto.List.length.c128.costIdx [encodeValue l] ≤ 10 * l.length + 3
  | [], _ => by rw [Auto.List.length.c128.costEq_nil P hP]; omega
  | x :: l, hl => by
    simp only [List.length_cons] at hl
    rw [Auto.List.length.c128.costEq_cons P hP]
    have := length_cost2 hP l (by omega)
    have h1 := limbs_two (show l.length < 2 ^ 128 by omega)
    have h2 := limbs_two (show l.length + 1 < 2 ^ 128 by omega)
    simp only [List.length_cons]
    omega

/-- **Runs within a table**: their entries' keys have eight limbs. -/
abbrev RunsWithin (rs : List (List TableEntry)) : Prop := ∀ r ∈ rs, KeysWithin r

/-- **The entries of runs.** -/
abbrev total (rs : List (List TableEntry)) : ℕ := (rs.map List.length).sum

theorem total_mergePairs_le : ∀ rs : List (List TableEntry), total (mergePairs rs) ≤ total rs
  | a :: b :: rest => by
    have := total_mergePairs_le rest
    have := length_mergeFirst_le a b
    simp only [mergePairs, total, List.map_cons, List.sum_cons] at *
    omega
  | [] => le_rfl
  | [r] => by simp [mergePairs]

theorem runsWithin_mergePairs : ∀ {rs : List (List TableEntry)}, RunsWithin rs →
    RunsWithin (mergePairs rs)
  | a :: b :: rest, h => by
    simp only [RunsWithin, List.mem_cons, forall_eq_or_imp] at h
    simp only [mergePairs, RunsWithin, List.mem_cons, forall_eq_or_imp]
    exact ⟨keysWithin_mergeFirst h.1 h.2.1, runsWithin_mergePairs h.2.2⟩
  | [], h => by simpa [mergePairs] using h
  | [r], h => by simpa [mergePairs] using h

/-- **A pass merging neighbouring runs**: at most `45` an entry and `20` a run and `3`. -/
theorem mergePairs_cost (hP : Includes P mergePairsC.costDeps) :
    ∀ rs : List (List TableEntry), RunsWithin rs →
      machineCost P mergePairsC.costIdx [encodeValue rs] ≤ 45 * total rs + 20 * rs.length + 3
  | a :: b :: rest, h => by
    rw [mergePairsC.costEq P hP]
    simp only [RunsWithin, List.mem_cons, forall_eq_or_imp] at h
    have h1 := mergeFirst_cost P (by includes) a b h.1 h.2.1
    have h2 := mergePairs_cost hP rest h.2.2
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    omega
  | [], _ => by rw [mergePairsC.costEq P hP]; simp
  | [r], _ => by rw [mergePairsC.costEq P hP]; simp

theorem mem_mergePairs : ∀ {rs : List (List TableEntry)} {e : TableEntry},
    (∃ r ∈ mergePairs rs, e ∈ r) → ∃ r ∈ rs, e ∈ r
  | a :: b :: rest, e, ⟨r, hr, he⟩ => by
    simp only [mergePairs, List.mem_cons] at hr
    rcases hr with rfl | hr
    · rcases mem_mergeFirst he with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp, h⟩
    · obtain ⟨r', hr', he'⟩ := mem_mergePairs ⟨r, hr, he⟩
      exact ⟨r', by simp [hr'], he'⟩
  | [], _, h => by simp [mergePairs] at h
  | [r], _, h => by simpa [mergePairs] using h

/-- **Runs merged until one is left**, at most `2^D` runs of at most `N` entries in all: at most
`45` an entry, `20` a run and `40` a pass, `D` passes. -/
theorem mergeRuns_cost (hP : Includes P Auto.Recursion.Record.mergeRuns.c1143.costDeps)
    (N : ℕ) : ∀ (D n : ℕ) (rs : List (List TableEntry)), rs.length ≤ 2 ^ D →
      rs.length ≤ n + 1 → n < 2 ^ 127 → total rs ≤ N → rs.length ≤ N → RunsWithin rs →
      machineCost P Auto.Recursion.Record.mergeRuns.c1143.costIdx [encodeValue n, encodeValue rs] ≤
        (65 * N + 40) * D + 10 := by
  intro D
  induction D with
  | zero =>
    intro n rs hD _ _ _ _ _
    match rs, hD with
    | [], _ => rw [Auto.Recursion.Record.mergeRuns.c1143.costEq P hP]; simp
    | [r], _ => rw [Auto.Recursion.Record.mergeRuns.c1143.costEq P hP]; simp
  | succ D ih =>
    intro n rs hD hn hn' hT hl hw
    match rs, hD, hn, hT, hl, hw with
    | [], _, _, _, _, _ => rw [Auto.Recursion.Record.mergeRuns.c1143.costEq P hP]; simp
    | [r], _, _, _, _, _ => rw [Auto.Recursion.Record.mergeRuns.c1143.costEq P hP]; simp
    | a :: b :: rest, hD, hn, hT, hl, hw =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [Auto.Recursion.Record.mergeRuns.c1143.costEq P hP]
      simp only
      have hp := mergePairs_cost P (by includes) (a :: b :: rest) hw
      have hlen := length_mergePairs (a :: b :: rest)
      have htot := total_mergePairs_le (a :: b :: rest)
      have hpw : (2 : ℕ) ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
      simp only [List.length_cons] at hD hn hl hlen hp
      have i := ih m (mergePairs (a :: b :: rest)) (by omega) (by omega) (by omega) (by omega)
        (by omega) (runsWithin_mergePairs hw)
      have h1 := limbs_two (show m + 1 < 2 ^ 128 by omega)
      have e : (65 * N + 40) * (D + 1) = (65 * N + 40) * D + 65 * N + 40 := by ring
      rw [e]
      omega

theorem mem_sortFirst {l : List TableEntry} {e : TableEntry} (h : e ∈ sortFirst l) : e ∈ l := by
  have key : ∀ (n : ℕ) (rs : List (List TableEntry)), e ∈ mergeRuns n rs → ∃ r ∈ rs, e ∈ r := by
    intro n
    induction n with
    | zero =>
      intro rs h
      match rs, h with
      | [r], h => exact ⟨r, by simp, h⟩
      | a :: b :: rest, h => exact List.mem_flatten.mp h
    | succ n ih =>
      intro rs h
      match rs, h with
      | [r], h => exact ⟨r, by simp, h⟩
      | a :: b :: rest, h => exact mem_mergePairs (ih _ h)
  obtain ⟨r, hr, he⟩ := key _ _ h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  simp only [List.mem_singleton] at he
  rw [he]; exact hx

theorem length_sortFirst_le (l : List TableEntry) : (sortFirst l).length ≤ l.length := by
  have key : ∀ (n : ℕ) (rs : List (List TableEntry)), (mergeRuns n rs).length ≤ total rs := by
    intro n
    induction n with
    | zero =>
      intro rs
      match rs with
      | [] => simp [mergeRuns]
      | [r] => simp [mergeRuns, total]
      | a :: b :: rest => simp [mergeRuns, total, List.length_flatten]
    | succ n ih =>
      intro rs
      match rs with
      | [] => simp [mergeRuns]
      | [r] => simp [mergeRuns, total]
      | a :: b :: rest => exact (ih _).trans (total_mergePairs_le _)
  have ht : total (l.map fun e ↦ [e]) = l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ih ⊢
      omega
  exact (key _ _).trans (le_of_eq ht)

/-- **The merge sort** of at most `2^D` entries, `D ≥ 1`, fewer than `2^126`: at most `65` an
entry a level, `40` a level, `50` an entry and `30`. -/
theorem sortFirst_cost (hP : Includes P sortFirstC.costDeps) (D : ℕ) (l : List TableEntry)
    (hl : l.length ≤ 2 ^ D) (h126 : l.length < 2 ^ 126) (hk : KeysWithin l) :
    machineCost P sortFirstC.costIdx [encodeValue l] ≤
      (65 * l.length + 40) * D + 50 * l.length + 30 := by
  rw [sortFirstC.costEq P hP]
  have h1 := length_cost2 P (by includes) l (by omega)
  have h2 := map_cost P (by includes) (fun e ↦ [e]) (.closure sortFirstC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (sortFirstC.lam0.costSpec P (by includes) a)) 20 l (fun a _ ↦ by
      rw [appCost_fn, List.nil_append, sortFirstC.lam0.costEq P (by includes), List.length_nil]
      omega)
  have ht : total (l.map fun e ↦ [e]) = l.length := by
    clear h1 h2 hk hl h126
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [total, List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ih ⊢
      omega
  have h3 := mergeRuns_cost P (by includes) l.length D l.length (l.map fun e ↦ [e])
    (by simpa using hl) (by simp) (by omega) (by rw [ht]) (by simp)
    (fun r hr ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      simpa [KeysWithin] using hk x hx)
  omega

/-! ## The parents -/

theorem keysWithin_table (record : PermutationTranscript) :
    ∀ e ∈ (sortFirst (callEntries record)).toArray.toList, limbCount e.1 ≤ 8 := by
  intro e he
  rw [List.toList_toArray] at he
  exact keysWithin_callEntries record e (mem_sortFirst he)

/-- **A binary search** in a table of fewer than `2^126` entries with keys of eight limbs, for a
key of eight limbs, among `[lo, hi)` with `hi - lo < 2^D`: at most `75` a level and `15`. -/
theorem searchPos_cost (hP : Includes P searchPosC.costDeps) (t : Array TableEntry) (k : ℕ)
    (ht : t.size < 2 ^ 126) (hkeys : ∀ e ∈ t.toList, limbCount e.1 ≤ 8) (hk : limbCount k ≤ 8) :
    ∀ (D lo hi : ℕ), hi - lo < 2 ^ D → lo ≤ hi → hi ≤ t.size →
      machineCost P searchPosC.costIdx
          [encodeValue t, encodeValue k, encodeValue lo, encodeValue hi] ≤ 75 * D + 15 := by
  intro D
  induction D with
  | zero =>
    intro lo hi h hlo hhi
    rw [searchPosC.costEq P hP]
    have hl1 := limbs_two (show lo < 2 ^ 128 by omega)
    have hl2 := limbs_two (show hi < 2 ^ 128 by omega)
    rw [ite_of_false (by omega)]
    omega
  | succ D ih =>
    intro lo hi h hlo hhi
    rw [searchPosC.costEq P hP]
    have hl1 := limbs_two (show lo < 2 ^ 128 by omega)
    have hl2 := limbs_two (show hi < 2 ^ 128 by omega)
    have hl3 := limbs_two (show lo + hi < 2 ^ 128 by omega)
    have hl4 := limbs_two (show (lo + hi) / 2 < 2 ^ 128 by omega)
    have hl5 := limbs_two (show (lo + hi) / 2 + 1 < 2 ^ 128 by omega)
    have hl6 := limbs_two (show t.size < 2 ^ 128 by omega)
    have hp : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
    by_cases hlh : lo < hi
    · rw [ite_of_true hlh]
      have hmid : (lo + hi) / 2 < t.size := by omega
      rw [ite_of_true hmid]
      rcases hte : t[(lo + hi) / 2]? with _ | e
      · simp only
        omega
      · simp only
        have he : limbCount e.1 ≤ 8 :=
          hkeys e (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hte))
        have i1 := ih ((lo + hi) / 2 + 1) hi (by omega) (by omega) hhi
        have i2 := ih lo ((lo + hi) / 2) (by omega) (by omega) (by omega)
        have hm : max (limbCount e.1) (limbCount k) ≤ 8 := max_le he hk
        split_ifs <;> omega
    · rw [ite_of_false hlh]
      omega

/-- **A parent**: at most `75` a level of the table and `90`. -/
theorem parentOf_cost (hP : Includes P parentOfC.costDeps) (t : Array TableEntry) (kst : ℕ)
    (e : TableEntry) (ht : t.size < 2 ^ 126) (hkeys : ∀ e ∈ t.toList, limbCount e.1 ≤ 8)
    (he : limbCount e.2.1 ≤ 8) (hkst : limbCount kst ≤ 8) {D : ℕ} (hD : t.size < 2 ^ D) :
    machineCost P parentOfC.costIdx [encodeValue t, encodeValue kst, encodeValue e] ≤
      75 * D + 90 := by
  rw [parentOfC.costEq P hP]
  have hm : max (limbCount e.2.1) (limbCount kst) ≤ 8 := max_le he hkst
  split_ifs
  · omega
  · have h1 := searchPos_cost P (by includes) t e.2.1 ht hkeys he D 0 t.size (by omega) (by omega)
      le_rfl
    have h2 := optionMap_cost P (by includes) (· + 1) (.closure parentOfC.lam0.costIdx [])
      (fun a ↦ RunsApp.of_spec (parentOfC.lam0.costSpec P (by includes) a)) 30
      (searchPos t e.2.1 0 t.size) (fun a ha ↦ by
        rw [appCost_fn, List.nil_append, parentOfC.lam0.costEq P (by includes), List.length_nil]
        obtain ⟨f, hf, -⟩ := searchPos_spec t e.2.1 0 t.size a ha
        have : a < t.size := (Array.getElem?_eq_some_iff.mp hf).1
        have := limbs_two (show a < 2 ^ 128 by omega)
        have := limbs_two (show a + 1 < 2 ^ 128 by omega)
        omega)
    omega

/-! ## The chains -/

theorem chainAt_length (t : Array TableEntry) (par : Array (Option ℕ)) (st : KeccakState) :
    ∀ (n i : ℕ) (lanes : List UInt64), chainAt t par st n i = some lanes → lanes.length ≤ 17 * n
  | 0, _, _, h => by cases h
  | n + 1, i, lanes, h => by
    rw [chainAt] at h
    split at h
    · cases h; simp [rateXorFast]
    · split at h
      · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
        have := chainAt_length t par st n _ l' hl'
        simp only [List.length_append, rateXorFast, List.length_cons, List.length_nil]
        omega
      · cases h
    · cases h

theorem rateXorFast_cost (hP : Includes P rateXorFastC.costDeps) (s x : KeccakState) :
    machineCost P rateXorFastC.costIdx [encodeValue s, encodeValue x] = 209 := by
  rw [rateXorFastC.costEq P hP]

/-- **Parents within a table**: every parent `j + 1` names a position `j` of the table. -/
abbrev ParentsWithin (t : Array TableEntry) (par : Array (Option ℕ)) : Prop :=
  ∀ v ∈ par.toList, ∀ j, v = some (j + 1) → j < t.size

/-- **A chain of at most four calls**, its parents read off an array: at most `920` a call. -/
theorem chainAt_cost (hP : Includes P Auto.Recursion.Record.chainAt.c1152.costDeps)
    (t : Array TableEntry) (par : Array (Option ℕ)) (st : KeccakState) (ht : t.size < 2 ^ 126)
    (hpar : par.size = t.size) (hpw : ParentsWithin t par) :
    ∀ (n i : ℕ), n ≤ 4 → i < t.size →
      machineCost P Auto.Recursion.Record.chainAt.c1152.costIdx
        [encodeValue t, encodeValue par, encodeValue st, encodeValue n, encodeValue i] ≤ 920 * n + 5
  | 0, i, _, _ => by rw [Auto.Recursion.Record.chainAt.c1152.costEq_zero P hP]
  | n + 1, i, hn, hi => by
    rw [Auto.Recursion.Record.chainAt.c1152.costEq_succ P hP]
    have hl : limbCount (n + 1) = 1 := limbs_of_lt (by omega)
    have hts := limbs_two (show t.size < 2 ^ 128 by omega)
    have hps := limbs_two (show par.size < 2 ^ 128 by omega)
    have hli := limbs_two (show i < 2 ^ 128 by omega)
    have hip : i < par.size := by omega
    have hr := rateXorFast_cost P (by includes)
    rw [hl, ite_of_true hi, ite_of_true hip]
    rcases hte : t[i]? with _ | e
    · simp only; omega
    rcases hpe : par[i]? with _ | v
    · simp only; omega
    rcases v with _ | v
    · simp only; omega
    rcases v with _ | k
    · simp only [Nat.rec_zero]
      rw [hr, limbs_of_lt (by norm_num : (0 : ℕ) < 2 ^ 64)]
      omega
    have hk : k < t.size := hpw (some (k + 1)) (Array.mem_toList_iff.mpr
      (Array.mem_of_getElem? hpe)) k rfl
    simp only
    have hk1 := limbs_two (show k + 1 < 2 ^ 128 by omega)
    have hk2 := limbs_two (show k < 2 ^ 128 by omega)
    rw [ite_of_true hk]
    rcases htk : t[k]? with _ | f
    · simp only; omega
    simp only
    have ih := chainAt_cost hP t par st ht hpar hpw n k (by omega) hk
    have hm := optionMap_cost P (by includes) (· ++ rateXorFast f.2.2.2 e.2.2.1)
      (.closure chainAtC.lam0.costIdx [encodeValue f, encodeValue e])
      (fun a ↦ RunsApp.of_spec (chainAtC.lam0.costSpec P (by includes) f e a)) 800
      (chainAt t par st n k) (fun a ha ↦ by
        have hlen := chainAt_length t par st n k a ha
        rw [appCost_fn]
        simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [chainAtC.lam0.costEq P (by includes)]
        have := append_cost P (by includes) a (rateXorFast f.2.2.2 e.2.2.1)
        rw [hr]
        omega)
    omega

/-! ## The input a chain spells -/

theorem lanesBytes_cost (hP : Includes P Auto.Recursion.Record.lanesBytes.c1154.costDeps) :
    ∀ ws : List UInt64,
      machineCost P Auto.Recursion.Record.lanesBytes.c1154.costIdx [encodeValue ws] ≤
        82 * ws.length + 3
  | [] => by rw [Auto.Recursion.Record.lanesBytes.c1154.costEq_nil P hP]; simp
  | w :: ws => by
    rw [Auto.Recursion.Record.lanesBytes.c1154.costEq_cons P hP]
    have := lanesBytes_cost hP ws
    simp only [List.length_cons]
    omega

theorem laneBeq_cost (hP : Includes P Auto.List.beq.c1157.costDeps) :
    ∀ a b : List UInt64,
      machineCost P Auto.List.beq.c1157.costIdx [encodeValue a, encodeValue b] ≤ 15 * a.length + 7
  | [], b => by rw [Auto.List.beq.c1157.costEq P hP]; cases b <;> simp
  | x :: a, [] => by rw [Auto.List.beq.c1157.costEq P hP]; simp
  | x :: a, y :: b => by
    rw [Auto.List.beq.c1157.costEq_cons P hP]
    have := laneBeq_cost hP a b
    simp only [List.length_cons]
    split_ifs <;> omega

theorem padLanes_cost (hP : Includes P padLanesC.costDeps) (j : ℕ) (hj : j ≤ 9) :
    machineCost P padLanesC.costIdx [encodeValue j] ≤ 230 := by
  rw [padLanesC.costEq P hP]
  have h1 := replicate_cost P (by includes) (0 : UInt64) (j - 2) (by omega)
  have h2 := append_cost P (by includes) (1 :: List.replicate (j - 2) (0 : UInt64))
    [(0x8000000000000000 : UInt64)]
  have h3 : limbCount j = 1 := limbs_of_lt (by omega)
  simp only [List.length_cons, List.length_replicate] at h2
  omega

/-- **The input a chain of at most `68` lanes spells**: at most `8700`. -/
theorem chainInputFast_cost (hP : Includes P chainInputFastC.costDeps) (L : List UInt64)
    (hL : L.length ≤ 68) : machineCost P chainInputFastC.costIdx [encodeValue L] ≤ 8700 := by
  rw [chainInputFastC.costEq P hP]
  have hlen := length_cost P (by includes) L (by omega)
  have hl : limbCount L.length = 1 := limbs_of_lt (by omega)
  set k := if L.length = 17 then 8 else if L.length = 51 then 48 else
    if L.length = 68 then 64 else 0
  have hk : k ≤ 64 := by simp only [k]; split_ifs <;> omega
  have hkl : k ≤ L.length := by simp only [k]; split_ifs <;> omega
  have hlk : limbCount k = 1 := limbs_of_lt (by omega)
  have hd := drop_cost P (by includes) k L (by omega)
  have ht := take_cost P (by includes) k L (by omega)
  have hpad : k ≠ 0 → L.length - k ≤ 9 := by simp only [k]; split_ifs <;> omega
  have hb := laneBeq_cost P (by includes) (L.drop k) (padLanes (L.length - k))
  have hlb := lanesBytes_cost P (by includes) (L.take k)
  have h8 : limbCount (8 * k) = 1 := limbs_of_lt (by omega)
  rw [List.length_drop] at hb
  rw [List.length_take] at hlb
  rw [hl, hlk, h8]
  have hmin : min k L.length = k := Nat.min_eq_left hkl
  rw [hmin] at hlb
  by_cases hk0 : k = 0
  · rw [ite_of_true hk0]
    split_ifs <;> omega
  · have hp := padLanes_cost P (by includes) (L.length - k) (hpad hk0)
    rw [ite_of_false hk0]
    split_ifs <;> omega

/-! ## The reading -/

theorem digestOf_cost (hP : Includes P digestOfC.costDeps) (y : KeccakState) :
    machineCost P digestOfC.costIdx [encodeValue y] = 34 := by
  rw [digestOfC.costEq P hP]

/-- **The reading of a table's entries** from the position `i`: at most `12500` an entry. -/
theorem readFrom_cost (hP : Includes P Auto.Recursion.Record.readFrom.c1161.costDeps)
    (t : Array TableEntry) (par : Array (Option ℕ)) (st : KeccakState) (ht : t.size < 2 ^ 126)
    (hpar : par.size = t.size) (hpw : ParentsWithin t par) :
    ∀ (l : List TableEntry) (i : ℕ), i + l.length ≤ t.size →
      machineCost P Auto.Recursion.Record.readFrom.c1161.costIdx
        [encodeValue t, encodeValue par, encodeValue st, encodeValue i, encodeValue l] ≤
          12500 * l.length + 3
  | [], i, _ => by rw [Auto.Recursion.Record.readFrom.c1161.costEq_nil P hP]; simp
  | e :: l, i, hi => by
    rw [Auto.Recursion.Record.readFrom.c1161.costEq_cons P hP]
    simp only [List.length_cons] at hi
    have ih := readFrom_cost hP t par st ht hpar hpw l (i + 1) (by omega)
    have hc := chainAt_cost P (by includes) t par st ht hpar hpw 4 i (by norm_num) (by omega)
    have hb : machineCost P Auto.Option.bind.c154.costIdx
        [encodeValue (chainAt t par st 4 i), .closure readFromC.lam0.costIdx []] ≤ 8720 := by
      rcases hca : chainAt t par st 4 i with _ | a
      · rw [Auto.Option.bind.c154.costEq_none P (by includes) _ _
          (fun a ↦ RunsApp.of_spec (readFromC.lam0.costSpec P (by includes) a))]
        omega
      · rw [Auto.Option.bind.c154.costEq_some P (by includes) _ _ _
          (fun a ↦ RunsApp.of_spec (readFromC.lam0.costSpec P (by includes) a)),
          appCost_fn, List.nil_append]
        erw [readFromC.lam0.costEq P (by includes)]
        have hlen := chainAt_length t par st 4 i a hca
        have := chainInputFast_cost P (by includes) a (by omega)
        simp only [List.length_nil]
        omega
    have hd := digestOf_cost P (by includes) e.2.2.2
    have h1 := limbs_two (show i < 2 ^ 128 by omega)
    have h2 := limbs_two (show i + 1 < 2 ^ 128 by omega)
    simp only [List.length_cons]
    rcases hX : (chainAt t par st 4 i).bind chainInputFast with _ | m
    · simp only; omega
    · simp only; omega

/-! ## The index -/

section Index

open LeanVM.Cost.Extractor Recursion.ErasureCost

attribute [local instance] lexOrd

/-- **Two lists merged into several hits**, keys of four words and a length below `2^64`: `165` an
entry and `7`. -/
theorem mergeMany_cost (hP : Includes P mergeManyC.costDeps) :
    ∀ (a b : List IndexEntry), (∀ e ∈ a, PreKey e.1) → (∀ e ∈ b, PreKey e.1) →
      machineCost P mergeManyC.costIdx [encodeValue a, encodeValue b] ≤
        165 * (a.length + b.length) + 7
  | [], b, _, _ => by rw [mergeManyC.costEq P hP]; simp
  | x :: a, [], _, _ => by rw [mergeManyC.costEq P hP]; simp; omega
  | x :: a, y :: b, ha, hb => by
    rw [mergeManyC.costEq_cons P hP]
    simp only [List.mem_cons, forall_eq_or_imp] at ha hb
    have h1 := keyCompare_cost P (by includes) (by includes) x.1 y.1 hb.1.1
    have i1 := mergeMany_cost hP a (y :: b) ha.2
      (by simpa [List.mem_cons, forall_eq_or_imp] using hb)
    have i2 := mergeMany_cost hP a b ha.2 hb.2
    have i3 := mergeMany_cost hP (x :: a) b (by simpa [List.mem_cons, forall_eq_or_imp] using ha)
      hb.2
    have hl1 : limbCount x.1.2 = 1 := limbs_of_lt ha.1.2
    have hl2 : limbCount y.1.2 = 1 := limbs_of_lt hb.1.2
    simp only [List.length_cons] at i1 i2 i3 ⊢
    rw [hl1, hl2]
    cases hco : compareOn (fun x ↦ x.1) x.1 y.1 <;> cases hc : compare x.1 y.1 <;>
      simp only [max_self] <;> (try split_ifs) <;> omega
termination_by a b => a.length + b.length

theorem mem_mergeMany {a b : List IndexEntry} {z : IndexEntry} (h : z ∈ mergeMany a b) :
    (∃ e ∈ a, e.1 = z.1) ∨ (∃ e ∈ b, e.1 = z.1) := by
  induction a, b using mergeMany.induct with
  | case1 b => simp only [mergeMany] at h; exact .inr ⟨z, h, rfl⟩
  | case2 a ha => simp only [mergeMany] at h; exact .inl ⟨z, h, rfl⟩
  | case3 x a y b hc ih =>
    simp only [mergeMany, hc] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨z, List.mem_cons_self, rfl⟩
    · rcases ih h with ⟨e, he, hz⟩ | ⟨e, he, hz⟩
      · exact .inl ⟨e, List.mem_cons_of_mem _ he, hz⟩
      · exact .inr ⟨e, he, hz⟩
  | case4 x a y b hc ih =>
    simp only [mergeMany, hc] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨x, List.mem_cons_self, rfl⟩
    · rcases ih h with ⟨e, he, hz⟩ | ⟨e, he, hz⟩
      · exact .inl ⟨e, List.mem_cons_of_mem _ he, hz⟩
      · exact .inr ⟨e, List.mem_cons_of_mem _ he, hz⟩
  | case5 x a y b hc ih =>
    simp only [mergeMany, hc] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr ⟨z, List.mem_cons_self, rfl⟩
    · rcases ih h with ⟨e, he, hz⟩ | ⟨e, he, hz⟩
      · exact .inl ⟨e, he, hz⟩
      · exact .inr ⟨e, List.mem_cons_of_mem _ he, hz⟩

theorem length_mergeMany_le : ∀ a b : List IndexEntry, (mergeMany a b).length ≤ a.length + b.length
  | [], b => by simp [mergeMany]
  | x :: a, [] => by simp [mergeMany]
  | x :: a, y :: b => by
    rw [mergeMany]
    have h1 := length_mergeMany_le a (y :: b)
    have h2 := length_mergeMany_le a b
    have h3 := length_mergeMany_le (x :: a) b
    simp only [List.length_cons] at *
    split <;> simp only [List.length_cons] <;> omega
termination_by a b => a.length + b.length

theorem keys_sortMany :
    ∀ (l : List IndexEntry), (∀ e ∈ l, PreKey e.1) → ∀ e ∈ sortMany l, PreKey e.1
  | [], _ => by simp [sortMany]
  | [x], h => by simpa [sortMany] using h
  | x :: y :: l, h => by
    have := length_splitHalves (x :: y :: l)
    rw [sortMany]
    intro e he
    rcases mem_mergeMany he with ⟨e', he', hk⟩ | ⟨e', he', hk⟩
    · rw [← hk]; exact keys_sortMany _ (fun z hz ↦ h z (mem_splitHalves (.inl hz))) e' he'
    · rw [← hk]; exact keys_sortMany _ (fun z hz ↦ h z (mem_splitHalves (.inr hz))) e' he'
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

theorem length_sortMany_le : ∀ l : List IndexEntry, (sortMany l).length ≤ l.length
  | [] => by simp [sortMany]
  | [x] => by simp [sortMany]
  | x :: y :: l => by
    have := length_splitHalves (x :: y :: l)
    rw [sortMany]
    refine (length_mergeMany_le _ _).trans ?_
    have h1 := length_sortMany_le (splitHalves (x :: y :: l)).1
    have h2 := length_sortMany_le (splitHalves (x :: y :: l)).2
    simp only [List.length_cons] at this ⊢
    omega
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

/-- **The index's merge sort** of at most `2^D` entries: at most `210` an entry a level and `11`. -/
theorem sortMany_cost (hP : Includes P sortManyC.costDeps) :
    ∀ (D : ℕ) (l : List IndexEntry), l.length ≤ 2 ^ D → (∀ e ∈ l, PreKey e.1) →
      machineCost P sortManyC.costIdx [encodeValue l] ≤ 210 * l.length * D + 11 := by
  intro D
  induction D with
  | zero =>
    intro l hl _
    match l, hl with
    | [], _ => rw [sortManyC.costEq P hP]; simp
    | [x], _ => rw [sortManyC.costEq P hP]; simp
  | succ D ih =>
    intro l hl hok
    match l, hl, hok with
    | [], _, _ => rw [sortManyC.costEq P hP]; simp
    | [x], _, _ => rw [sortManyC.costEq P hP]; simp
    | x :: y :: l, hl, hok =>
      rw [sortManyC.costEq P hP]
      dsimp only
      obtain ⟨hl1, hl2⟩ := length_splitHalves (x :: y :: l)
      have hs := splitHalves_cost P (by includes) (x :: y :: l)
      have hok1 : ∀ e ∈ (splitHalves (x :: y :: l)).1, PreKey e.1 :=
        fun e he ↦ hok e (mem_splitHalves (.inl he))
      have hok2 : ∀ e ∈ (splitHalves (x :: y :: l)).2, PreKey e.1 :=
        fun e he ↦ hok e (mem_splitHalves (.inr he))
      generalize splitHalves (x :: y :: l) = p at hl1 hl2 hok1 hok2 ⊢
      have hp2 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
      simp only [List.length_cons] at hl hl1 hl2 hs ⊢
      have ia := ih p.1 (by omega) hok1
      have ib := ih p.2 (by omega) hok2
      have hm := mergeMany_cost P (by includes) (sortMany p.1) (sortMany p.2)
        (keys_sortMany _ hok1) (keys_sortMany _ hok2)
      have hsa := length_sortMany_le p.1
      have hsb := length_sortMany_le p.2
      have hZ : 210 * (l.length + 1 + 1) * (D + 1) =
          210 * p.1.length * D + 210 * p.2.length * D + 210 * (l.length + 2) := by
        rw [hl1, hl2]
        have : l.length + 1 + 1 = (l.length + 1 + 1 + 1) / 2 + (l.length + 1 + 1) / 2 := by omega
        conv_lhs => rw [this]
        ring_nf
        omega
      rw [hZ]
      have hef : p.1.length + p.2.length = l.length + 2 := by omega
      have hm' : machineCost P mergeManyC.costIdx [encodeValue (sortMany p.1),
          encodeValue (sortMany p.2)] ≤ 165 * (l.length + 2) + 7 := by
        have : (sortMany p.1).length + (sortMany p.2).length ≤ l.length + 2 := by omega
        nlinarith
      generalize 210 * p.1.length * D = A at ia ⊢
      generalize 210 * p.2.length * D = B at ib ⊢
      omega

/-- **The fast index** of at most `2^D` inputs of lengths below `2^64`: at most `210` an input a
level, `60` an input and `30`. -/
theorem fastIndex_cost (hP : Includes P fastIndexC.costDeps) (D : ℕ)
    (found : List (Bytes × Digest × ℕ)) (hl : found.length ≤ 2 ^ D)
    (hn : ∀ p ∈ found, p.2.2 < 2 ^ 64) :
    machineCost P fastIndexC.costIdx [encodeValue found] ≤
      210 * found.length * D + 60 * found.length + 30 := by
  rw [fastIndexC.costEq P hP]
  have h1 := map_cost P (by includes) pairEntryOf (.closure fastIndexC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (fastIndexC.lam0.costSpec P (by includes) a)) 45 found (fun a _ ↦ by
      rw [appCost_fn, List.nil_append, fastIndexC.lam0.costEq P (by includes), List.length_nil,
        pairEntryOfC.costEq P (by includes)]
      simp)
  have hk : ∀ e ∈ found.map pairEntryOf, PreKey e.1 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact ⟨by simp [pairEntryOf], hn p hp⟩
  have h2 := sortMany_cost P (by includes) D (found.map pairEntryOf) (by simpa using hl) hk
  have h3 := length_sortMany_le (found.map pairEntryOf)
  simp only [List.length_map] at h2 h3
  omega

end Index

/-! ## The reader -/

theorem innerKeys_callEntries : ∀ record : PermutationTranscript,
    ∀ e ∈ callEntries record, limbCount e.2.1 ≤ 8
  | [] => by simp [callEntries]
  | (.forward x, y) :: r => by
    simp only [callEntries, List.mem_cons, forall_eq_or_imp]
    exact ⟨limbs_capKey x, innerKeys_callEntries r⟩
  | (.inverse _, _) :: r => by simpa [callEntries] using innerKeys_callEntries r

theorem length_callEntries_le : ∀ record : PermutationTranscript,
    (callEntries record).length ≤ record.length
  | [] => le_rfl
  | (.forward _, _) :: r => by
    simp only [callEntries, List.length_cons]; have := length_callEntries_le r; omega
  | (.inverse _, _) :: r => by
    simp only [callEntries, List.length_cons]; have := length_callEntries_le r; omega

theorem parentsWithin_table (t : Array TableEntry) (kst : ℕ) (l : List TableEntry) :
    ParentsWithin t (l.map (parentOf t kst)).toArray := by
  intro v hv j hj
  rw [List.toList_toArray] at hv
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hv
  unfold parentOf at hj
  split at hj
  · cases hj
  · obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨f, hf, -⟩ := searchPos_spec t _ 0 t.size a ha
    have := (Array.getElem?_eq_some_iff.mp hf).1
    omega

theorem readFrom_lengths (t : Array TableEntry) (par : Array (Option ℕ)) (st : KeccakState) :
    ∀ (i : ℕ) (l : List TableEntry), ∀ p ∈ readFrom t par st i l, p.2.2 ≤ 512
  | _, [] => by simp [readFrom]
  | i, e :: l => by
    rw [readFrom]
    split
    · next m hm =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · obtain ⟨lanes, hl, hc⟩ := Option.bind_eq_some_iff.mp hm
        have hlen := chainInputFast_length hc
        have := (chainInputFast_eq_some hc).1
        have h3 := (chainInput_eq_some.mp this).2
        simp only
        omega
      · exact readFrom_lengths t par st (i + 1) l p hp
    · exact readFrom_lengths t par st (i + 1) l

theorem length_readFrom_le (t : Array TableEntry) (par : Array (Option ℕ)) (st : KeccakState) :
    ∀ (i : ℕ) (l : List TableEntry), (readFrom t par st i l).length ≤ l.length
  | _, [] => by simp [readFrom]
  | i, e :: l => by
    rw [readFrom]
    have := length_readFrom_le t par st (i + 1) l
    split <;> simp only [List.length_cons] <;> omega

/-- **The steps of the reader a call of the record**, at sorted tables of `D` levels: the
entries, the answer table's sort and a parent's binary search, `140` a level and `13300`; the
index's merge sort, `210` a level and `80`. -/
@[expose] def readCallPrice (D : ℕ) : ℕ := 350 * D + 13380

/-- **The reader's steps once**: `40` a level and `500`. -/
@[expose] def readFixedPrice (D : ℕ) : ℕ := 40 * D + 500

theorem readTriples_cost (hP : Includes P readTriplesC.costDeps) (st : KeccakState)
    (record : PermutationTranscript) {D : ℕ} (hD : record.length + 2 ≤ 2 ^ D)
    (h126 : record.length < 2 ^ 126) :
    machineCost P readTriplesC.costIdx [encodeValue st, encodeValue record] ≤
      (140 * D + 13300) * record.length + 40 * D + 400 := by
  rw [readTriplesC.costEq P hP]
  set E := callEntries record
  set l := sortFirst E
  set t := l.toArray
  have hE : E.length ≤ record.length := length_callEntries_le record
  have hl : l.length ≤ E.length := length_sortFirst_le E
  have hts : t.size = l.length := by simp [t]
  have h1 := callEntries_cost' P (by includes) record
  have h2 := sortFirst_cost P (by includes) D E (by omega) (by omega)
    (keysWithin_callEntries record)
  have h3 := capKey_cost P (by includes) st
  have hkeys : ∀ e ∈ t.toList, limbCount e.1 ≤ 8 := keysWithin_table record
  have h4 := map_cost P (by includes) (parentOf t (capKey st))
    (.closure readTriplesC.lam0.costIdx [encodeValue t, encodeValue l, encodeValue (capKey st)])
    (fun a ↦ RunsApp.of_spec (readTriplesC.lam0.costSpec P (by includes) t l (capKey st) a))
    (75 * D + 100) l (fun e he ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [readTriplesC.lam0.costEq P (by includes)]
      have := parentOf_cost P (by includes) t (capKey st) e (by omega) hkeys
        (innerKeys_callEntries record e (mem_sortFirst he)) (limbs_capKey st) (D := D) (by omega)
      omega)
  have h5 := readFrom_cost P (by includes) t (l.map (parentOf t (capKey st))).toArray st (by omega)
    (by simp [hts]) (parentsWithin_table t _ l) l 0 (by omega)
  simp only [List.length_map] at h4 ⊢
  have e1 : (140 * D + 13300) * record.length =
      140 * D * record.length + 13300 * record.length := by ring
  have m1 : (65 * E.length + 40) * D ≤ 65 * record.length * D + 40 * D := by nlinarith
  have m2 : (75 * D + 100 + 13) * l.length ≤ 75 * D * record.length + 113 * record.length := by
    nlinarith
  rw [e1]
  nlinarith

theorem readTriples_lengths (st : KeccakState) (record : PermutationTranscript) :
    ∀ p ∈ readTriples st record, p.2.2 ≤ 512 :=
  readFrom_lengths _ _ st 0 _

theorem length_readTriples_le (st : KeccakState) (record : PermutationTranscript) :
    (readTriples st record).length ≤ record.length :=
  (length_readFrom_le _ _ st 0 _).trans ((length_sortFirst_le _).trans
    (length_callEntries_le record))

/-- **The record reader's price**: on a record of `N` calls, `N + 2 ≤ 2^D` and `N < 2^126`, at most
`readCallPrice D` a call and `readFixedPrice D`. -/
theorem readRecord_cost (hP : Includes P readRecordC.costDeps) (pr : PreparedRoot)
    (record : PermutationTranscript) {D : ℕ} (hD : record.length + 2 ≤ 2 ^ D)
    (h126 : record.length < 2 ^ 126) :
    machineCost P readRecordC.costIdx [encodeValue pr, encodeValue record] ≤
      readCallPrice D * record.length + readFixedPrice D := by
  rw [readRecordC.costEq P hP]
  have h1 := readTriples_cost P (by includes) pr.2.2.1 record hD h126
  have hl := length_readTriples_le pr.2.2.1 record
  have h2 := fastIndex_cost P (by includes) D (readTriples pr.2.2.1 record) (by omega)
    (fun p hp ↦ by have := readTriples_lengths pr.2.2.1 record p hp; omega)
  have h3 := map_cost P (by includes) (fun p : Bytes × Digest × ℕ ↦ p.1)
    (.closure readRecordC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (readRecordC.lam0.costSpec P (by includes) a)) 5
    (readTriples pr.2.2.1 record) (fun a _ ↦ by
      rw [appCost_fn, List.nil_append, readRecordC.lam0.costEq P (by includes), List.length_nil]
      omega)
  unfold readCallPrice readFixedPrice
  have m : 210 * (readTriples pr.2.2.1 record).length * D ≤ 210 * record.length * D := by
    nlinarith
  nlinarith

end

end Recursion.Record
