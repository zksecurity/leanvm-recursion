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
      machineCost P Auto.Recursion.Record.hornerKey.c1136.costIdx [encodeValue ws, encodeValue acc] ≤
        27 * ws.length + 3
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

theorem length_mergeFirst_le : ∀ a b : List TableEntry, (mergeFirst a b).length ≤ a.length + b.length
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
      machineCost P mergeFirstC.costIdx [encodeValue a, encodeValue b] ≤ 45 * (a.length + b.length) + 5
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

theorem mem_sortFirst : ∀ {l : List TableEntry} {e : TableEntry}, e ∈ sortFirst l → e ∈ l
  | [], _, h => by simp [sortFirst] at h
  | [x], _, h => by simpa [sortFirst] using h
  | x :: y :: l, e, h => by
    rw [sortFirst] at h
    rcases mem_mergeFirst h with h | h
    · exact List.mem_of_mem_take (mem_sortFirst h)
    · exact List.mem_of_mem_drop (mem_sortFirst h)
termination_by l => l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

theorem length_sortFirst_le : ∀ l : List TableEntry, (sortFirst l).length ≤ l.length
  | [] => by simp [sortFirst]
  | [x] => by simp [sortFirst]
  | x :: y :: l => by
    rw [sortFirst]
    refine (length_mergeFirst_le _ _).trans ?_
    have h1 := length_sortFirst_le ((x :: y :: l).take ((l.length + 2) / 2))
    have h2 := length_sortFirst_le ((x :: y :: l).drop ((l.length + 2) / 2))
    simp only [List.length_take, List.length_drop, List.length_cons] at h1 h2 ⊢
    omega
termination_by l => l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- **The merge sort** of at most `2^D` entries: at most `100` an entry a level, `10` an entry and
`10`. -/
theorem sortFirst_cost (hP : Includes P sortFirstC.costDeps) :
    ∀ (D : ℕ) (l : List TableEntry), l.length ≤ 2 ^ D → 2 ^ D < 2 ^ 64 → KeysWithin l →
      machineCost P sortFirstC.costIdx [encodeValue l] ≤ 100 * l.length * D + 10 * l.length + 10 := by
  intro D
  induction D with
  | zero =>
    intro l hl _ _
    match l, hl with
    | [], _ => rw [sortFirstC.costEq P hP]; simp
    | [x], _ => rw [sortFirstC.costEq P hP]; simp
  | succ D ih =>
    intro l hl h64 hk
    match l, hl, hk with
    | [], _, _ => rw [sortFirstC.costEq P hP]; simp
    | [x], _, _ => rw [sortFirstC.costEq P hP]; simp
    | x :: y :: l, hl, hk =>
      rw [sortFirstC.costEq P hP]
      dsimp only
      have hp : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
      simp only [List.length_cons] at hl
      have hD : 2 ^ D < 2 ^ 64 := by omega
      set h := (l.length + 2) / 2
      have hl1 : ((x :: y :: l).take h).length = h := by simp [h]; omega
      have hl2 : ((x :: y :: l).drop h).length = l.length + 2 - h := by simp
      have hk1 : KeysWithin ((x :: y :: l).take h) := fun e he ↦ hk e (List.mem_of_mem_take he)
      have hk2 : KeysWithin ((x :: y :: l).drop h) := fun e he ↦ hk e (List.mem_of_mem_drop he)
      have i1 := ih _ (by rw [hl1]; omega) hD hk1
      have i2 := ih _ (by rw [hl2]; omega) hD hk2
      have m := mergeFirst_cost P (by includes) _ _
        (fun e he ↦ hk1 e (mem_sortFirst he)) (fun e he ↦ hk2 e (mem_sortFirst he))
      have s1 := length_sortFirst_le ((x :: y :: l).take h)
      have s2 := length_sortFirst_le ((x :: y :: l).drop h)
      have hlen := length_cost P (by includes) l (by omega)
      have ht := take_cost P (by includes) h (x :: y :: l) (by omega)
      have hd := drop_cost P (by includes) h (x :: y :: l) (by omega)
      rw [hl1] at i1 s1
      rw [hl2] at i2 s2
      rw [limbs_of_lt (by omega : l.length + 2 < 2 ^ 64), limbs_of_lt (by omega : l.length < 2 ^ 64)]
      have e1 : 100 * h * D + 100 * (l.length + 2 - h) * D = 100 * (l.length + 2) * D := by
        rw [← Nat.add_mul, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      have e2 : 100 * (l.length + 1 + 1) * (D + 1) =
          100 * (l.length + 2) * D + 100 * (l.length + 2) := by
        ring
      simp only [List.length_cons, max_self]
      rw [e2]
      omega

/-! ## The parents -/

theorem keysWithin_table (record : PermutationTranscript) :
    ∀ e ∈ (sortFirst (callEntries record)).toArray.toList, limbCount e.1 ≤ 8 := by
  intro e he
  rw [List.toList_toArray] at he
  exact keysWithin_callEntries record e (mem_sortFirst he)

/-- **A binary search** in a table of fewer than `2^62` entries with keys of eight limbs, for a key
of eight limbs, among `[lo, hi)` with `hi - lo < 2^D`: at most `70` a level and `10`. -/
theorem searchPos_cost (hP : Includes P searchPosC.costDeps) (t : Array TableEntry) (k : ℕ)
    (ht : t.size < 2 ^ 62) (hkeys : ∀ e ∈ t.toList, limbCount e.1 ≤ 8) (hk : limbCount k ≤ 8) :
    ∀ (D lo hi : ℕ), hi - lo < 2 ^ D → lo ≤ hi → hi ≤ t.size →
      machineCost P searchPosC.costIdx [encodeValue t, encodeValue k, encodeValue lo, encodeValue hi] ≤
        70 * D + 10 := by
  intro D
  induction D with
  | zero =>
    intro lo hi h hlo hhi
    rw [searchPosC.costEq P hP]
    have hl1 : limbCount lo = 1 := limbs_of_lt (by omega)
    have hl2 : limbCount hi = 1 := limbs_of_lt (by omega)
    rw [hl1, hl2, ite_of_false (by omega)]
    omega
  | succ D ih =>
    intro lo hi h hlo hhi
    rw [searchPosC.costEq P hP]
    have hl1 : limbCount lo = 1 := limbs_of_lt (by omega)
    have hl2 : limbCount hi = 1 := limbs_of_lt (by omega)
    have hl3 : limbCount (lo + hi) = 1 := limbs_of_lt (by omega)
    have hl4 : limbCount ((lo + hi) / 2) = 1 := limbs_of_lt (by omega)
    have hl5 : limbCount ((lo + hi) / 2 + 1) = 1 := limbs_of_lt (by omega)
    have hl6 : limbCount t.size = 1 := limbs_of_lt (by omega)
    have hp : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
    rw [hl1, hl2, hl3, hl4, hl5, hl6]
    by_cases hlh : lo < hi
    · rw [ite_of_true hlh]
      have hmid : (lo + hi) / 2 < t.size := by omega
      rw [ite_of_true hmid]
      rcases hte : t[(lo + hi) / 2]? with _ | e
      · simp only
        omega
      · simp only
        have he : limbCount e.1 ≤ 8 := hkeys e (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hte))
        have i1 := ih ((lo + hi) / 2 + 1) hi (by omega) (by omega) hhi
        have i2 := ih lo ((lo + hi) / 2) (by omega) (by omega) (by omega)
        have hm : max (limbCount e.1) (limbCount k) ≤ 8 := max_le he hk
        split_ifs <;> omega
    · rw [ite_of_false hlh]
      omega

/-- **A parent**: at most `70` a level of the table and `80`. -/
theorem parentOf_cost (hP : Includes P parentOfC.costDeps) (t : Array TableEntry) (kst : ℕ)
    (e : TableEntry) (ht : t.size < 2 ^ 62) (hkeys : ∀ e ∈ t.toList, limbCount e.1 ≤ 8)
    (he : limbCount e.2.1 ≤ 8) (hkst : limbCount kst ≤ 8) {D : ℕ} (hD : t.size < 2 ^ D) :
    machineCost P parentOfC.costIdx [encodeValue t, encodeValue kst, encodeValue e] ≤ 70 * D + 80 := by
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
        rw [limbs_of_lt (by omega : a < 2 ^ 64), limbs_of_lt (by omega : a + 1 < 2 ^ 64)]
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

/-- **A chain of at most four calls**, its parents read off an array: at most `900` a call. -/
theorem chainAt_cost (hP : Includes P Auto.Recursion.Record.chainAt.c1148.costDeps)
    (t : Array TableEntry) (par : Array (Option ℕ)) (st : KeccakState) (ht : t.size < 2 ^ 62)
    (hpar : par.size = t.size) (hpw : ParentsWithin t par) :
    ∀ (n i : ℕ), n ≤ 4 → i < t.size →
      machineCost P Auto.Recursion.Record.chainAt.c1148.costIdx
        [encodeValue t, encodeValue par, encodeValue st, encodeValue n, encodeValue i] ≤ 900 * n + 5
  | 0, i, _, _ => by rw [Auto.Recursion.Record.chainAt.c1148.costEq_zero P hP]
  | n + 1, i, hn, hi => by
    rw [Auto.Recursion.Record.chainAt.c1148.costEq_succ P hP]
    have hl : limbCount (n + 1) = 1 := limbs_of_lt (by omega)
    have hts : limbCount t.size = 1 := limbs_of_lt (by omega)
    have hps : limbCount par.size = 1 := limbs_of_lt (by omega)
    have hli : limbCount i = 1 := limbs_of_lt (by omega)
    have hip : i < par.size := by omega
    have hr := rateXorFast_cost P (by includes)
    rw [hl, hts, hps, hli, ite_of_true hi, ite_of_true hip]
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
    rw [limbs_of_lt (by omega : k + 1 < 2 ^ 64), limbs_of_lt (by omega : k < 2 ^ 64),
      ite_of_true hk]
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

theorem lanesBytes_cost (hP : Includes P Auto.Recursion.Record.lanesBytes.c1150.costDeps) :
    ∀ ws : List UInt64,
      machineCost P Auto.Recursion.Record.lanesBytes.c1150.costIdx [encodeValue ws] ≤ 82 * ws.length + 3
  | [] => by rw [Auto.Recursion.Record.lanesBytes.c1150.costEq_nil P hP]; simp
  | w :: ws => by
    rw [Auto.Recursion.Record.lanesBytes.c1150.costEq_cons P hP]
    have := lanesBytes_cost hP ws
    simp only [List.length_cons]
    omega

theorem laneBeq_cost (hP : Includes P Auto.List.beq.c1153.costDeps) :
    ∀ a b : List UInt64,
      machineCost P Auto.List.beq.c1153.costIdx [encodeValue a, encodeValue b] ≤ 15 * a.length + 7
  | [], b => by rw [Auto.List.beq.c1153.costEq P hP]; cases b <;> simp
  | x :: a, [] => by rw [Auto.List.beq.c1153.costEq P hP]; simp
  | x :: a, y :: b => by
    rw [Auto.List.beq.c1153.costEq_cons P hP]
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
  set k := if L.length = 17 then 8 else if L.length = 51 then 48 else if L.length = 68 then 64 else 0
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
theorem readFrom_cost (hP : Includes P Auto.Recursion.Record.readFrom.c1157.costDeps)
    (t : Array TableEntry) (par : Array (Option ℕ)) (st : KeccakState) (ht : t.size < 2 ^ 62)
    (hpar : par.size = t.size) (hpw : ParentsWithin t par) :
    ∀ (l : List TableEntry) (i : ℕ), i + l.length ≤ t.size →
      machineCost P Auto.Recursion.Record.readFrom.c1157.costIdx
        [encodeValue t, encodeValue par, encodeValue st, encodeValue i, encodeValue l] ≤
          12500 * l.length + 3
  | [], i, _ => by rw [Auto.Recursion.Record.readFrom.c1157.costEq_nil P hP]; simp
  | e :: l, i, hi => by
    rw [Auto.Recursion.Record.readFrom.c1157.costEq_cons P hP]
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
    have h1 : limbCount i = 1 := limbs_of_lt (by omega)
    have h2 : limbCount (i + 1) = 1 := limbs_of_lt (by omega)
    rw [h1, h2]
    simp only [List.length_cons]
    rcases hX : (chainAt t par st 4 i).bind chainInputFast with _ | m
    · simp only; omega
    · simp only; omega

end

end Recursion.Record
