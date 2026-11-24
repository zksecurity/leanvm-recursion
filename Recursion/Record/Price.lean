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
* `searchTable_cost`: a binary search, `70` a level and `10`;
* `walkLanes_cost`: a chain of at most four calls, four searches and their lanes;
* `chainInputFast_cost`: the input a chain spells, read off its lanes;
* **`readRecord_cost`**: the reader, `readCallPrice D` a call and `readFixedPrice`.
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
