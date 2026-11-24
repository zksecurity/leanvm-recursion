/-
  Recursion.Record.Read

  The record reader: the list read off the record of the adversary's calls and its index, as
  functions of leanVM's cost machine, compiled.
-/

module

public import RecursionStatement.Salted.Statement
public import Recursion.ErasureCost.Build
public import LeanVM.Cost.FastLib
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# The record reader

The reader computes the list read off a record (`recordList`,
`RecursionStatement/Salted/Record.lean`) and the index of the list, from the key's state and the
record. It reads the capacity of a state as one number (`capKey`, eight limbs), so that a comparison
of two capacities is one comparison of numbers.

* `callEntries record`: for each forward call, its answer's capacity, its input's capacity, its
  input and its answer;
* `sortFirst`: a merge sort by the answer's capacity, neighbouring runs merged until one is left,
  which keeps the first of the entries of one capacity (`mergeFirst`); the answer table, as an
  array;
* `parentOf t kst e`: the parent of an entry, the key's state or the position of the table's entry
  whose answer has the capacity of its input, found by one binary search (`searchPos`);
* `chainAt t par st n i`: the chain from the key's state `st` to the input of the entry at position
  `i`, through at most `n` calls, each parent read off the array `par`, the lanes it absorbs;
* `chainInputFast lanes`: the input a chain spells, read off its lanes, with its length: a chain of
  `17`, `51` or `68` lanes spells the bytes of its first `8`, `48` or `64` lanes if its other lanes
  are their padding (`padLanes`);
* `readTriples st record`: for each entry of the table, the input its chain spells with the first
  four lanes of the entry's answer, its digest, and its length;
* `fastIndex`: the index of the inputs, one merge sort by their digests and lengths, entries of one
  key merged into several hits without comparing them;
* **`readRecord pr record`**: the prepared output, the prepared root `pr` with the index, and the
  list.
-/

namespace Recursion.Record

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Extraction.Fast Common Recursion.Salted

public section

/-! ## Capacities -/

/-- **A number from its digits in base `2^64`**, the highest first, after the accumulator `acc`. -/
@[expose] def hornerKey : List UInt64 → ℕ → ℕ
  | [], acc => acc
  | w :: ws, acc => hornerKey ws (w.toNat + (acc <<< 64))

/-- **The capacity of a state as a number**: lanes `17` to `24`, lane `17` the lowest word. -/
@[expose] def capKey (s : KeccakState) : ℕ :=
  let a := s.toArray
  hornerKey [a.getD 24 0, a.getD 23 0, a.getD 22 0, a.getD 21 0, a.getD 20 0, a.getD 19 0,
    a.getD 18 0, a.getD 17 0] 0

/-- **An entry of the answer table**: the answer's capacity, then the input's capacity, the input
and the answer. -/
abbrev TableEntry : Type := ℕ × ℕ × KeccakState × KeccakState

/-- **The record's forward calls as entries**, in the record's order. -/
@[expose] def callEntries : PermutationTranscript → List TableEntry
  | [] => []
  | (q, y) :: record =>
    match q with
    | .forward x => (capKey y, capKey x, x, y) :: callEntries record
    | .inverse _ => callEntries record

/-! ## The answer table -/

/-- **Two lists sorted strictly by the answer's capacity merged**; of two entries of one capacity,
the first list's is kept (leanVM's `mergeNewer` at these keys). -/
@[expose] def mergeFirst : List TableEntry → List TableEntry → List TableEntry
  | [], b => b
  | a, [] => a
  | x :: a, y :: b =>
    if x.1 < y.1 then x :: mergeFirst a (y :: b)
    else if x.1 = y.1 then x :: mergeFirst a b
    else y :: mergeFirst (x :: a) b

/-- **Neighbouring runs merged**: the first and the second, the third and the fourth, and so on. -/
@[expose] def mergePairs : List (List TableEntry) → List (List TableEntry)
  | a :: b :: rest => mergeFirst a b :: mergePairs rest
  | rs => rs

/-- **Runs merged until one is left**, neighbouring runs at each of at most `n` passes. -/
@[expose] def mergeRuns : ℕ → List (List TableEntry) → List TableEntry
  | _, [] => []
  | _, [r] => r
  | 0, rs => rs.flatten
  | n + 1, rs => mergeRuns n (mergePairs rs)

/-- **A merge sort by the answer's capacity** that keeps, of the entries of one capacity, the
first: from runs of one entry, neighbouring runs merged until one is left, at most one pass an
entry. -/
@[expose] def sortFirst (l : List TableEntry) : List TableEntry :=
  mergeRuns l.length (l.map fun e ↦ [e])

/-- **A binary search for the capacity `k`** among the entries `[lo, hi)` of the table `t`: the
position of the entry of capacity `k`, if there is one. -/
@[expose] def searchPos (t : Array TableEntry) (k lo hi : ℕ) : Option ℕ :=
  if lo < hi then
    match t[(lo + hi) / 2]? with
    | none => none
    | some e =>
      if e.1 < k then searchPos t k ((lo + hi) / 2 + 1) hi
      else if e.1 = k then some ((lo + hi) / 2)
      else searchPos t k lo ((lo + hi) / 2)
  else none
termination_by hi - lo

/-- **The parent of an entry** in the table `t`: `0` if its input has the capacity `kst` of the
key's state; `i + 1` if the table's entry `i` has an answer of its input's capacity; none
otherwise. -/
@[expose] def parentOf (t : Array TableEntry) (kst : ℕ) (e : TableEntry) : Option ℕ :=
  if e.2.1 = kst then some 0 else (searchPos t e.2.1 0 t.size).map (· + 1)

/-! ## The chains -/

/-- **The rate of `x` XOR the rate of `s`**, lanes `0` to `16`. -/
@[expose] def rateXorFast (s x : KeccakState) : List UInt64 :=
  let a := s.toArray
  let b := x.toArray
  [a.getD 0 0 ^^^ b.getD 0 0, a.getD 1 0 ^^^ b.getD 1 0, a.getD 2 0 ^^^ b.getD 2 0,
    a.getD 3 0 ^^^ b.getD 3 0, a.getD 4 0 ^^^ b.getD 4 0, a.getD 5 0 ^^^ b.getD 5 0,
    a.getD 6 0 ^^^ b.getD 6 0, a.getD 7 0 ^^^ b.getD 7 0, a.getD 8 0 ^^^ b.getD 8 0,
    a.getD 9 0 ^^^ b.getD 9 0, a.getD 10 0 ^^^ b.getD 10 0, a.getD 11 0 ^^^ b.getD 11 0,
    a.getD 12 0 ^^^ b.getD 12 0, a.getD 13 0 ^^^ b.getD 13 0, a.getD 14 0 ^^^ b.getD 14 0,
    a.getD 15 0 ^^^ b.getD 15 0, a.getD 16 0 ^^^ b.getD 16 0]

/-- **The lanes a chain absorbs** from the key's state `st` to the input of the table's entry at
position `i`, through at most `n` calls, the parents read off the array `par`: the rate of the
input XOR the rate of the state before it, after the lanes to that state. The state before the
input is `st` at the parent `0`, and the answer of the table's entry `j` at the parent `j + 1`. -/
@[expose] def chainAt (t : Array TableEntry) (par : Array (Option ℕ)) (st : KeccakState) :
    ℕ → ℕ → Option (List UInt64)
  | 0, _ => none
  | n + 1, i =>
    match t[i]?, par[i]? with
    | some e, some (some 0) => some (rateXorFast st e.2.2.1)
    | some e, some (some (j + 1)) =>
      match t[j]? with
      | some f => (chainAt t par st n j).map (· ++ rateXorFast f.2.2.2 e.2.2.1)
      | none => none
    | _, _ => none

/-! ## The input a chain spells -/

/-- **The bytes of lanes**, eight a lane, little-endian. -/
@[expose] def lanesBytes : List UInt64 → Bytes
  | [] => []
  | w :: ws =>
    w.toUInt8 :: (w >>> 8).toUInt8 :: (w >>> 16).toUInt8 :: (w >>> 24).toUInt8 ::
      (w >>> 32).toUInt8 :: (w >>> 40).toUInt8 :: (w >>> 48).toUInt8 :: (w >>> 56).toUInt8 ::
        lanesBytes ws

/-- **The padding's lanes** after a message of whole lanes, to the end of a block of `j` more
lanes: the first byte `1`, zeros, the last byte `0x80`. -/
@[expose] def padLanes (j : ℕ) : List UInt64 :=
  1 :: List.replicate (j - 2) 0 ++ [0x8000000000000000]

/-- **The input a chain spells**, read off its lanes, with its length: a chain of `17`, `51` or
`68` lanes (one, three or four blocks) spells the bytes of its first `8`, `48` or `64` lanes, if its
other lanes are their padding. -/
@[expose] def chainInputFast (lanes : List UInt64) : Option (Bytes × ℕ) :=
  let n := lanes.length
  let k := if n = 17 then 8 else if n = 51 then 48 else if n = 68 then 64 else 0
  if k = 0 then none
  else if lanes.drop k == padLanes (n - k) then some (lanesBytes (lanes.take k), 8 * k) else none

/-! ## The reading -/

/-- **The digest of a state**: its first four lanes. -/
@[expose] def digestOf (y : KeccakState) : Digest :=
  #v[y.toArray.getD 0 0, y.toArray.getD 1 0, y.toArray.getD 2 0, y.toArray.getD 3 0]

/-- **The inputs read off the table's entries** from the position `i` on: for each entry, the input
its chain of at most four calls from the key's state spells, with the digest of the entry's answer
and the input's length. -/
@[expose] def readFrom (t : Array TableEntry) (par : Array (Option ℕ)) (st : KeccakState) :
    ℕ → List TableEntry → List (Bytes × Digest × ℕ)
  | _, [] => []
  | i, e :: l =>
    match (chainAt t par st 4 i).bind chainInputFast with
    | some m => (m.1, digestOf e.2.2.2, m.2) :: readFrom t par st (i + 1) l
    | none => readFrom t par st (i + 1) l

/-- **The inputs read off a record** from the key's state `st`, each with the digest of its chain's
last answer and its length: the answer table, the parent of each of its entries, found by one
binary search, then for each entry the input its chain spells. -/
@[expose] def readTriples (st : KeccakState) (record : PermutationTranscript) :
    List (Bytes × Digest × ℕ) :=
  let l := sortFirst (callEntries record)
  let t := l.toArray
  let par := (l.map (parentOf t (capKey st))).toArray
  readFrom t par st 0 l

/-! ## The index -/

/-- **An input's entry of the index**: its digest's words and its length, the input as a hit. -/
@[expose] def pairEntryOf (p : Bytes × Digest × ℕ) : ErasureCost.IndexEntry :=
  ((p.2.1.toList, p.2.2), .one p.1)

attribute [local instance] lexOrd

/-- **Two lists sorted strictly by key merged**; two entries of one key merged into several hits.
-/
@[expose] def mergeMany : List ErasureCost.IndexEntry → List ErasureCost.IndexEntry →
    List ErasureCost.IndexEntry
  | [], b => b
  | a, [] => a
  | x :: a, y :: b =>
    match compare x.1 y.1 with
    | .lt => x :: mergeMany a (y :: b)
    | .eq => (x.1, .many) :: mergeMany a b
    | .gt => y :: mergeMany (x :: a) b

/-- **A merge sort** of entries by key, entries of one key merged into several hits. -/
@[expose] def sortMany : List ErasureCost.IndexEntry → List ErasureCost.IndexEntry
  | [] => []
  | [x] => [x]
  | x :: y :: l =>
    let p := ErasureCost.splitHalves (x :: y :: l)
    mergeMany (sortMany p.1) (sortMany p.2)
termination_by l => l.length
decreasing_by
  all_goals
    have := ErasureCost.length_splitHalves (x :: y :: l)
    simp only [List.length_cons] at this ⊢
    omega

theorem ascending_mergeMany {a b : List ErasureCost.IndexEntry} (ha : Ascending a)
    (hb : Ascending b) : Ascending (mergeMany a b) := by
  have hmem : ∀ {a b : List ErasureCost.IndexEntry} {z : ErasureCost.IndexEntry},
      z ∈ mergeMany a b → (∃ e ∈ a, e.1 = z.1) ∨ (∃ e ∈ b, e.1 = z.1) := by
    intro a b z h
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
  induction a, b using mergeMany.induct with
  | case1 b => simpa [mergeMany] using hb
  | case2 a _ => simpa [mergeMany] using ha
  | case3 x a y b hc ih =>
    simp only [Ascending, List.pairwise_cons] at ha hb
    simp only [mergeMany, hc, Ascending, List.pairwise_cons]
    refine ⟨fun z hz ↦ ?_, ih ha.2 (List.pairwise_cons.2 hb)⟩
    rcases hmem hz with ⟨e, he, hze⟩ | ⟨e, he, hze⟩
    · rw [← hze]; exact ha.1 e he
    · rcases List.mem_cons.1 he with rfl | he
      · rw [← hze]; exact hc
      · rw [← hze]; exact Std.TransCmp.lt_trans hc (hb.1 e he)
  | case4 x a y b hc ih =>
    simp only [Ascending, List.pairwise_cons] at ha hb
    simp only [mergeMany, hc, Ascending, List.pairwise_cons]
    refine ⟨fun z hz ↦ ?_, ih ha.2 hb.2⟩
    rcases hmem hz with ⟨e, he, hze⟩ | ⟨e, he, hze⟩
    · rw [← hze]; exact ha.1 e he
    · have hxy : x.1 = y.1 := Std.LawfulEqOrd.eq_of_compare hc
      rw [← hze, hxy]; exact hb.1 e he
  | case5 x a y b hc ih =>
    simp only [Ascending, List.pairwise_cons] at ha hb
    simp only [mergeMany, hc, Ascending, List.pairwise_cons]
    have hyx : compare y.1 x.1 = .lt := Std.OrientedCmp.gt_iff_lt.1 hc
    refine ⟨fun z hz ↦ ?_, ih (List.pairwise_cons.2 ha) hb.2⟩
    rcases hmem hz with ⟨e, he, hze⟩ | ⟨e, he, hze⟩
    · rcases List.mem_cons.1 he with rfl | he
      · rw [← hze]; exact hyx
      · rw [← hze]; exact Std.TransCmp.lt_trans hyx (ha.1 e he)
    · rw [← hze]; exact hb.1 e he

theorem ascending_sortMany : ∀ l : List ErasureCost.IndexEntry, Ascending (sortMany l)
  | [] => by simp [sortMany, Ascending]
  | [x] => by simp [sortMany, Ascending]
  | x :: y :: l => by
    have := ErasureCost.length_splitHalves (x :: y :: l)
    rw [sortMany]
    exact ascending_mergeMany (ascending_sortMany _) (ascending_sortMany _)
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons] at this ⊢; omega

/-- **The index of the inputs read off a record**: a sorted map of one level holding their entries
sorted by key, entries of one key merged into several hits. Where the inputs are distinct, it
answers as the index built in one go (`buildIndex`). -/
@[expose] def fastIndex (found : List (Bytes × Digest × ℕ)) :
    SortedMap (List UInt64 × ℕ) Hits :=
  ⟨[⟨1, (sortMany (found.map pairEntryOf)).toArray,
    by simpa using ascending_sortMany (found.map pairEntryOf)⟩]⟩

/-- **The record reader** on a prepared root and a record: the prepared output, the root with the
index of the inputs read off the record, and the list of those inputs. -/
@[expose] def readRecord (pr : PreparedRoot) (record : PermutationTranscript) :
    PreparedOutput × List Bytes :=
  let found := readTriples pr.2.2.1 record
  ((pr.1, pr.2.1, pr.2.2.1, fastIndex found, pr.2.2.2), found.map (·.1))

cost_compile hornerKeyC := hornerKey
cost_compile capKeyC := capKey
cost_compile callEntriesC := callEntries
cost_compile mergeFirstC measure fun a b ↦ a.length + b.length := mergeFirst
cost_compile mergePairsC measure fun rs ↦ rs.length := mergePairs
cost_compile mergeRunsC := mergeRuns
cost_compile sortFirstC := sortFirst
cost_compile searchPosC measure fun _ _ lo hi ↦ hi - lo := searchPos
cost_compile parentOfC := parentOf
cost_compile rateXorFastC := rateXorFast
cost_compile chainAtC := chainAt
cost_compile lanesBytesC := lanesBytes
cost_compile padLanesC := padLanes
cost_compile chainInputFastC := chainInputFast
cost_compile digestOfC := digestOf
cost_compile readFromC := readFrom
cost_compile readTriplesC := readTriples
cost_compile pairEntryOfC := pairEntryOf
cost_compile mergeManyC measure fun a b ↦ a.length + b.length := mergeMany
cost_compile sortManyC measure fun l ↦ l.length := sortMany
cost_compile fastIndexC := fastIndex
cost_compile readRecordC := readRecord

end

end Recursion.Record
