/-
  Recursion.Record.Read

  The record reader: the list read off the record of the adversary's calls and its index, as
  functions of leanVM's cost machine, compiled.
-/

module

public import RecursionStatement.Salted.Statement
public import Recursion.ErasureCost.Build
public import LeanVM.Cost.FastLib

/-!
# The record reader

The reader computes the list read off a record (`recordList`, `RecursionStatement/Salted/Record.lean`)
and the index of the list, from the key's state and the record. It reads the capacity of a state as
one number (`capKey`, eight limbs), so that a comparison of two capacities is one comparison of
numbers.

* `callEntries record`: for each forward call, its answer's capacity, its input's capacity, its
  input and its answer;
* `sortFirst`: a merge sort by the answer's capacity, of two halves of the list, which keeps the
  first of the entries of one capacity (`mergeFirst`); the answer table, as an array;
* `walkLanes t kst st n kx x`: the chain from the key's state `st` (capacity `kst`) to the input
  `x` (capacity `kx`), through at most `n` calls of the table `t`, each found by one binary search
  (`searchTable`), the lanes it absorbs;
* `chainInputFast lanes`: the input a chain spells, read off its lanes: a chain of `17`, `51` or
  `68` lanes spells the bytes of its first `8`, `48` or `64` lanes if its other lanes are their
  padding (`padLanes`);
* `readPairs st record`: for each entry of the table, the input its chain spells with the first
  four lanes of the entry's answer, its digest;
* **`readRecord pr record`**: the prepared output, the prepared root `pr` with the index of the
  pairs (`buildIndex`), and the list.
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

/-- **A merge sort by the answer's capacity** that keeps, of the entries of one capacity, the
first: the list's two halves sorted and merged. -/
@[expose] def sortFirst : List TableEntry → List TableEntry
  | [] => []
  | [e] => [e]
  | e :: f :: l =>
    let h := (l.length + 2) / 2
    mergeFirst (sortFirst ((e :: f :: l).take h)) (sortFirst ((e :: f :: l).drop h))
termination_by l => l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- **A binary search for the capacity `k`** among the entries `[lo, hi)` of the table `t`
(leanVM's `searchIn` at these keys). -/
@[expose] def searchTable (t : Array TableEntry) (k lo hi : ℕ) : Option (ℕ × KeccakState × KeccakState) :=
  if lo < hi then
    match t[(lo + hi) / 2]? with
    | none => none
    | some e =>
      if e.1 < k then searchTable t k ((lo + hi) / 2 + 1) hi
      else if e.1 = k then some e.2
      else searchTable t k lo ((lo + hi) / 2)
  else none
termination_by hi - lo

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

/-- **The lanes a chain absorbs** from the key's state `st`, of capacity `kst`, to the input `x`
of capacity `kx`, through at most `n` calls of the table `t`: the rate of `x` XOR the rate of the
state before it, after the lanes to that state. The state before `x` is `st` if `x` has its
capacity; otherwise the answer of the table's entry of the capacity of `x`, found by a binary
search (`searchTable`), and the chain continues to that entry's input. -/
@[expose] def walkLanes (t : Array TableEntry) (kst : ℕ) (st : KeccakState) :
    ℕ → ℕ → KeccakState → Option (List UInt64)
  | 0, _, _ => none
  | n + 1, kx, x =>
    if kx = kst then some (rateXorFast st x)
    else match searchTable t kx 0 t.size with
      | some e => (walkLanes t kst st n e.1 e.2.1).map (· ++ rateXorFast e.2.2 x)
      | none => none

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
@[expose] def padLanes (j : ℕ) : List UInt64 := 1 :: List.replicate (j - 2) 0 ++ [0x8000000000000000]

/-- **The input a chain spells**, read off its lanes: a chain of `17`, `51` or `68` lanes (one,
three or four blocks) spells the bytes of its first `8`, `48` or `64` lanes, if its other lanes
are their padding. -/
@[expose] def chainInputFast (lanes : List UInt64) : Option Bytes :=
  let n := lanes.length
  let k := if n = 17 then 8 else if n = 51 then 48 else if n = 68 then 64 else 0
  if k = 0 then none
  else if lanes.drop k == padLanes (n - k) then some (lanesBytes (lanes.take k)) else none

/-! ## The reading -/

/-- **The digest of a state**: its first four lanes. -/
@[expose] def digestOf (y : KeccakState) : Digest :=
  #v[y.toArray.getD 0 0, y.toArray.getD 1 0, y.toArray.getD 2 0, y.toArray.getD 3 0]

/-- **The pair read off an entry** of the table `t`: the input its chain of at most four calls from
the key's state spells, with the digest of the entry's answer. -/
@[expose] def readEntry (t : Array TableEntry) (kst : ℕ) (st : KeccakState) (e : TableEntry) :
    Option (Bytes × Digest) :=
  ((walkLanes t kst st 4 e.2.1 e.2.2.1).bind chainInputFast).map fun m ↦ (m, digestOf e.2.2.2)

/-- **The pairs read off a record** from the key's state `st`: for each entry of the answer table,
in its order, the pair read off it. -/
@[expose] def readPairs (st : KeccakState) (record : PermutationTranscript) : List (Bytes × Digest) :=
  let l := sortFirst (callEntries record)
  let t := l.toArray
  let kst := capKey st
  l.filterMap (readEntry t kst st)

/-- **The record reader** on a prepared root and a record: the prepared output, the root with the
index of the pairs read off the record built in one go, and the list, the pairs' inputs. -/
@[expose] def readRecord (pr : PreparedRoot) (record : PermutationTranscript) :
    PreparedOutput × List Bytes :=
  let pairs := readPairs pr.2.2.1 record
  ((pr.1, pr.2.1, pr.2.2.1, ErasureCost.buildIndex pairs, pr.2.2.2), pairs.map (·.1))

cost_compile hornerKeyC := hornerKey
cost_compile capKeyC := capKey
cost_compile callEntriesC := callEntries
cost_compile mergeFirstC measure fun a b ↦ a.length + b.length := mergeFirst
cost_compile searchTableC measure fun _ _ lo hi ↦ hi - lo := searchTable
cost_compile sortFirstC measure fun l ↦ l.length := sortFirst
cost_compile rateXorFastC := rateXorFast
cost_compile walkLanesC := walkLanes
cost_compile lanesBytesC := lanesBytes
cost_compile padLanesC := padLanes
cost_compile chainInputFastC := chainInputFast
cost_compile digestOfC := digestOf
cost_compile readEntryC := readEntry
cost_compile readPairsC := readPairs
cost_compile readRecordC := readRecord

end

end Recursion.Record
