/-
  Recursion.ErasureCost.MarkedCost

  The price of the marked inversion through the preimage index.
-/

module

public import Recursion.ErasureCost.Marked
public import Recursion.ErasureCost.BuildCost
public import Recursion.ErasureCost.DecoderEq
public import LeanVM.Cost.Bounds.Evaluations
import all LeanVM.Protocol.Extraction.Fast.Lookup
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# The price of the marked inversion

* **`indexLookup_cost`**: a lookup in an index of one level of at most `2^D − 2` entries
  (`OneLevel`), within `lookupPrice D W`: one binary search;
* **`markedLeavesC_cost`**: the marked leaves of a tree of height `h < 64`, a lookup at most `L`;
* **`markedLeavesInC_cost`**: through an index of one level, within
  `markedLeavesPrice (lookupPrice D W) w h`;
* `markedLeavesIn_buildIndex`, `markedWord_eq`: through the index of the list's answered pairs
  these are the extractor's marked leaves, and the word a root commits to is read off them.
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Cost.Extractor
open LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Protocol
open LeanVM.Protocol.Compile

public section

attribute [local instance] lexOrd

variable (P : MachineProgram)

/-! ## A lookup -/

/-- The limbs of the positions and weights of a map of at most `2^D` entries, `D ≤ 62`: one. -/
theorem limbs_le_one_of {D : ℕ} (hD : D ≤ 62) : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ 1 := by
  intro x hx
  have : 2 * 2 ^ D ≤ 2 ^ 63 := by
    rw [show 2 ^ 63 = 2 * 2 ^ 62 by norm_num]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hD)
  rw [limbs_of_lt (by omega)]

/-- **A preimage looked up in an index of one level** of at most `2^D − 2` entries (leanVM's
compiled `preimageIn`): within `lookupPrice D W` but `33`. -/
theorem preimageInC_cost (hP : Includes P Auto.LeanVM.Extraction.Fast.preimageIn.c705.costDeps)
    (idx : SortedMap (List UInt64 × ℕ) Hits) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hidx : OneLevel D idx) (d : Digest) (len : ℕ) (hlen : len < 2 ^ 64) :
    machineCost P Auto.LeanVM.Extraction.Fast.preimageIn.c705.costIdx
        [encodeValue idx, encodeValue d, encodeValue len] + 33 ≤ lookupPrice D W := by
  rw [Auto.LeanVM.Extraction.Fast.preimageIn.c705.costEq P hP]
  obtain ⟨hlev, hsz, hkeys⟩ := hidx
  have hget := getPre_cost P (by includes) idx (2 ^ D) W hW
    (fun l hl ↦ by have := hsz l hl; omega) hkeys (d.toList, len) ⟨by simp, hlen⟩
  rw [Nat.log2_two_pow] at hget
  have hlv : idx.levels.length * (20 + (162 + 9 * W) * (D + 2)) ≤
      1 * (20 + (162 + 9 * W) * (D + 2)) := Nat.mul_le_mul_right _ hlev
  unfold lookupPrice
  simp only [Vector.size_toArray]
  generalize idx.get? (d.toList, len) = o1
  generalize idx.getD (d.toList, len) Hits.none = o2
  cases o1 <;> cases o2 <;> dsimp only <;> omega

/-- **A lookup in an index of one level** of at most `2^D − 2` entries (`leavesOfC.lam0`, leanVM's
compiled `preimageIn`): within `lookupPrice D W`. -/
theorem indexLookup_cost (hP : Includes P leavesOfC.lam0.costDeps)
    (idx : SortedMap (List UInt64 × ℕ) Hits) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hidx : OneLevel D idx) (d : Digest) (len : ℕ) (hlen : len < 2 ^ 64) :
    appCost P (.closure leavesOfC.lam0.costIdx [encodeValue idx])
        [encodeValue d, encodeValue len] ≤ lookupPrice D W := by
  simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  rw [leavesOfC.lam0.costEq P hP]
  have := preimageInC_cost P (by includes) idx D W hW hidx d len hlen
  omega

/-! ## The marked leaves -/

theorem size_markedLeaves (pre : Digest → ℕ → Option Bytes) (w : ℕ) :
    ∀ (h : ℕ) (d : Digest), (markedLeaves pre w h d).size = 2 ^ h
  | 0, _ => rfl
  | h + 1, d => by
    rw [markedLeaves]
    split
    · rw [Array.size_append, size_markedLeaves pre w h, size_markedLeaves pre w h, pow_succ]; ring
    · rw [Array.size_replicate]

/-- **The marked leaves of a tree of height `h < 64`** (`markedLeaves`), leaves of `w < 2^61` words,
a lookup at most `L`: with `T` the price, `T + a ≤ 2^h·(a + b + h)`, `a = L + 30725` (a node) and
`b = L + 453·w + 45` (a leaf). -/
theorem markedLeavesC_cost (hP : Includes P markedLeavesC.costDeps)
    (pre : Digest → ℕ → Option Bytes) (preVal : MachineValue)
    (hpre : ∀ d n, RunsApp P preVal [encodeValue d, encodeValue n] (encodeValue (pre d n))) (L : ℕ)
    (hL : ∀ (d : Digest) (n : ℕ), n < 2 ^ 64 → appCost P preVal [encodeValue d, encodeValue n] ≤ L)
    (w : ℕ) (hw : w < 2 ^ 61) :
    ∀ (h : ℕ) (d : Digest), h < 64 →
      machineCost P markedLeavesC.costIdx [preVal, encodeValue w, encodeValue h, encodeValue d] +
          (L + 30725) ≤ 2 ^ h * ((L + 30725) + (L + 453 * w + 45) + h) := by
  intro h
  induction h with
  | zero =>
    intro d _
    rw [markedLeavesC.costEq_zero P hP pre preVal hpre]
    have h1 := hL d (8 * w) (by omega)
    have h2 := optionMap_cost P (by includes) _ (.closure markedLeavesC.lam0.costIdx [encodeValue w])
      (fun b ↦ RunsApp.of_spec (markedLeavesC.lam0.costSpec P (by includes) w b)) (453 * w + 14)
      (pre d (8 * w)) (fun b _ ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil]
        rw [markedLeavesC.lam0.costEq P (by includes)]
        have := bytesLanesC_cost P (by includes) w b (by omega)
        have := map_cost P (by includes) _
          (.closure Auto.LeanVM.Extraction.Fast.leafOfWith.c697.lam0.costIdx [])
          (fun a ↦ RunsApp.of_spec
            (Auto.LeanVM.Extraction.Fast.leafOfWith.c697.lam0.costSpec P (by includes) a)) 1
          (bytesLanes w b)
          (fun a _ ↦ by
            rw [appCost_fn, List.nil_append,
              Auto.LeanVM.Extraction.Fast.leafOfWith.c697.lam0.costEq P (by includes),
              List.length_nil])
        rw [bytesLanes_length] at this
        omega)
    rw [limbs_of_lt (by omega : 8 * w < 2 ^ 64), limbs_of_lt (by omega : w < 2 ^ 64), max_self]
    generalize Option.map (bytesWords w) (pre d (8 * w)) = o
    cases o <;> dsimp only <;> simp only [pow_zero, Nat.add_zero, one_mul] <;> omega
  | succ k ih =>
    intro d hk
    rw [markedLeavesC.costEq_succ P hP pre preVal hpre]
    have h1 := hL d 64 (by norm_num)
    have hk2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [limbs_of_lt (by omega : k + 1 < 2 ^ 64), limbs_of_lt (by omega : k < 2 ^ 64),
      limbs_shift (by omega)]
    simp only [max_self, size_markedLeaves]
    generalize hpd : pre d 64 = o
    cases o with
    | none =>
      dsimp only
      rw [hk2]
      nlinarith [Nat.one_le_two_pow (n := k)]
    | some val =>
      dsimp only
      have := bytesDigestC_cost P (by includes) val
      have := bytesDigestC_cost P (by includes) (val.drop 32)
      have := drop_cost P (by includes) 32 val (by norm_num)
      have i1 := ih (splitNode val).1 (by omega)
      have i2 := ih (splitNode val).2 (by omega)
      rw [hk2]
      nlinarith

/-- **The marked inversion through an index of one level** of at most `2^D − 2` entries
(`markedLeavesIn`), a tree of height `h < 64`, leaves of `w < 2^61` words: within
`markedLeavesPrice (lookupPrice D W) w h`. -/
theorem markedLeavesInC_cost (hP : Includes P markedLeavesInC.costDeps)
    (idx : SortedMap (List UInt64 × ℕ) Hits) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hidx : OneLevel D idx) (w h : ℕ)
    (hw : w < 2 ^ 61) (hh : h < 64) (d : Digest) :
    machineCost P markedLeavesInC.costIdx [encodeValue idx, encodeValue w,
      encodeValue h, encodeValue d] ≤ markedLeavesPrice (lookupPrice D W) w h := by
  rw [markedLeavesInC.costEq P hP]
  have := markedLeavesC_cost P (by includes) _
    (.closure leavesOfC.lam0.costIdx [encodeValue idx])
    (fun d n ↦ RunsApp.of_spec (leavesOfC.lam0.costSpec P (by includes) _ d n)) (lookupPrice D W)
    (fun d n hn ↦ indexLookup_cost P (by includes) idx D W hW hidx d n hn) w hw h d hh
  unfold markedLeavesPrice
  have e : 2 ^ h * ((lookupPrice D W + 30725) + (lookupPrice D W + 453 * w + 45) + h) =
      2 ^ h * (2 * lookupPrice D W + 453 * w + 30770 + h) := by ring
  omega

/-- **Through the index of the list's answered pairs, the marked leaves are the extractor's.** -/
theorem markedLeavesIn_buildIndex (hash : Bytes → Option Digest) (L : List Bytes) (w h : ℕ)
    (d : Digest) :
    markedLeavesIn (buildIndex (answerPairs hash L)) w h d = markedLeaves (listIndex hash L) w h d := by
  rw [markedLeavesIn, preimageIn_buildIndex, preimageIn_preimageIndex]
  rfl

/-- **The word a root commits to is read off the marked leaves.** -/
theorem markedWord_eq (pre : Digest → ℕ → Option Bytes) (root : Digest) (h w v : ℕ) :
    markedWord pre root h w v = (markedLeaves pre w h root).getD (v % 2 ^ h) [] := rfl

end

end Recursion.ErasureCost
