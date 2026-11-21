/-
  Recursion.ErasureCost.MarkedCost

  The price of the marked inversion through the preimage index.
-/

module

public import Recursion.ErasureCost.Marked
public import Recursion.ErasureCost.DecoderEq
public import LeanVM.Cost.Bounds.Evaluations
import all LeanVM.Protocol.Extraction.Fast.Lookup
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# The price of the marked inversion

* **`preimageIndex_good`**, **`preimageIndex_keys`**: the invariant of leanVM's preimage index of
  any pairs that its lookup's price needs: a good sorted map whose weights sum to the number of
  pairs, its keys four words and a length below `2^64`;
* **`preimageLookup_cost`**: a lookup in the preimage index of at most `2^D − 2` pairs, within
  `lookupPrice D W`;
* **`markedLeavesC_cost`**: the marked leaves of a tree of height `h < 64`, a lookup at most `L`;
* **`markedLeavesInC_cost`**: through the preimage index, within
  `markedLeavesPrice (lookupPrice D W) w h`;
* `markedLeavesIn_preimageIndex`, `markedWord_eq`: through the index of the list's answered pairs
  these are the extractor's marked leaves, and the word a root commits to is read off them.
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Cost.Extractor
open LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Protocol
open LeanVM.Protocol.Compile

public section

attribute [local instance] lexOrd

variable (P : MachineProgram)

/-! ## The preimage index -/

/-- **The preimage index's invariant**: a good sorted map, its weights summing to the number of
pairs. -/
theorem preimageIndex_good (pairs : List (Bytes × Digest)) :
    smGood (preimageIndex pairs) ∧ smWeightSum (preimageIndex pairs) = pairs.length := by
  rw [preimageIndex]
  have hgen : ∀ (l : List (Bytes × Digest)) (m : SortedMap (List UInt64 × ℕ) Hits),
      smGood m →
      smGood (l.foldl (fun m p ↦ m.insert (hitKey p) ((m.getD (hitKey p) .none).merge (.one p.1))) m) ∧
      smWeightSum (l.foldl (fun m p ↦ m.insert (hitKey p) ((m.getD (hitKey p) .none).merge (.one p.1))) m)
        = smWeightSum m + l.length := by
    intro l
    induction l with
    | nil => intro m hm; exact ⟨hm, by simp⟩
    | cons x l ih =>
      intro m hm
      obtain ⟨h1, h2⟩ := smGood_insert hm (hitKey x) ((m.getD (hitKey x) .none).merge (.one x.1))
      obtain ⟨h3, h4⟩ := ih _ h1
      refine ⟨h3, ?_⟩
      rw [List.foldl_cons, h4, h2, List.length_cons]
      omega
  obtain ⟨h1, h2⟩ := hgen pairs _ smGood_empty
  exact ⟨h1, by rw [h2, smWeightSum_empty, Nat.zero_add]⟩

/-- The preimage index's keys: four words and a length below `2^64`. -/
theorem preimageIndex_keys (pairs : List (Bytes × Digest))
    (hp : ∀ p ∈ pairs, p.1.length < 2 ^ 64) : KeysIn PreKey (preimageIndex pairs).levels := by
  rw [preimageIndex]
  have hgen : ∀ (l : List (List UInt8 × Digest)) (m : SortedMap (List UInt64 × ℕ) Hits),
      KeysIn PreKey m.levels → (∀ p ∈ l, p.1.length < 2 ^ 64) →
      KeysIn PreKey (l.foldl (fun m p ↦
        m.insert (hitKey p) ((m.getD (hitKey p) .none).merge (.one p.1))) m).levels := by
    intro l
    induction l with
    | nil => intro m hm _; exact hm
    | cons x l ih =>
      intro m hm hl
      rw [List.foldl_cons]
      exact ih _ (keysIn_insert hm (preKey_hitKey x (hl x (by simp))) _)
        (fun p hp ↦ hl p (by simp [hp]))
  exact hgen _ _ (fun _ h ↦ by simp [SortedMap.empty] at h) hp

/-- The limbs of the positions and weights of a map of at most `2^D` entries, `D ≤ 62`: one. -/
theorem limbs_le_one_of {D : ℕ} (hD : D ≤ 62) : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ 1 := by
  intro x hx
  have : 2 * 2 ^ D ≤ 2 ^ 63 := by
    rw [show 2 ^ 63 = 2 * 2 ^ 62 by norm_num]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hD)
  rw [limbs_of_lt (by omega)]

/-- **A lookup in the preimage index** of at most `2^D − 2` pairs of inputs below `2^64` bytes
(`leavesOfC.lam0`, leanVM's compiled `preimageIn`): within `lookupPrice D W`. -/
theorem preimageLookup_cost (hP : Includes P leavesOfC.lam0.costDeps) (pairs : List (Bytes × Digest))
    (hp : ∀ p ∈ pairs, p.1.length < 2 ^ 64) (D W : ℕ) (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W)
    (hN : pairs.length + 2 ≤ 2 ^ D) (d : Digest) (len : ℕ) (hlen : len < 2 ^ 64) :
    appCost P (.closure leavesOfC.lam0.costIdx [encodeValue (preimageIndex pairs)])
        [encodeValue d, encodeValue len] ≤ lookupPrice D W := by
  simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  rw [leavesOfC.lam0.costEq P hP, Auto.LeanVM.Extraction.Fast.preimageIn.c705.costEq P (by includes)]
  obtain ⟨hg, hw⟩ := preimageIndex_good pairs
  obtain ⟨hlev, hsz⟩ := smGood_levels_le hg (D := D) (by omega)
  have hget := getPre_cost P (by includes) (preimageIndex pairs) (2 ^ D) W hW
    (fun l hl ↦ (hsz l hl).1.trans (hsz l hl).2) (preimageIndex_keys pairs hp)
    (d.toList, len) ⟨by simp, hlen⟩
  rw [Nat.log2_two_pow] at hget
  have hlv : (preimageIndex pairs).levels.length * (20 + (162 + 9 * W) * (D + 2)) ≤
      D * (20 + (162 + 9 * W) * (D + 2)) := Nat.mul_le_mul_right _ hlev
  unfold lookupPrice
  simp only [Vector.size_toArray]
  generalize (preimageIndex pairs).get? (d.toList, len) = o1
  generalize (preimageIndex pairs).getD (d.toList, len) Hits.none = o2
  cases o1 <;> cases o2 <;> dsimp only <;> omega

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

/-- **The marked inversion through the preimage index** of at most `2^D − 2` pairs of inputs below
`2^64` bytes (`markedLeavesIn`), a tree of height `h < 64`, leaves of `w < 2^61` words: within
`markedLeavesPrice (lookupPrice D W) w h`. -/
theorem markedLeavesInC_cost (hP : Includes P markedLeavesInC.costDeps)
    (pairs : List (Bytes × Digest)) (hp : ∀ p ∈ pairs, p.1.length < 2 ^ 64) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hN : pairs.length + 2 ≤ 2 ^ D) (w h : ℕ)
    (hw : w < 2 ^ 61) (hh : h < 64) (d : Digest) :
    machineCost P markedLeavesInC.costIdx [encodeValue (preimageIndex pairs), encodeValue w,
      encodeValue h, encodeValue d] ≤ markedLeavesPrice (lookupPrice D W) w h := by
  rw [markedLeavesInC.costEq P hP]
  have := markedLeavesC_cost P (by includes) _
    (.closure leavesOfC.lam0.costIdx [encodeValue (preimageIndex pairs)])
    (fun d n ↦ RunsApp.of_spec (leavesOfC.lam0.costSpec P (by includes) _ d n)) (lookupPrice D W)
    (fun d n hn ↦ preimageLookup_cost P (by includes) pairs hp D W hW hN d n hn) w hw h d hh
  unfold markedLeavesPrice
  have e : 2 ^ h * ((lookupPrice D W + 30725) + (lookupPrice D W + 453 * w + 45) + h) =
      2 ^ h * (2 * lookupPrice D W + 453 * w + 30770 + h) := by ring
  omega

/-- **Through the index of the list's answered pairs, the marked leaves are the extractor's.** -/
theorem markedLeavesIn_preimageIndex (hash : Bytes → Option Digest) (L : List Bytes) (w h : ℕ)
    (d : Digest) :
    markedLeavesIn (preimageIndex (answerPairs hash L)) w h d = markedLeaves (listIndex hash L) w h d := by
  rw [markedLeavesIn, preimageIn_preimageIndex]
  rfl

/-- **The word a root commits to is read off the marked leaves.** -/
theorem markedWord_eq (pre : Digest → ℕ → Option Bytes) (root : Digest) (h w v : ℕ) :
    markedWord pre root h w v = (markedLeaves pre w h root).getD (v % 2 ^ h) [] := rfl

end

end Recursion.ErasureCost
