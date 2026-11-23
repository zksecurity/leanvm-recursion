/-
  Recursion.ErasureCost.IndexCost

  The index of the list: what it answers and its price.
-/

module

public import Recursion.ErasureCost.Index
public import Recursion.ErasureCost.MarkedCost
public import Recursion.TreeProgram.KeccakCost
import all LeanVM.Protocol.Extraction.Fast.Lookup

/-!
# The index of the list: its answers and its price

* **`listedIndexOf_lookup`**: at a length of at most `512` bytes the index answers as the list's
  index `listIndex keccakAnswers L`; so the marked inversion through it, leaves of at most `64`
  words, is the extractor's (`markedLeavesIn_listedIndexOf`);
* **`listedIndexOfC_cost`**: `N` listed inputs, `N ≤ 2^D`, within `listedIndexPrice N D`;
* `listedIndexLookup_cost`: a lookup in it, within `lookupPrice D W`.
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Extractor LeanVM.Parameters
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Recursion.TreeProgram

public section

attribute [local instance] lexOrd

variable (P : MachineProgram)

theorem mem_listedEvaluationsOf {L : List Bytes} {p : Bytes × Digest}
    (hp : p ∈ listedEvaluationsOf L) : p.1 ∈ L ∧ p.1.length ≤ 512 := by
  induction L with
  | nil => simp [listedEvaluationsOf] at hp
  | cons x L ih =>
    rw [listedEvaluationsOf] at hp
    split at hp
    · next h =>
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [lengthLe_eq, decide_eq_true_eq] at h
        exact ⟨List.mem_cons_self, h⟩
      · exact ⟨List.mem_cons_of_mem _ (ih hp).1, (ih hp).2⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hp).1, (ih hp).2⟩

theorem length_listedEvaluationsOf_le (L : List Bytes) :
    (listedEvaluationsOf L).length ≤ L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [listedEvaluationsOf]
    split <;> simp only [List.length_cons] <;> omega

theorem hitsOf_listedEvaluationsOf (L : List Bytes) (d : Digest) {len : ℕ} (hlen : len ≤ 512) :
    hitsOf (listedEvaluationsOf L) (d.toList, len) =
      hitsOf (answerPairs keccakAnswers L) (d.toList, len) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hA : answerPairs keccakAnswers (x :: L) = (x, keccak256 x) :: answerPairs keccakAnswers L := by
      simp [answerPairs, keccakAnswers]
    rw [listedEvaluationsOf, hA]
    split
    · rw [hitsOf, hitsOf, ih, keccakBytes_eq]
    · next h =>
      rw [lengthLe_eq, decide_eq_true_eq] at h
      have hk : hitKey (x, keccak256 x) ≠ (d.toList, len) := fun hk ↦ by
        simp only [hitKey, Prod.mk.injEq] at hk
        omega
      simp only [hitsOf, hk, ↓reduceIte, Hits.none_merge, ih]

/-- **The index answers as the list's index** at every length of at most `512` bytes. -/
theorem listedIndexOf_lookup (L : List Bytes) (d : Digest) {len : ℕ} (hlen : len ≤ 512) :
    preimageIn (listedIndexOf L) d len = listIndex keccakAnswers L d len := by
  rw [listedIndexOf, preimageIn_buildIndex, preimageIn_preimageIndex, listIndex, preimage_eq_hitsOf,
    preimage_eq_hitsOf, hitsOf_listedEvaluationsOf L d hlen]

theorem markedLeaves_congr {pre pre' : Digest → ℕ → Option Bytes} {w : ℕ}
    (h64 : ∀ d, pre d 64 = pre' d 64) (hw : ∀ d, pre d (8 * w) = pre' d (8 * w)) :
    ∀ (h : ℕ) (d : Digest), markedLeaves pre w h d = markedLeaves pre' w h d
  | 0, d => by simp only [markedLeaves, hw]
  | h + 1, d => by simp only [markedLeaves, h64, markedLeaves_congr h64 hw h]

/-- **The marked inversion through the list's index is the extractor's**, leaves of at most `64`
words. -/
theorem markedLeavesIn_listedIndexOf (L : List Bytes) {w : ℕ} (hw : w ≤ 64) (h : ℕ) (d : Digest) :
    markedLeavesIn (listedIndexOf L) w h d = markedLeaves (listIndex keccakAnswers L) w h d :=
  markedLeaves_congr (fun d ↦ listedIndexOf_lookup L d (by norm_num))
    (fun d ↦ listedIndexOf_lookup L d (by omega)) h d

/-- **The index of the list** (`listedIndexOf`), `N` listed inputs, `N ≤ 2^D`: within
`listedIndexPrice N D`. -/
theorem listedIndexOfC_cost (hP : Includes P listedIndexOfC.costDeps) (L : List Bytes) (D : ℕ)
    (hN : L.length ≤ 2 ^ D) (hL : L.length < 2 ^ 64) :
    machineCost P listedIndexOfC.costIdx [encodeValue L] ≤ listedIndexPrice L.length D := by
  rw [listedIndexOfC.costEq P hP]
  have h1 := listedEvaluationsOf_cost P (by includes) L
  have hl := length_listedEvaluationsOf_le L
  have h2 := buildIndexC_cost P (by includes) (listedEvaluationsOf L) D (by omega) (by omega)
    (fun p hp ↦ (mem_listedEvaluationsOf hp).2)
  have h3 : buildIndexPrice (listedEvaluationsOf L).length D ≤ buildIndexPrice L.length D := by
    unfold buildIndexPrice
    gcongr
  unfold listedIndexPrice
  generalize buildIndexPrice (listedEvaluationsOf L).length D = b at h2 h3
  generalize buildIndexPrice L.length D = b' at h3 ⊢
  omega

/-- **The list's index has one level**, `N + 2 ≤ 2^D`. -/
theorem oneLevel_listedIndexOf (L : List Bytes) {D : ℕ} (hN : L.length + 2 ≤ 2 ^ D) :
    OneLevel D (listedIndexOf L) :=
  oneLevel_buildIndex _ (fun p hp ↦ by have := (mem_listedEvaluationsOf hp).2; omega)
    (by have := length_listedEvaluationsOf_le L; omega)

/-- **A lookup in the list's index**, `N + 2 ≤ 2^D`: within `lookupPrice D W`. -/
theorem listedIndexLookup_cost (hP : Includes P leavesOfC.lam0.costDeps) (L : List Bytes) (D W : ℕ)
    (hW : ∀ x, x ≤ 2 * 2 ^ D → limbCount x ≤ W) (hN : L.length + 2 ≤ 2 ^ D) (d : Digest) (len : ℕ)
    (hlen : len < 2 ^ 64) :
    appCost P (.closure leavesOfC.lam0.costIdx [encodeValue (listedIndexOf L)])
        [encodeValue d, encodeValue len] ≤ lookupPrice D W :=
  indexLookup_cost P hP _ D W hW (oneLevel_listedIndexOf L hN) d len hlen

/-- The list's index's price at `D = 39` levels: `3125516` an input. -/
theorem listedIndexPrice_39 (N : ℕ) : listedIndexPrice N 39 = 3125516 * N + 65 := by
  simp only [listedIndexPrice, buildIndexPrice, keccakBlockBudget]
  ring

end

end Recursion.ErasureCost
