/-
  Recursion.Rom.Membership

  Facts behind the membership game: Merkle trees of different depths, one root for one padded
  matrix, rows from cells, lookups in a log after a fresh entry, and query bounds from a cost.
-/

module

public import RecursionStatement.Ideal
public import LeanDa.StraightTree
public import LeanDa.Membership
public import LeanDa.WithHashBridge
public import LeanVM.Protocol.Compile.Rom.Bridge

/-!
# Facts behind the membership game

* **One root, one padded matrix** (`paddedCell_eq_of_commit`): over a hash injective on the inputs,
  two matrices of any row counts with one root have the same padded cells. Trees of different
  depths have different roots, a cell's bytes being longer than a node's (`not_lt_logPaddedRowCount`).
* **Rows from cells** (`rowFn_eq_of_paddedCell`): matrices with the same padded cells have the
  same rows.
* **Lookups after a fresh entry** in a log of hash and permutation answers (`lookH_append_inl`,
  `lookF_append_inr`), and the outputs and inputs a lookup finds.
* `isTotalQueryBound_of_cost`: a computation whose every run costs at most `n` calls makes at most
  `n` queries.
-/

namespace Recursion.Rom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Merkle trees of different depths -/

section Tree

variable (f : List UInt8 → Common.DigestBytes)

/-- The root of a tree of depth `d + k` is the root of depth `d` over its level `k`. -/
theorem merkleRoot_iterate : ∀ (k d : ℕ) (L : ℕ → Common.DigestBytes),
    LeanDa.merkleRootWithHash f (d + k) L =
      LeanDa.merkleRootWithHash f d ((LeanDa.upWithHash f)^[k] L)
  | 0, _, _ => rfl
  | k + 1, d, L => by
    rw [Function.iterate_succ_apply, ← merkleRoot_iterate k d (LeanDa.upWithHash f L)]
    rfl

theorem merkleIn_iterate_sub : ∀ (k d : ℕ) (L : ℕ → Common.DigestBytes),
    LeanDa.merkleIn f d ((LeanDa.upWithHash f)^[k] L) ⊆ LeanDa.merkleIn f (d + k) L
  | 0, _, _ => subset_rfl
  | k + 1, d, L => by
    rw [Function.iterate_succ_apply]
    refine (merkleIn_iterate_sub k d (LeanDa.upWithHash f L)).trans fun a ha ↦ ?_
    rw [show d + (k + 1) = d + k + 1 from rfl, LeanDa.merkleIn_succ]
    exact Or.inr ha

theorem merkleIn_mono : ∀ (k e : ℕ) (L : ℕ → Common.DigestBytes),
    LeanDa.merkleIn f k L ⊆ LeanDa.merkleIn f (k + e) L
  | 0, _, _ => fun _ h ↦ h.elim
  | k + 1, e, L => by
    rw [show k + 1 + e = k + e + 1 by omega, LeanDa.merkleIn_succ, LeanDa.merkleIn_succ]
    refine Set.union_subset_union (fun a ⟨i, hi, ha⟩ ↦ ⟨i, ?_, ha⟩) (merkleIn_mono k e _)
    exact lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem length_of_mem_merkleIn : ∀ (d : ℕ) (L : ℕ → Common.DigestBytes) (a : List UInt8),
    a ∈ LeanDa.merkleIn f d L → a.length = 64
  | 0, _, _, h => h.elim
  | d + 1, L, a, h => by
    rcases h with ⟨i, -, rfl⟩ | h
    · exact LeanDa.length_pairBytes _ _
    · exact length_of_mem_merkleIn d _ a h

/-- Node `0` of a level above the leaves is the hash of an input of the tree. -/
theorem iterate_zero_eq (k : ℕ) (L : ℕ → Common.DigestBytes) :
    ∃ a ∈ LeanDa.merkleIn f (k + 1) L, ((LeanDa.upWithHash f)^[k + 1] L) 0 = f a := by
  set M := (LeanDa.upWithHash f)^[k] L
  refine ⟨LeanDa.pairBytes (M (2 * 0)) (M (2 * 0 + 1)), ?_, ?_⟩
  · have h := merkleIn_iterate_sub f k 1 L
    rw [Nat.add_comm] at h
    exact h (LeanDa.pair_mem_merkleIn f 0 M 0 (by norm_num))
  · rw [Function.iterate_succ_apply']
    rfl

variable {f}

/-- **Two trees of one root, the second deeper by `k`**: the leaves of the first are level `k` of
the second, over a hash injective on a set holding both trees' inputs. -/
theorem merkleRoot_mismatch {S : Set (List UInt8)} (hinj : Set.InjOn f S) (d k : ℕ)
    (L L' : ℕ → Common.DigestBytes) (h1 : LeanDa.merkleIn f d L ⊆ S)
    (h2 : LeanDa.merkleIn f (d + k) L' ⊆ S)
    (he : LeanDa.merkleRootWithHash f d L = LeanDa.merkleRootWithHash f (d + k) L') :
    ∀ i < 2 ^ d, L i = ((LeanDa.upWithHash f)^[k] L') i :=
  LeanDa.merkleRoot_inj hinj d L _ h1 ((merkleIn_iterate_sub f k d L').trans h2)
    (he.trans (merkleRoot_iterate f k d L'))

/-- A cell's digest is not the hash of a tree's input, over a hash injective on a set holding
both. -/
theorem cellDigest_ne {S : Set (List UInt8)} (hinj : Set.InjOn f S) {x : LeanDa.Cell}
    (hx : LeanDa.cellBytes x ∈ S) {n : ℕ} {L : ℕ → Common.DigestBytes} {a : List UInt8}
    (ha : a ∈ LeanDa.merkleIn f n L) (hS : LeanDa.merkleIn f n L ⊆ S) :
    f (LeanDa.cellBytes x) ≠ f a := fun h ↦ by
  have := congrArg List.length (hinj hx (hS ha) h)
  rw [LeanDa.length_cellBytes, length_of_mem_merkleIn f n L a ha] at this
  exact absurd this (by norm_num)

variable {r₀ r₁ : ℕ} {c₀ : Fin (r₀ * 128) → LeanDa.Cell} {c₁ : Fin (r₁ * 128) → LeanDa.Cell}

theorem zero_lt_nPad (r : ℕ) : 0 < LeanDa.paddedRowCount r := Nat.two_pow_pos _

/-- **A deeper matrix has another root**, over a hash injective on a set holding both
commitments' inputs. -/
theorem not_lt_logPaddedRowCount {S : Set (List UInt8)} (hinj : Set.InjOn f S)
    (h₀ : LeanDa.commitIn f c₀ ⊆ S) (h₁ : LeanDa.commitIn f c₁ ⊆ S)
    (he : LeanDa.commitCellsWithHash f c₀ = LeanDa.commitCellsWithHash f c₁) :
    ¬ LeanDa.logPaddedRowCount r₀ < LeanDa.logPaddedRowCount r₁ := by
  intro hlt
  obtain ⟨k, hk⟩ : ∃ k, LeanDa.logPaddedRowCount r₁ = LeanDa.logPaddedRowCount r₀ + (k + 1) :=
    ⟨LeanDa.logPaddedRowCount r₁ - LeanDa.logPaddedRowCount r₀ - 1, by omega⟩
  set d₀ := LeanDa.logPaddedRowCount r₀
  have hcell : LeanDa.cellBytes (LeanDa.paddedCell c₀ 0 0) ∈ S :=
    h₀ (LeanDa.cellIn_sub f c₀ ⟨0, zero_lt_nPad r₀, 0, by norm_num, rfl⟩)
  have hblob₀ := LeanDa.blobTree_sub f c₀ (zero_lt_nPad r₀)
  have hblob₁ := LeanDa.blobTree_sub f c₁ (zero_lt_nPad r₁)
  have htop₁ : LeanDa.merkleIn f (d₀ + (k + 1)) (LeanDa.blobRootWithHash f c₁) ⊆ S := by
    rw [← hk]; exact (LeanDa.topTree_sub f c₁).trans h₁
  have he' : LeanDa.merkleRootWithHash f d₀ (LeanDa.blobRootWithHash f c₀) =
      LeanDa.merkleRootWithHash f (d₀ + (k + 1)) (LeanDa.blobRootWithHash f c₁) := by
    rw [← hk]; exact he
  have hm := merkleRoot_mismatch hinj d₀ (k + 1) _ _ ((LeanDa.topTree_sub f c₀).trans h₀) htop₁
    he' 0 (Nat.two_pow_pos _)
  -- the first blob root is the root of the deeper matrix's top tree of depth `k + 1`
  have e1 : LeanDa.merkleRootWithHash f 7 (LeanDa.cellLeavesWithHash f c₀ 0) =
      LeanDa.merkleRootWithHash f (0 + (k + 1)) (LeanDa.blobRootWithHash f c₁) := by
    rw [merkleRoot_iterate]; exact hm
  have htopk : LeanDa.merkleIn f (k + 1) (LeanDa.blobRootWithHash f c₁) ⊆ S :=
    (merkleIn_mono f (k + 1) d₀ _).trans (by rw [Nat.add_comm]; exact htop₁)
  rw [Nat.zero_add] at e1
  have hleaf : LeanDa.cellLeavesWithHash f c₀ 0 0 = f (LeanDa.cellBytes (LeanDa.paddedCell c₀ 0 0)) :=
    rfl
  rcases Nat.lt_or_ge 7 (k + 1) with h7 | h7
  · obtain ⟨m, hm'⟩ : ∃ m, k + 1 = 7 + (m + 1) := ⟨k - 7, by omega⟩
    rw [hm'] at e1 htopk
    have := merkleRoot_mismatch hinj 7 (m + 1) _ _ (hblob₀.trans h₀) htopk e1 0 (by norm_num)
    obtain ⟨a, ha, hfa⟩ := iterate_zero_eq f m (LeanDa.blobRootWithHash f c₁)
    rw [hleaf, hfa] at this
    exact cellDigest_ne hinj hcell ha ((merkleIn_mono f (m + 1) 7 _).trans
      (by rw [Nat.add_comm]; exact htopk)) this
  · obtain ⟨m, hm'⟩ : ∃ m, 7 = k + 1 + m := ⟨7 - (k + 1), by omega⟩
    have e2 : LeanDa.merkleRootWithHash f (k + 1) (LeanDa.blobRootWithHash f c₁) =
        LeanDa.merkleRootWithHash f (k + 1 + m) (LeanDa.cellLeavesWithHash f c₀ 0) := by
      rw [← hm']; exact e1.symm
    have h7₀ : LeanDa.merkleIn f (k + 1 + m) (LeanDa.cellLeavesWithHash f c₀ 0) ⊆ S := by
      rw [← hm']; exact hblob₀.trans h₀
    have hb := merkleRoot_mismatch hinj (k + 1) m _ _ htopk h7₀ e2 0
      (Nat.two_pow_pos _)
    -- the deeper matrix's first blob root is a node of the first blob tree, `m` levels up
    have e3 : LeanDa.merkleRootWithHash f m (LeanDa.cellLeavesWithHash f c₀ 0) =
        LeanDa.merkleRootWithHash f (m + (k + 1)) (LeanDa.cellLeavesWithHash f c₁ 0) := by
      have : LeanDa.blobRootWithHash f c₁ 0 =
          LeanDa.merkleRootWithHash f 7 (LeanDa.cellLeavesWithHash f c₁ 0) := rfl
      have hit := merkleRoot_iterate f m 0 (LeanDa.cellLeavesWithHash f c₀ 0)
      rw [Nat.zero_add] at hit
      rw [show m + (k + 1) = 7 by omega, ← this, hb, hit]
      rfl
    have h7₁ : LeanDa.merkleIn f (m + (k + 1)) (LeanDa.cellLeavesWithHash f c₁ 0) ⊆ S := by
      rw [show m + (k + 1) = 7 by omega]; exact hblob₁.trans h₁
    have hc := merkleRoot_mismatch hinj m (k + 1) _ _
      ((merkleIn_mono f m (k + 1) _).trans (by rw [show m + (k + 1) = k + 1 + m by omega]; exact h7₀))
      h7₁ e3 0 (Nat.two_pow_pos _)
    obtain ⟨a, ha, hfa⟩ := iterate_zero_eq f k (LeanDa.cellLeavesWithHash f c₁ 0)
    rw [hleaf, hfa] at hc
    exact cellDigest_ne hinj hcell ha ((merkleIn_mono f (k + 1) m _).trans
      (by rw [show k + 1 + m = m + (k + 1) by omega]; exact h7₁)) hc

/-- **One root, one padded matrix**, for any two row counts, over a hash injective on a set
holding both commitments' inputs. -/
theorem paddedCell_eq_of_commit {S : Set (List UInt8)} (hinj : Set.InjOn f S)
    (h₀ : LeanDa.commitIn f c₀ ⊆ S) (h₁ : LeanDa.commitIn f c₁ ⊆ S)
    (he : LeanDa.commitCellsWithHash f c₀ = LeanDa.commitCellsWithHash f c₁) (i j : ℕ) :
    LeanDa.paddedCell c₀ i j = LeanDa.paddedCell c₁ i j := by
  have hd : LeanDa.logPaddedRowCount r₀ = LeanDa.logPaddedRowCount r₁ :=
    le_antisymm (not_lt.mp (not_lt_logPaddedRowCount hinj h₁ h₀ he.symm))
      (not_lt.mp (not_lt_logPaddedRowCount hinj h₀ h₁ he))
  have hnp : LeanDa.paddedRowCount r₀ = LeanDa.paddedRowCount r₁ := by
    rw [LeanDa.paddedRowCount, LeanDa.paddedRowCount, hd]
  by_cases hij : i < LeanDa.paddedRowCount r₀ ∧ j < 128
  · have htop₁ : LeanDa.merkleIn f (LeanDa.logPaddedRowCount r₀) (LeanDa.blobRootWithHash f c₁)
        ⊆ S := by rw [hd]; exact (LeanDa.topTree_sub f c₁).trans h₁
    have hb := LeanDa.merkleRoot_inj hinj _ _ _ ((LeanDa.topTree_sub f c₀).trans h₀) htop₁
      (by
        have h := he
        rw [LeanDa.commitCellsWithHash, LeanDa.commitCellsWithHash, ← hd] at h
        exact h) i hij.1
    have hl := LeanDa.merkleRoot_inj hinj 7 _ _ ((LeanDa.blobTree_sub f c₀ hij.1).trans h₀)
      ((LeanDa.blobTree_sub f c₁ (hnp ▸ hij.1)).trans h₁) hb j (by norm_num; exact hij.2)
    rw [LeanDa.cellLeaves_eq, LeanDa.cellLeaves_eq] at hl
    exact LeanDa.cellBytes_injective (hinj (h₀ (LeanDa.cellIn_sub f c₀ ⟨i, hij.1, j, hij.2, rfl⟩))
      (h₁ (LeanDa.cellIn_sub f c₁ ⟨i, hnp ▸ hij.1, j, hij.2, rfl⟩)) hl)
  · have hr₀ := LeanDa.le_nPad r₀
    have hr₁ := LeanDa.le_nPad r₁
    have h0 : ¬ (i < r₀ ∧ j < 128) := fun h ↦ hij ⟨by omega, h.2⟩
    have h1 : ¬ (i < r₁ ∧ j < 128) := fun h ↦ hij ⟨by omega, h.2⟩
    simp only [LeanDa.paddedCell, h0, h1, ↓reduceDIte]

end Tree

/-! ## Rows from cells -/

/-- A row as a function on the domain. -/
def rowFn (row : List K) : LeanDa.Row := fun b ↦ row.getD b 0

theorem paddedCell_cellsOfRows (rows : List (List K)) (i j : ℕ) (s : Fin 256) :
    LeanDa.paddedCell (LeanDa.cellsOfRows rows) i j s =
      if i < rows.length ∧ j < 128 then (rows.getD i []).getD (256 * j + s) 0 else 0 := by
  unfold LeanDa.paddedCell
  split_ifs with h
  · show (rows.getD ((128 * i + j) / 128) []).getD (256 * ((128 * i + j) % 128) + s) 0 = _
    rw [show (128 * i + j) / 128 = i by omega, show (128 * i + j) % 128 = j by omega]
  · rfl

/-- **The rows of two matrices with one padded matrix**: a row of the first is the second's row
of its index, or zero beyond the second's rows. -/
theorem rowFn_eq_of_paddedCell {rows₀ rows₁ : List (List K)}
    (h : ∀ i j, LeanDa.paddedCell (LeanDa.cellsOfRows rows₀) i j =
      LeanDa.paddedCell (LeanDa.cellsOfRows rows₁) i j) {i : ℕ} (hi : i < rows₀.length) :
    rowFn (rows₀.getD i []) = if i < rows₁.length then rowFn (rows₁.getD i []) else 0 := by
  funext b
  have hb := congrFun (h i (b / 256)) ⟨b % 256, by omega⟩
  have hj : (b : ℕ) / 256 < 128 := by have := b.isLt; omega
  have hidx : 256 * ((b : ℕ) / 256) + (b : ℕ) % 256 = b := by omega
  rw [paddedCell_cellsOfRows, paddedCell_cellsOfRows] at hb
  simp only [hi, hj, and_self, ↓reduceIte, hidx] at hb
  by_cases h1 : i < rows₁.length
  · simp only [h1, and_self, ↓reduceIte] at hb
    simp only [h1, ↓reduceIte, rowFn]
    exact hb
  · simp only [h1, false_and, ↓reduceIte] at hb
    simp only [h1, ↓reduceIte, rowFn, Pi.zero_apply]
    exact hb

/-! ## The log's view -/

theorem toBytes_injective : Function.Injective Digest.toBytes := fun d d' h ↦ by
  apply digestBytes_injective
  have := congrArg (fun x : Common.DigestBytes ↦ x.toList) h
  simpa [Digest.toBytes] using this

/-! ## Lookups after a fresh entry -/

theorem lookH_append_inl {ℓ : Log} {x : Bytes} (hx : lookH ℓ x = none) (u : Digest) (y : Bytes) :
    lookH (ℓ ++ [.inl (x, u)]) y = if y = x then some u else lookH ℓ y := by
  show lookL (ℓ ++ [.inl (x, u)]) y = _
  rw [lookL_append, lookL_inl]
  by_cases h : y = x
  · subst h
    have hx' : lookL ℓ y = none := hx
    simp [hx']
  · simp only [h, ↓reduceIte, Ne.symm h, Option.or_none]

theorem lookH_append_inr (ℓ : Log) (p : KeccakState × KeccakState) (y : Bytes) :
    lookH (ℓ ++ [.inr p]) y = lookH ℓ y := by
  show lookL (ℓ ++ [.inr p]) y = _
  rw [lookL_append, lookL_inr, Option.or_none]

theorem lookF_append_inr {ℓ : Log} {s : KeccakState} (hs : lookF ℓ s = none) (u : KeccakState)
    (y : KeccakState) : lookF (ℓ ++ [.inr (s, u)]) y = if y = s then some u else lookF ℓ y := by
  by_cases h : y = s
  · subst h
    simp only [↓reduceIte, lookF_append_inr_self hs]
  · simp only [h, ↓reduceIte, lookF_append_inr_of_ne h]

theorem mem_hOuts_of_lookH {ℓ : Log} {x : Bytes} {v : Digest} (h : lookH ℓ x = some v) :
    v ∈ hOuts ℓ := by
  obtain ⟨i, hi, he, -⟩ := (lookH_eq_some_iff ℓ x v).mp h
  exact mem_hOuts_of_getElem hi he

theorem mem_hIns_of_lookH {ℓ : Log} {x : Bytes} {v : Digest} (h : lookH ℓ x = some v) :
    x ∈ hIns ℓ := by
  obtain ⟨i, hi, he, -⟩ := (lookH_eq_some_iff ℓ x v).mp h
  exact mem_hIns_of_getElem hi he

theorem mem_fIns_of_lookF {ℓ : Log} {s v : KeccakState} (h : lookF ℓ s = some v) :
    s ∈ fIns ℓ := by
  obtain ⟨i, hi, he, -⟩ := (lookF_eq_some_iff ℓ s v).mp h
  exact mem_fIns_of_getElem hi he

theorem mem_fOuts_of_lookF {ℓ : Log} {s v : KeccakState} (h : lookF ℓ s = some v) :
    v ∈ fOuts ℓ := by
  obtain ⟨i, hi, he, -⟩ := (lookF_eq_some_iff ℓ s v).mp h
  exact mem_fOuts_of_getElem hi he

/-! ## A fresh hash answer -/

/-- The indicator of a predicate as the size of its set. -/
theorem sum_ind_eq_card {γ : Type} [Fintype γ] (p : γ → Prop) [DecidablePred p] :
    ∑ u, ind (p u) = ((Finset.univ.filter p).card : ℝ≥0∞) := by
  calc ∑ u, ind (p u) = ∑ u, (if p u then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by unfold ind; congr
    _ = _ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]

/-- An indicator sum is at most the size of a set holding the predicate. -/
theorem sum_ind_le_card {γ : Type} {_ : Fintype γ} (p : γ → Prop) (S : Finset γ)
    (hS : ∀ c, p c → c ∈ S) : ∑ c, ind (p c) ≤ S.card := by
  classical
  rw [sum_ind_eq_card]
  exact_mod_cast Finset.card_le_card fun c hc ↦ hS c (Finset.mem_filter.mp hc).2

/-! ## Query bounds from a cost -/

theorem isTotalQueryBound_of_cost {α : Type} :
    ∀ {X : OracleComp KeccakCalls α} {n : ℕ}, Common.QueryCostAtMost X (fun _ ↦ 1) n →
      IsTotalQueryBound X n := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind t k ih =>
    intro n h
    rw [Common.isWeightBound_query_bind_iff] at h
    exact isTotalQueryBound_query_bind_iff.mpr ⟨h.1, fun u ↦ ih u (h.2 u)⟩

end
end Recursion.Rom
