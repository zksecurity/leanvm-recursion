/-
  Recursion.Rom.Membership

  The membership game against two random oracles: a log whose hash is injective on its inputs and
  whose permutation answers have distinct capacities, and in which every root whose challenge the
  log fixes commits only to matrices that pass the test at it if they are codewords.
-/

module

public import RecursionStatement.Ideal
public import LeanDa.StraightTree
public import LeanDa.Membership
public import LeanDa.WithHashBridge
public import LeanVM.Protocol.Compile.Rom.Bridge

/-!
# Membership against two random oracles

In leanVM's two-oracle model (Keccak-256 `H` and Keccak-f[1600] `F` independent random oracles),
an adversary outputs records, a DA root and the rows of a matrix, and the experiment computes for
each of the first `N` of the DA shape the root its rows commit to and its root's membership
challenge (`membershipCheck`): `H` of LeanDA's label, then `F` of the sponge's input seeded with it
and the root, then `F` of that answer's duplex input, whose first three lanes are the challenge.

The argument is `lean_da`'s straight-line one (`StraightBad.lean`) on leanVM's ordered log. A log is
**good** (`DaGood`) when its hash answers are injective, its permutation answers have distinct
capacities, and every root whose challenge the log fixes (`daChal`) accepts it (`Accepts`): every
matrix whose commitment's inputs the log answers, which commits to the root and passes the test at
the challenge, is a matrix of codewords.

* **One root, one padded matrix** (`paddedCell_eq_of_commit`): over a hash injective on the inputs,
  two matrices of any row counts with one root have the same padded cells. Trees of different
  depths have different roots, a cell's bytes being longer than a node's (`not_lt_logPaddedRowCount`).
* **A fresh hash answer** keeps a log good unless it collides with an answer, is a digest an input
  carries, or is the IV or the root of a fresh sponge input among the permutation inputs
  (`daGood_append_inl`), at most `65 (|ℓ| + 1)` digests (`sum_badHDa_le`).
* **A fresh permutation answer** keeps a log good unless its capacity collides with or predicts one
  of the log's (leanVM's `BadF`), or it is the second sample of a root committed to a matrix with a
  row off the code, at which that row passes (`daGood_append_inr`). The root is unique by the
  distinct capacities, and the row by the padded matrix's uniqueness, so this has probability at
  most `(2^14 - 1) / 2^192` (`step_inr_le`, through leanVM's uniform challenge `sum_challengeOf_div`
  and `lean_da`'s `card_acceptSet_le`).
* So a log run of `Q` queries ends good except with probability at most
  `Q · (membershipε + membershipFailBound Q)` (`prob_not_daGood_le`, leanVM's potential bound
  `prEvent_run_loggedRO_le_of_freshStepBelow`), and at a good log no record of the experiment is bad
  (`not_membershipBad_of_good`). **`membership_rom`** is this bound for the experiment, of at most
  `membershipQueryBound` calls per record (`isTotalQueryBound_membershipCheck`).

`membershipBad_of_node`: a node with a bad membership challenge gives a record of the DA shape that
is bad at Keccak.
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

/-- LeanDA's hash at a log's answers, `default` outside them. -/
def daHashOf (ℓ : Log) (a : Bytes) : Common.DigestBytes := ((lookH ℓ a).getD default).toBytes

/-- The hash inputs a log answers. -/
def daDom (ℓ : Log) : Set Bytes := {a | lookH ℓ a ≠ none}

/-- The challenge a state carries in its first three lanes. -/
def zOf (t : KeccakState) : E := LeanDa.ofLimbs (K.ofLane t[0]) (K.ofLane t[1]) (K.ofLane t[2])

/-- **The challenge a log fixes for a root**: the label's hash, the sponge seeded with it and the
root, and its sample, each answered by the log. -/
def daChal (ℓ : Log) (R : Common.DigestBytes) : Option E :=
  (lookH ℓ LeanDa.membershipLabel).bind fun h ↦
    (lookF ℓ (LeanDa.freshSpongeInput h.toBytes R)).bind fun s ↦
      (lookF ℓ (LeanDa.duplexInput ⟨s, []⟩)).map zOf

theorem daChal_eq_some {ℓ : Log} {R : Common.DigestBytes} {z : E} (h : daChal ℓ R = some z) :
    ∃ hd s t, lookH ℓ LeanDa.membershipLabel = some hd ∧
      lookF ℓ (LeanDa.freshSpongeInput hd.toBytes R) = some s ∧
      lookF ℓ (LeanDa.duplexInput ⟨s, []⟩) = some t ∧ zOf t = z := by
  simp only [daChal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨hd, h1, s, h2, t, h3, h4⟩ := h
  exact ⟨hd, s, t, h1, h2, h3, h4⟩

/-- **A root accepts a challenge at a log**: every matrix whose commitment's inputs the log
answers, which commits to the root and passes the test at the challenge, is a matrix of
codewords. -/
def Accepts (ℓ : Log) (R : Common.DigestBytes) (z : E) : Prop :=
  ∀ rows : List (List K), LeanDa.commitIn (daHashOf ℓ) (LeanDa.cellsOfRows rows) ⊆ daDom ℓ →
    LeanDa.commitCellsWithHash (daHashOf ℓ) (LeanDa.cellsOfRows rows) = R →
    (∀ row ∈ rows, LeanDa.innerProduct (LeanDa.dualCodewordAt z) (rowFn row) = 0) →
    RowsAreCodewords ⟨rows⟩

/-- **A good log**: its hash answers are injective, its permutation answers have distinct
capacities, and every root whose challenge it fixes accepts that challenge. -/
def DaGood (ℓ : Log) : Prop :=
  AnswersInj (lookH ℓ) ∧
    (∀ s s' u u', lookF ℓ s = some u → lookF ℓ s' = some u' → capOf u = capOf u' → s = s') ∧
    ∀ R z, daChal ℓ R = some z → Accepts ℓ R z

theorem daGood_nil : DaGood [] :=
  ⟨fun _ _ _ h ↦ by simp at h, fun _ _ _ _ h ↦ by simp at h, fun _ _ h ↦ by simp [daChal] at h⟩

theorem injOn_daHashOf {ℓ : Log} (h : AnswersInj (lookH ℓ)) : Set.InjOn (daHashOf ℓ) (daDom ℓ) := by
  intro a ha b hb he
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hb
  simp only [daHashOf, hu, hv, Option.getD_some] at he
  rw [← toBytes_injective he] at hv
  exact h a b u hu hv

/-- **A root that commits to a matrix with a row off the code accepts every challenge at which
that row fails the test**: the matrices it commits to have the same padded cells. -/
theorem accepts_of_row {ℓ : Log} (hinj : AnswersInj (lookH ℓ)) {R : Common.DigestBytes} {z : E}
    {rows₀ : List (List K)}
    (h₀ : LeanDa.commitIn (daHashOf ℓ) (LeanDa.cellsOfRows rows₀) ⊆ daDom ℓ)
    (hR₀ : LeanDa.commitCellsWithHash (daHashOf ℓ) (LeanDa.cellsOfRows rows₀) = R) {i₀ : ℕ}
    (hi₀ : i₀ < rows₀.length) (hcode : rowFn (rows₀.getD i₀ []) ∉ LeanDa.rsCode)
    (hz : LeanDa.innerProduct (LeanDa.dualCodewordAt z) (rowFn (rows₀.getD i₀ [])) ≠ 0) :
    Accepts ℓ R z := by
  intro rows₁ h₁ hR₁ horth
  exfalso
  have hp := paddedCell_eq_of_commit (injOn_daHashOf hinj) h₀ h₁ (hR₀.trans hR₁.symm)
  have hrow := rowFn_eq_of_paddedCell hp hi₀
  by_cases h1 : i₀ < rows₁.length
  · simp only [h1, ↓reduceIte] at hrow
    refine hz ?_
    rw [hrow, List.getD_eq_getElem _ _ h1]
    exact horth _ (List.getElem_mem h1)
  · simp only [h1, ↓reduceIte] at hrow
    exact hcode (hrow ▸ LeanDa.rsCode.zero_mem)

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

theorem mem_hIns_of_daDom {ℓ : Log} {a : Bytes} (h : a ∈ daDom ℓ) : a ∈ hIns ℓ := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
  exact mem_hIns_of_lookH hv

/-- A fresh sponge's input names its IV. -/
theorem freshSpongeInput_iv {iv R iv' R' : Common.DigestBytes}
    (h : LeanDa.freshSpongeInput iv R = LeanDa.freshSpongeInput iv' R') : iv = iv' :=
  LeanDa.eq_of_words fun i hi ↦ by
    have := congrArg (fun L : KeccakState ↦ L[i]'(by omega)) h
    simp only [LeanDa.freshSpongeInput, Vector.getElem_ofFn, hi, ↓reduceIte] at this
    exact congrArg K.ofLane this

/-- A fresh sponge's input names its root. -/
theorem freshSpongeInput_root {iv R iv' R' : Common.DigestBytes}
    (h : LeanDa.freshSpongeInput iv R = LeanDa.freshSpongeInput iv' R') : R = R' :=
  LeanDa.eq_of_words fun i hi ↦ by
    have := congrArg (fun L : KeccakState ↦ L[4 + i]'(by omega)) h
    simp only [LeanDa.freshSpongeInput, Vector.getElem_ofFn, show ¬ 4 + i < 4 by omega,
      show 4 + i < 8 by omega, ↓reduceIte, show 4 + i - 4 = i by omega] at this
    exact congrArg K.ofLane this

theorem capOf_duplexInput (s : KeccakState) (p : List (E × K)) :
    capOf (LeanDa.duplexInput ⟨s, p⟩) = capOf s := by
  funext i
  have h := LeanDa.duplexInput_high ⟨s, p⟩ (16 + i) (by omega) (by omega)
  simp only [capOf, Keccak.lane, Array.getD_eq_getD_getElem?]
  rw [Vector.getElem?_toArray, Vector.getElem?_toArray, Vector.getElem?_eq_getElem (by omega),
    Vector.getElem?_eq_getElem (by omega), h]

/-! ## A fresh hash answer -/

/-- **A fresh hash answer `u` at `x` that can spoil a good log**: a collision with an answer of the
log, a digest that `x` or an input of the log carries, or the IV or the root of a fresh sponge's
input among the log's permutation inputs. -/
def BadHDa (ℓ : Log) (x : Bytes) (u : Digest) : Prop :=
  u ∈ hOuts ℓ ∨ (∃ y ∈ x :: hIns ℓ, u.toBytes ∈ LeanDa.chunks y) ∨
    ∃ t ∈ fIns ℓ, ∃ iv R, t = LeanDa.freshSpongeInput iv R ∧ (iv = u.toBytes ∨ R = u.toBytes)

/-- **A fresh hash answer keeps a log good** unless it is bad (`BadHDa`). -/
theorem daGood_append_inl {ℓ : Log} (hg : DaGood ℓ) {x : Bytes} (hx : lookH ℓ x = none)
    {u : Digest} (hb : ¬ BadHDa ℓ x u) : DaGood (ℓ ++ [.inl (x, u)]) := by
  have hH := lookH_append_inl hx u
  have hF : ∀ s, lookF (ℓ ++ [.inl (x, u)]) s = lookF ℓ s := lookF_append_inl ℓ (x, u)
  refine ⟨fun y y' v hy hy' ↦ ?_, fun s s' v v' hs hs' ↦ ?_, fun R z hR ↦ ?_⟩
  · rw [hH] at hy hy'
    by_cases h1 : y = x <;> by_cases h2 : y' = x
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hy hy'
      subst hy
      exact absurd (Or.inl (mem_hOuts_of_lookH hy')) hb
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hy hy'
      subst hy'
      exact absurd (Or.inl (mem_hOuts_of_lookH hy)) hb
    · simp only [h1, h2, ↓reduceIte] at hy hy'
      exact hg.1 y y' v hy hy'
  · rw [hF] at hs hs'
    exact hg.2.1 s s' v v' hs hs'
  obtain ⟨hd, s₁, t, hhd, hs₁, ht, rfl⟩ := daChal_eq_some hR
  rw [hF] at hs₁ ht
  rw [hH] at hhd
  by_cases hxl : LeanDa.membershipLabel = x
  · simp only [hxl, ↓reduceIte, Option.some.injEq] at hhd
    subst hhd
    exact absurd (Or.inr (Or.inr ⟨_, mem_fIns_of_lookF hs₁, _, R, rfl, Or.inl rfl⟩)) hb
  simp only [hxl, ↓reduceIte] at hhd
  have hacc : Accepts ℓ R (zOf t) := hg.2.2 R _ (by simp [daChal, hhd, hs₁, ht])
  intro rows hsub hroot horth
  set f' := daHashOf (ℓ ++ [.inl (x, u)])
  have hdom : ∀ b ∈ daDom (ℓ ++ [.inl (x, u)]), b = x ∨ b ∈ daDom ℓ := fun b hb' ↦ by
    by_cases hbx : b = x
    · exact Or.inl hbx
    · refine Or.inr ?_
      have : lookH (ℓ ++ [.inl (x, u)]) b ≠ none := hb'
      exact (by simpa only [hH, hbx, ↓reduceIte] using this : lookH ℓ b ≠ none)
  have hnot : x ∉ LeanDa.commitIn f' (LeanDa.cellsOfRows rows) := fun hmem ↦ by
    have hfx : f' x = u.toBytes := by simp [f', daHashOf, hH]
    rcases LeanDa.commitIn_parent f' _ x hmem with h | ⟨b, hbm, h⟩
    · rw [hfx, hroot] at h
      exact hb (Or.inr (Or.inr ⟨_, mem_fIns_of_lookF hs₁, _, R, rfl, Or.inr h.symm⟩))
    · rw [hfx] at h
      rcases hdom b (hsub hbm) with rfl | hbd
      · exact hb (Or.inr (Or.inl ⟨b, List.mem_cons_self, h⟩))
      · exact hb (Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ (mem_hIns_of_daDom hbd), h⟩))
  have hagree : ∀ b ∈ LeanDa.commitIn f' (LeanDa.cellsOfRows rows), f' b = daHashOf ℓ b :=
    fun b hbm ↦ by
      have hbx : b ≠ x := fun h ↦ hnot (h ▸ hbm)
      simp [f', daHashOf, hH, hbx]
  obtain ⟨hin, hcom⟩ := LeanDa.commitIn_congr f' (daHashOf ℓ) _ hagree
  refine hacc rows (fun b hbm ↦ ?_) (hcom.trans hroot) horth
  rw [hin] at hbm
  exact (hdom b (hsub hbm)).resolve_left fun h ↦ hnot (h ▸ hbm)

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

/-- At most `64` digests are blocks of an input. -/
theorem sum_chunks_le (y : List UInt8) : ∑ u : Digest, ind (u.toBytes ∈ LeanDa.chunks y) ≤ 64 := by
  rw [sum_ind_eq_card]
  have h : (Finset.univ.filter fun u : Digest ↦ u.toBytes ∈ LeanDa.chunks y).card ≤
      (LeanDa.chunks y).card :=
    Finset.card_le_card_of_injOn (fun u ↦ u.toBytes) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (toBytes_injective.injOn)
  exact_mod_cast h.trans (LeanDa.card_chunks_le y)

/-- At most two digests are the IV or the root of a fresh sponge's input. -/
theorem sum_fresh_le (t : KeccakState) :
    ∑ u : Digest, (ind (∃ iv R, t = LeanDa.freshSpongeInput iv R ∧ iv = u.toBytes) +
      ind (∃ iv R, t = LeanDa.freshSpongeInput iv R ∧ R = u.toBytes)) ≤ 2 := by
  rw [Finset.sum_add_distrib]
  calc _ ≤ (1 : ℝ≥0∞) + 1 := add_le_add
        (sum_ind_le_one fun u u' ⟨iv, R, ht, hu⟩ ⟨iv', R', ht', hu'⟩ ↦ toBytes_injective
          (hu.symm.trans ((freshSpongeInput_iv (ht.symm.trans ht')).trans hu')))
        (sum_ind_le_one fun u u' ⟨iv, R, ht, hu⟩ ⟨iv', R', ht', hu'⟩ ↦ toBytes_injective
          (hu.symm.trans ((freshSpongeInput_root (ht.symm.trans ht')).trans hu')))
    _ = 2 := by norm_num

/-- **The count of bad hash answers**: at most `65 (|ℓ| + 1)` digests. -/
theorem sum_badHDa_le (ℓ : Log) (x : Bytes) :
    ∑ u, ind (BadHDa ℓ x u) ≤ ((65 * (ℓ.length + 1) : ℕ) : ℝ≥0∞) := by
  set T := fun (t : KeccakState) (u : Digest) ↦
    ind (∃ iv R, t = LeanDa.freshSpongeInput iv R ∧ iv = u.toBytes) +
      ind (∃ iv R, t = LeanDa.freshSpongeInput iv R ∧ R = u.toBytes)
  have hpt : ∀ u, ind (BadHDa ℓ x u) ≤
      ((hOuts ℓ).map fun v ↦ ind (v = u)).sum +
        ((x :: hIns ℓ).map fun y ↦ ind (u.toBytes ∈ LeanDa.chunks y)).sum +
        ((fIns ℓ).map fun t ↦ T t u).sum := by
    intro u
    refine (ind_or_le _ _).trans (add_le_add ?_ ?_) |>.trans_eq (add_assoc _ _ _).symm
    · exact (ind_mono fun h ↦ ⟨u, h, rfl⟩).trans (ind_exists_le _ _)
    refine (ind_or_le _ _).trans (add_le_add (ind_exists_le _ _) ?_)
    refine (ind_exists_le _ _).trans (List.sum_le_sum fun t _ ↦ ?_)
    refine (ind_mono fun ⟨iv, R, ht, h⟩ ↦ ?_).trans (ind_or_le _ _)
    rcases h with h | h
    · exact Or.inl ⟨iv, R, ht, h⟩
    · exact Or.inr ⟨iv, R, ht, h⟩
  have hlen := length_leftOf_add_rightOf ℓ
  calc ∑ u, ind (BadHDa ℓ x u)
      ≤ ∑ u, (((hOuts ℓ).map fun v ↦ ind (v = u)).sum +
          ((x :: hIns ℓ).map fun y ↦ ind (u.toBytes ∈ LeanDa.chunks y)).sum +
          ((fIns ℓ).map fun t ↦ T t u).sum) := Finset.sum_le_sum fun u _ ↦ hpt u
    _ = ((hOuts ℓ).map fun v ↦ ∑ u, ind (v = u)).sum +
          ((x :: hIns ℓ).map fun y ↦ ∑ u : Digest, ind (u.toBytes ∈ LeanDa.chunks y)).sum +
          ((fIns ℓ).map fun t ↦ ∑ u, T t u).sum := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_list_sum_comm, sum_list_sum_comm,
          sum_list_sum_comm]
    _ ≤ (hOuts ℓ).length * 1 + (x :: hIns ℓ).length * 64 + (fIns ℓ).length * 2 :=
        add_le_add (add_le_add
          (list_sum_le _ _ _ fun v _ ↦ sum_ind_le_one fun u u' hu hu' ↦ hu.symm.trans hu')
          (list_sum_le _ _ _ fun y _ ↦ sum_chunks_le y))
          (list_sum_le _ _ _ fun t _ ↦ sum_fresh_le t)
    _ ≤ _ := by
        simp only [hOuts, fIns, hIns, List.length_map, List.length_cons]
        have : (leftOf ℓ).length * 1 + ((leftOf ℓ).length + 1) * 64 + (rightOf ℓ).length * 2 ≤
            65 * (ℓ.length + 1) := by omega
        exact_mod_cast this

/-! ## A fresh permutation answer -/

/-- **A fresh permutation answer keeps a log good** unless its capacity is bad (`BadF`) or it is the
sample of a root whose matrices then pass the test without being codewords. -/
theorem daGood_append_inr {ℓ : Log} (hg : DaGood ℓ) {s : KeccakState} (hs : lookF ℓ s = none)
    {u : KeccakState} (hb : ¬ BadF ℓ s u)
    (hacc : ∀ hd R s₁, lookH ℓ LeanDa.membershipLabel = some hd →
      lookF ℓ (LeanDa.freshSpongeInput hd.toBytes R) = some s₁ →
      LeanDa.duplexInput ⟨s₁, []⟩ = s → Accepts ℓ R (zOf u)) :
    DaGood (ℓ ++ [.inr (s, u)]) := by
  have hH : lookH (ℓ ++ [.inr (s, u)]) = lookH ℓ := funext (lookH_append_inr ℓ (s, u))
  have hF := lookF_append_inr hs u
  have hdh : daHashOf (ℓ ++ [.inr (s, u)]) = daHashOf ℓ := by
    funext a
    simp only [daHashOf, hH]
  have hA : ∀ R z, Accepts (ℓ ++ [.inr (s, u)]) R z ↔ Accepts ℓ R z := fun R z ↦ by
    unfold Accepts daDom
    rw [hdh, hH]
  refine ⟨hH ▸ hg.1, fun y y' v v' hy hy' hc ↦ ?_, fun R z hR ↦ ?_⟩
  · rw [hF] at hy hy'
    by_cases h1 : y = s <;> by_cases h2 : y' = s
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hy hy'
      subst hy
      exact absurd (Or.inl ⟨v', mem_fOuts_of_lookF hy', hc.symm⟩) hb
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hy hy'
      subst hy'
      exact absurd (Or.inl ⟨v, mem_fOuts_of_lookF hy, hc⟩) hb
    · simp only [h1, h2, ↓reduceIte] at hy hy'
      exact hg.2.1 y y' v v' hy hy' hc
  rw [hA]
  obtain ⟨hd, s₁, t, hhd, hs₁, ht, rfl⟩ := daChal_eq_some hR
  rw [hH] at hhd
  rw [hF] at hs₁ ht
  by_cases hfs : LeanDa.freshSpongeInput hd.toBytes R = s
  · simp only [hfs, ↓reduceIte, Option.some.injEq] at hs₁
    subst hs₁
    exfalso
    by_cases hds : LeanDa.duplexInput ⟨u, []⟩ = s
    · refine hb (Or.inr (Or.inl ⟨s, List.mem_cons_self, ?_⟩))
      rw [← hds, capOf_duplexInput]
    · simp only [hds, ↓reduceIte] at ht
      refine hb (Or.inr (Or.inl ⟨_, List.mem_cons_of_mem _ (mem_fIns_of_lookF ht), ?_⟩))
      rw [capOf_duplexInput]
  simp only [hfs, ↓reduceIte] at hs₁
  by_cases hds : LeanDa.duplexInput ⟨s₁, []⟩ = s
  · simp only [hds, ↓reduceIte, Option.some.injEq] at ht
    subst ht
    exact hacc hd R s₁ hhd hs₁ hds
  · simp only [hds, ↓reduceIte] at ht
    exact hg.2.2 R _ (by simp [daChal, hhd, hs₁, ht])

/-- The challenge of a uniform state falls into the accepting set of a row off the code with
probability at most `(2^14 - 1) / 2^192`. -/
theorem sum_zOf_accept_le {w : LeanDa.Row} (hw : w ∉ LeanDa.rsCode) :
    (∑ u : KeccakState, ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (zOf u)) w = 0)) /
      Fintype.card KeccakState ≤ membershipε := by
  have hz : (∑ u : KeccakState, ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (zOf u)) w = 0)) =
      ∑ u : KeccakState, ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (challengeOf u)) w = 0) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [LeanDa.challengeOf_eq u]; rfl
  have hA := (Nat.cast_le (α := ℝ≥0∞)).mpr (LeanDa.card_acceptSet_le hw)
  have hc := sum_challengeOf_div (fun c ↦ ind (LeanDa.innerProduct (LeanDa.dualCodewordAt c) w = 0))
  rw [hz, hc, card_E]
  refine (ENNReal.div_le_div_right ((sum_ind_le_card _ (LeanDa.acceptSet w)
    fun _ hc ↦ by rw [LeanDa.mem_acceptSet]; exact hc).trans hA) _).trans (le_of_eq ?_)
  rw [membershipε, ENNReal.natCast_sub]
  norm_num

/-- **A fresh permutation answer spoils a good log** with probability at most
`(2 |ℓ| + 2) · 2^-256 + (2^14 - 1) / 2^192`. -/
theorem step_inr_le {ℓ : Log} (hg : DaGood ℓ) {s : KeccakState} (hs : lookF ℓ s = none) :
    (∑ u, ind (¬ DaGood (ℓ ++ [.inr (s, u)]))) / Fintype.card KeccakState ≤
      ((2 * ℓ.length + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 256 + membershipε := by
  classical
  by_cases hex : ∃ hd R s₁ rows₀ i₀, lookH ℓ LeanDa.membershipLabel = some hd ∧
      lookF ℓ (LeanDa.freshSpongeInput hd.toBytes R) = some s₁ ∧
      LeanDa.duplexInput ⟨s₁, []⟩ = s ∧
      LeanDa.commitIn (daHashOf ℓ) (LeanDa.cellsOfRows rows₀) ⊆ daDom ℓ ∧
      LeanDa.commitCellsWithHash (daHashOf ℓ) (LeanDa.cellsOfRows rows₀) = R ∧
      i₀ < rows₀.length ∧ rowFn (rows₀.getD i₀ []) ∉ LeanDa.rsCode
  · obtain ⟨hd, R, s₁, rows₀, i₀, hhd, hs₁, hds, h₀, hR₀, hi₀, hcode⟩ := hex
    set w := rowFn (rows₀.getD i₀ [])
    have hpt : ∀ u, ind (¬ DaGood (ℓ ++ [.inr (s, u)])) ≤
        ind (BadF ℓ s u) + ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (zOf u)) w = 0) := by
      intro u
      refine (ind_mono fun hng ↦ ?_).trans (ind_or_le _ _)
      by_contra hno
      push Not at hno
      refine hng (daGood_append_inr hg hs hno.1 fun hd' R' s₁' hhd' hs₁' hds' ↦ ?_)
      rw [hhd] at hhd'
      cases hhd'
      have hc : capOf s₁' = capOf s₁ := by
        rw [← capOf_duplexInput s₁' [], ← capOf_duplexInput s₁ [], hds, hds']
      have hR := freshSpongeInput_root (hg.2.1 _ _ _ _ hs₁' hs₁ hc)
      subst hR
      exact accepts_of_row hg.1 h₀ hR₀ hi₀ hcode hno.2
    calc (∑ u, ind (¬ DaGood (ℓ ++ [.inr (s, u)]))) / Fintype.card KeccakState
        ≤ (∑ u, (ind (BadF ℓ s u) +
            ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (zOf u)) w = 0))) /
            Fintype.card KeccakState := by gcongr with u; exact hpt u
      _ = (∑ u, ind (BadF ℓ s u)) / Fintype.card KeccakState +
            (∑ u, ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (zOf u)) w = 0)) /
              Fintype.card KeccakState := by rw [Finset.sum_add_distrib, ENNReal.add_div]
      _ ≤ _ := add_le_add (sum_badF_div_le ℓ s) (sum_zOf_accept_le hcode)
  · have hpt : ∀ u, ind (¬ DaGood (ℓ ++ [.inr (s, u)])) ≤ ind (BadF ℓ s u) := by
      intro u
      refine ind_mono fun hng ↦ ?_
      by_contra hno
      refine hng (daGood_append_inr hg hs hno fun hd R s₁ hhd hs₁ hds rows₁ h₁ hR₁ _ ↦ ?_)
      intro row hrow
      by_contra hcode
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
      exact hex ⟨hd, R, s₁, rows₁, i, hhd, hs₁, hds, h₁, hR₁, hi,
        by rwa [List.getD_eq_getElem _ _ hi]⟩
    calc (∑ u, ind (¬ DaGood (ℓ ++ [.inr (s, u)]))) / Fintype.card KeccakState
        ≤ (∑ u, ind (BadF ℓ s u)) / Fintype.card KeccakState := by gcongr with u; exact hpt u
      _ ≤ _ := (sum_badF_div_le ℓ s).trans le_self_add

/-! ## The bound -/

/-- The potential: `1` on a log that is not good. -/
noncomputable def daPot (ℓ : Log) : ℝ≥0∞ := ind (¬ DaGood ℓ)

/-- **The potential's step**: below `n` entries, a fresh answer raises it by at most
`membershipε + membershipFailBound n` in expectation. -/
theorem daPot_logStepBelow (n : ℕ) :
    LogStepBelow n daPot (membershipε + membershipFailBound n) := by
  have hfb : ∀ ℓ : Log, ℓ.length < n →
      ((65 * (ℓ.length + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ membershipFailBound n := fun ℓ hl ↦ by
    unfold membershipFailBound
    gcongr
    omega
  refine ⟨fun ℓ x hl hx ↦ ?_, fun ℓ s hl hs ↦ ?_⟩
  · by_cases hg : DaGood ℓ
    · have hx' : lookH ℓ x = none := (lookL_eq_none_iff ℓ x).mpr hx
      have hpt : ∀ u, daPot (ℓ ++ [.inl (x, u)]) ≤ ind (BadHDa ℓ x u) := fun u ↦
        ind_mono fun hng ↦ by_contra fun hb ↦ hng (daGood_append_inl hg hx' hb)
      calc (∑ u, daPot (ℓ ++ [.inl (x, u)])) / Fintype.card Digest
          ≤ (∑ u, ind (BadHDa ℓ x u)) / Fintype.card Digest := by gcongr with u; exact hpt u
        _ ≤ ((65 * (ℓ.length + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
            rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
            gcongr
            exact sum_badHDa_le ℓ x
        _ ≤ daPot ℓ + (membershipε + membershipFailBound n) :=
            (hfb ℓ hl).trans (le_add_self.trans le_add_self)
    · rw [daPot, ind_of hg]
      exact (avg_le_of_le fun u ↦ ind_le_one _).trans le_self_add
  · by_cases hg : DaGood ℓ
    · have hs' : lookF ℓ s = none := (lookR_eq_none_iff ℓ s).mpr hs
      refine (step_inr_le hg hs').trans ?_
      rw [add_comm (membershipε)]
      refine le_add_left (add_le_add ?_ le_rfl)
      refine le_trans ?_ (hfb ℓ hl)
      rw [div_eq_mul_inv, ENNReal.inv_pow]
      gcongr
      omega
    · rw [daPot, ind_of hg]
      exact (avg_le_of_le fun u ↦ ind_le_one _).trans le_self_add

/-- **A log run of `Q` queries ends good** except with probability at most
`Q · (membershipε + membershipFailBound Q)`. -/
theorem prob_not_daGood_le {α : Type} (X : OracleComp KeccakCalls α) (Q : ℕ)
    (hX : IsTotalQueryBound X Q) :
    Pr{let w ← (simulateQ loggedRO X).run []}[¬ DaGood w.2] ≤
      Q * (membershipε + membershipFailBound Q) := by
  have h := prEvent_run_loggedRO_le_of_freshStepBelow Q (daPot_logStepBelow Q) X Q hX []
    (by simp) (fun _ ℓ ↦ ¬ DaGood ℓ) (fun z _ hz ↦ by rw [daPot, ind_of hz])
  rwa [daPot, ind_of_not (not_not.mpr daGood_nil), zero_add] at h

/-! ## The experiment at a log's answers -/

theorem simulateQ_merkleRootM {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl KeccakCalls m) (H : Bytes → OracleComp KeccakCalls Common.DigestBytes) :
    ∀ (d : ℕ) (f : ℕ → OracleComp KeccakCalls Common.DigestBytes),
      simulateQ impl (LeanDa.merkleRootMWithHash H d f) =
        LeanDa.merkleRootMWithHash (fun a ↦ simulateQ impl (H a)) d (fun i ↦ simulateQ impl (f i))
  | 0, _ => rfl
  | d + 1, f => by
    show simulateQ impl (LeanDa.merkleRootMWithHash H d (LeanDa.upMWithHash H f)) =
      LeanDa.merkleRootMWithHash _ d (LeanDa.upMWithHash _ _)
    rw [simulateQ_merkleRootM impl H d]
    congr 1
    funext i
    simp only [LeanDa.upMWithHash, simulateQ_bind]

theorem simulateQ_commitCellsM {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl KeccakCalls m) (H : Bytes → OracleComp KeccakCalls Common.DigestBytes)
    {r : ℕ} (c : Fin (r * 128) → LeanDa.Cell) :
    simulateQ impl (LeanDa.commitCellsMWithHash H c) =
      LeanDa.commitCellsMWithHash (fun a ↦ simulateQ impl (H a)) c := by
  rw [LeanDa.commitCellsMWithHash, LeanDa.commitCellsMWithHash, simulateQ_merkleRootM]
  congr 1
  funext i
  rw [LeanDa.blobRootMWithHash, LeanDa.blobRootMWithHash, simulateQ_merkleRootM]
  rfl

theorem simulateQ_daHash (ℓ : Log) (a : Bytes) :
    simulateQ (lookImpl ℓ) (daHash a) = (lookH ℓ a).map Digest.toBytes := by
  simp only [daHash, simulateQ_map, simulateQ_queryH]
  rfl

theorem simulateQ_challenge (ℓ : Log) (R : Common.DigestBytes) :
    simulateQ (lookImpl ℓ) (LeanDa.membershipChallengeMWithHash daHash callKeccakF1600 R) =
      daChal ℓ R := by
  simp only [LeanDa.membershipChallengeMWithHash, LeanDa.Sponge.newWith,
    LeanDa.Sponge.sampleWith, LeanDa.Sponge.duplexWith, simulateQ_bind, simulateQ_pure,
    simulateQ_queryF, simulateQ_daHash, daChal]
  rcases lookH ℓ LeanDa.membershipLabel with _ | hd
  · rfl
  simp only [implF, lookImpl, Option.map_some, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  have e : ∀ s, logLookup ℓ (.inr s) = lookF ℓ s := fun _ ↦ rfl
  simp only [e]
  rcases lookF ℓ (LeanDa.freshSpongeInput hd.toBytes R) with _ | s₁
  · rfl
  simp only [Option.bind_some]
  rcases lookF ℓ (LeanDa.duplexInput ⟨s₁, []⟩) with _ | t <;> rfl

/-- **A record's root and challenge at a log's answers**: the root is the commitment of the rows
under the log's hash, every input of it answered, and the challenge is the log's for the record's
root. -/
theorem of_simulateQ_checkOne {ℓ : Log} {r : MembershipRecord} {root : Common.DigestBytes} {z : E}
    (h : simulateQ (lookImpl ℓ) (membershipCheckOne r) = some (root, z)) :
    root = LeanDa.commitCellsWithHash (daHashOf ℓ) (LeanDa.cellsOfRows r.2) ∧
      LeanDa.commitIn (daHashOf ℓ) (LeanDa.cellsOfRows r.2) ⊆ daDom ℓ ∧
      daChal ℓ r.1.toBytes = some z := by
  simp only [membershipCheckOne, simulateQ_bind, simulateQ_pure, simulateQ_commitCellsM,
    simulateQ_challenge] at h
  obtain ⟨root', h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z', h2, h3⟩ := Option.bind_eq_some_iff.mp h
  cases h3
  have hg : ∀ a u, simulateQ (lookImpl ℓ) (daHash a) = some u → u = daHashOf ℓ a := by
    intro a u hu
    rw [simulateQ_daHash] at hu
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hu
    simp [daHashOf, hv]
  obtain ⟨hr, hin⟩ := LeanDa.commitCellsM_some (daHashOf ℓ) hg _ _ h1
  refine ⟨hr, fun a ha hn ↦ hin a ha ?_, h2⟩
  rw [simulateQ_daHash]
  have : lookH ℓ a = none := by simpa [daDom] using hn
  rw [this]
  rfl

theorem of_simulateQ_mapM {ℓ : Log} :
    ∀ (rs : List MembershipRecord) (outs : List (Common.DigestBytes × E)),
      simulateQ (lookImpl ℓ) (rs.mapM membershipCheckOne) = some outs →
        ∀ p ∈ rs.zip outs, simulateQ (lookImpl ℓ) (membershipCheckOne p.1) = some p.2
  | [], _, _, p, hp => by simp at hp
  | r :: rs, outs, h, p, hp => by
    rw [List.mapM_cons, simulateQ_bind] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    rw [simulateQ_bind] at h
    obtain ⟨os, hos, h⟩ := Option.bind_eq_some_iff.mp h
    rw [simulateQ_pure] at h
    cases h
    rcases List.mem_cons.mp (by simpa using hp) with rfl | hp'
    · exact ho
    · exact of_simulateQ_mapM rs os hos p (by simpa using hp')

/-- **No bad record at a good log**: the experiment's answers read from a good log make no record
bad. -/
theorem not_membershipBad_of_good {ℓ : Log} (hg : DaGood ℓ) {N : ℕ} {rs : List MembershipRecord}
    {outs : List (Common.DigestBytes × E)}
    (h : simulateQ (lookImpl ℓ) (membershipCheck N rs) = some outs) :
    ∀ p ∈ (daRecords N rs).zip outs, ¬ MembershipBad p.1 p.2 := by
  intro p hp ⟨hroot, horth, hcode⟩
  obtain ⟨hr, hin, hz⟩ := of_simulateQ_checkOne (of_simulateQ_mapM _ outs h p hp)
  exact hcode (hg.2.2 _ _ hz p.1.2 hin (hr.symm.trans hroot) horth)

/-! ## The experiment's calls -/

section Cost

variable (w : KeccakCalls.Domain → ℕ)

theorem cost_daHash (a : Bytes) : Common.QueryCostAtMost (daHash a) w (w (.inl a)) :=
  Common.isWeightBound_map _ (Common.isWeightBound_query w (.inl a))

theorem cost_merkleRootM (hw : ∀ a b, w (.inl (LeanDa.pairBytes a b)) ≤ 1) :
    ∀ (d : ℕ) (f : ℕ → OracleComp KeccakCalls Common.DigestBytes) (c : ℕ),
      (∀ i, Common.QueryCostAtMost (f i) w c) →
        Common.QueryCostAtMost (LeanDa.merkleRootMWithHash daHash d f) w (2 ^ d * (c + 1))
  | 0, f, c, hf => (hf 0).mono (by omega)
  | d + 1, f, c, hf => by
    have hup : ∀ i, Common.QueryCostAtMost (LeanDa.upMWithHash daHash f i) w (c + (c + 1)) :=
      fun i ↦ (hf _).bind fun a ↦ (hf _).bind fun b ↦ (cost_daHash w _).mono (hw a b)
    exact (cost_merkleRootM hw d _ _ hup).mono (le_of_eq (by ring))

theorem cost_commitCellsM (hw : ∀ a b, w (.inl (LeanDa.pairBytes a b)) ≤ 1) (cc : ℕ)
    (hcell : ∀ x, w (.inl (LeanDa.cellBytes x)) ≤ cc) {r : ℕ} (c : Fin (r * 128) → LeanDa.Cell) :
    Common.QueryCostAtMost (LeanDa.commitCellsMWithHash daHash c) w
      (LeanDa.paddedRowCount r * (2 ^ 7 * (cc + 1) + 1)) :=
  cost_merkleRootM w hw _ _ _ fun _ ↦ cost_merkleRootM w hw 7 _ _ fun _ ↦
    (cost_daHash w _).mono (hcell _)

theorem cost_challenge (hlab : w (.inl LeanDa.membershipLabel) ≤ 1)
    (hF : ∀ s, w (.inr s) ≤ 1) (R : Common.DigestBytes) :
    Common.QueryCostAtMost (LeanDa.membershipChallengeMWithHash daHash callKeccakF1600 R) w
      (1 + (1 + (1 + 0))) := by
  unfold LeanDa.membershipChallengeMWithHash LeanDa.Sponge.newWith LeanDa.Sponge.sampleWith
    LeanDa.Sponge.duplexWith
  refine ((cost_daHash w _).mono hlab).bind fun iv ↦ ?_
  simp only [bind_assoc, pure_bind]
  refine ((Common.isWeightBound_query w (.inr _)).mono (hF _)).bind fun s ↦ ?_
  refine ((Common.isWeightBound_query w (.inr _)).mono (hF _)).bind fun t ↦ ?_
  exact Common.isWeightBound_pure _ w 0

theorem paddedRowCount_le {r : ℕ} (hr : r ≤ LeanDa.maxRows) :
    LeanDa.paddedRowCount r ≤ LeanDa.maxRows := by
  unfold LeanDa.paddedRowCount LeanDa.logPaddedRowCount
  have h : Nat.clog 2 r ≤ 10 := Nat.clog_le_of_le_pow (by simpa [LeanDa.maxRows] using hr)
  calc 2 ^ Nat.clog 2 r ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) h
    _ = LeanDa.maxRows := rfl

theorem cost_checkOne (hw : ∀ a b, w (.inl (LeanDa.pairBytes a b)) ≤ 1) (cc : ℕ)
    (hcell : ∀ x, w (.inl (LeanDa.cellBytes x)) ≤ cc)
    (hlab : w (.inl LeanDa.membershipLabel) ≤ 1) (hF : ∀ s, w (.inr s) ≤ 1)
    {r : MembershipRecord} (hr : DaShape r.2) :
    Common.QueryCostAtMost (membershipCheckOne r) w
      (LeanDa.maxRows * (2 ^ 7 * (cc + 1) + 1) + 3) := by
  refine ((cost_commitCellsM w hw cc hcell _).mono
    (Nat.mul_le_mul_right _ (paddedRowCount_le hr.2.1))).bind fun _ ↦ ?_
  exact (cost_challenge w hlab hF _).bind fun _ ↦ Common.isWeightBound_pure _ w 0

theorem cost_mapM {c : ℕ} (rs : List MembershipRecord)
    (h : ∀ r ∈ rs, Common.QueryCostAtMost (membershipCheckOne r) w c) :
    Common.QueryCostAtMost (rs.mapM membershipCheckOne) w (rs.length * c) := by
  induction rs with
  | nil => exact Common.isWeightBound_pure _ w _
  | cons r rs ih =>
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h r List.mem_cons_self).bind fun _ ↦
      (ih fun r' hr' ↦ h r' (List.mem_cons_of_mem _ hr')).bind fun _ ↦
        Common.isWeightBound_pure _ w 0

theorem length_daRecords_le (N : ℕ) (rs : List MembershipRecord) : (daRecords N rs).length ≤ N :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem daShape_of_mem_daRecords {N : ℕ} {rs : List MembershipRecord} {r : MembershipRecord}
    (h : r ∈ daRecords N rs) : DaShape r.2 := by
  simpa using (List.mem_filter.mp h).2

/-- **The experiment's calls**, for a weight with the hashes of nodes and of the label and the
permutation at most one, a cell's hash at most `cc`. -/
theorem cost_membershipCheck (hw : ∀ a b, w (.inl (LeanDa.pairBytes a b)) ≤ 1) (cc : ℕ)
    (hcell : ∀ x, w (.inl (LeanDa.cellBytes x)) ≤ cc)
    (hlab : w (.inl LeanDa.membershipLabel) ≤ 1) (hF : ∀ s, w (.inr s) ≤ 1)
    (N : ℕ) (rs : List MembershipRecord) :
    Common.QueryCostAtMost (membershipCheck N rs) w
      (N * (LeanDa.maxRows * (2 ^ 7 * (cc + 1) + 1) + 3)) :=
  (cost_mapM w _ fun _ hr ↦ cost_checkOne w hw cc hcell hlab hF (daShape_of_mem_daRecords hr)).mono
    (Nat.mul_le_mul_right _ (length_daRecords_le N rs))

end Cost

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


/-- The experiment makes at most `membershipQueryBound` calls per record. -/
theorem isTotalQueryBound_membershipCheck (N : ℕ) (rs : List MembershipRecord) :
    IsTotalQueryBound (membershipCheck N rs) (N * membershipQueryBound) :=
  isTotalQueryBound_of_cost (cost_membershipCheck _ (fun _ _ ↦ le_rfl) 1 (fun _ ↦ le_rfl) le_rfl
    (fun _ ↦ le_rfl) N rs)

/-! ## The bound -/

/-- **Membership against two random oracles**: an adversary of `QA` queries outputs records, and
the experiment computes the roots and challenges of the first `N` of the DA shape. The probability
that one of them is bad at the answers it read is at most
`(QA + N · membershipQueryBound) · (membershipε + membershipFailBound (QA + N · membershipQueryBound))`.
-/
theorem membership_rom (A : OracleComp KeccakCalls (List MembershipRecord)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) (N : ℕ) :
    Pr{let w ← (simulateQ loggedRO
        (A >>= fun rs ↦ (fun b ↦ (rs, b)) <$> membershipCheck N rs)).run []}[
      ¬ DaGood w.2] ≤
      (QA + N * membershipQueryBound : ℕ) *
        (membershipε + membershipFailBound (QA + N * membershipQueryBound)) :=
  prob_not_daGood_le _ _ (isTotalQueryBound_bind hA fun rs ↦
    (isQueryBound_map_iff _ _ _ _ _).mpr (isTotalQueryBound_membershipCheck N rs))

/-! ## The tree's nodes -/

/-- **A node with a bad membership challenge is a bad record at Keccak**: its claim's root and its
matrix's rows. -/
theorem membershipBad_of_node (n : TreeNode) (h : MembershipBadAt n) :
    ∃ r : MembershipRecord, DaShape r.2 ∧
      MembershipBad r (LeanDa.commitCells keccakF1600 (LeanDa.cellsOfRows r.2),
        Da.membershipChallengeOf r.1) := by
  obtain ⟨_, -, claim, matrix, -, hclaim, ⟨h1, h2, h3, h4, h5⟩, hcode⟩ := h
  refine ⟨(claim.daRoot, matrix.rows), ⟨h1, h2, h3⟩, h4, fun row hrow ↦ ?_, hcode⟩
  have := h5 row hrow
  rwa [hclaim] at this

end
end Recursion.Rom
