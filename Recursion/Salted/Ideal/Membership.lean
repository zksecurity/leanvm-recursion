/-
  Recursion.Salted.Ideal.Membership

  The salted membership game against two random functions: a log whose hash is injective, whose
  permutation answers have distinct capacities, and in which every root whose challenge the log
  fixes under a seed commits under that seed only to matrices that pass the test at it if they are
  codewords.
-/

module

public import Recursion.Salted.Ideal.Answers
public import Recursion.Rom.Membership

/-!
# Membership against two random functions

The argument of `Recursion/Rom/Membership.lean` with the keyed hash and the salted seed call. At a
log `ℓ` and a seed, the keyed hash is the log's answer at the keyed input (`kHashOf`), the root's
challenge is the challenge squeezed from the seed call of the seed, the root and the label's answer
(`sChal`), and a root **accepts** a challenge (`SAccepts`) when every matrix whose keyed
commitment's inputs the log answers, which commits to the root and passes the test at the
challenge, is a matrix of codewords. A log is **good** (`SGood`) when its hash answers are
injective, its permutation answers have distinct capacities, and every root accepts the challenge
the log fixes for it under every seed.

* **A fresh hash answer** keeps a log good unless it is one of the log's answers, a half of a
  `64`-byte payload of a keyed input of the log or of its own input, or the label or the root of a
  seed call among the permutation inputs (`BadHS`): at most `3 |ℓ| + 2` digests
  (`sum_badHS_le`). A new commitment to a root through the fresh answer needs one of these: the
  fresh digest is the root, or a half of its parent, a node of `64` bytes (`commitIn_parent64`).
* **A fresh permutation answer** keeps a log good unless its capacity is bad (leanVM's `BadF`) or it
  is the squeeze after a root's seed call, at a challenge at which the first row off the code of
  the root's one padded matrix passes: at most `membershipError` (`step_inr_le'`).
* So a run of at most `N` queries ends good except with probability at most
  `N · (membershipError + 3N/2^256)` (`prob_not_sGood_le`), and at a good log the membership game
  is not won (`not_sGood_of_winsMembership`): the challenge the game reads is the one the log fixes,
  and the commitment read with answers in `Option` is the keyed commitment at the log
  (`commitCellsM_some`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Trees -/

section Tree

variable (f : List UInt8 → Common.DigestBytes) {r : ℕ}

/-- **The parent of a commitment's input** is the root, or a node of `64` bytes holding the
input's digest. -/
theorem commitIn_parent64 (c : Fin (r * 128) → LeanDa.Cell) (a : List UInt8)
    (ha : a ∈ LeanDa.commitIn f c) :
    f a = LeanDa.commitCellsWithHash f c ∨
      ∃ b ∈ LeanDa.commitIn f c, b.length = 64 ∧ f a ∈ LeanDa.chunks b := by
  have hblobT : ∀ i < LeanDa.paddedRowCount r, ∀ v,
      (v = LeanDa.merkleRootWithHash f 7 (LeanDa.cellLeavesWithHash f c i) ∨
        ∃ b ∈ LeanDa.merkleIn f 7 (LeanDa.cellLeavesWithHash f c i), v ∈ LeanDa.chunks b) →
      v = LeanDa.commitCellsWithHash f c ∨
        ∃ b ∈ LeanDa.commitIn f c, b.length = 64 ∧ v ∈ LeanDa.chunks b := by
    rintro i hi v (rfl | ⟨b, hb, h⟩)
    · rcases LeanDa.leaf_mem f _ (LeanDa.blobRootWithHash f c) i hi with h | ⟨b, hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, LeanDa.topTree_sub f c hb, length_of_mem_merkleIn f _ _ b hb, h⟩
    · exact Or.inr ⟨b, LeanDa.blobTree_sub f c hi hb, length_of_mem_merkleIn f _ _ b hb, h⟩
  rcases ha with ((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, ha⟩) | ha)
  · exact hblobT i hi _
      (LeanDa.leaf_mem f 7 (LeanDa.cellLeavesWithHash f c i) j (by simpa using hj))
  · exact hblobT i hi _ (LeanDa.merkleIn_parent f 7 _ a ha)
  · rcases LeanDa.merkleIn_parent f _ _ a ha with h | ⟨b, hb, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, LeanDa.topTree_sub f c hb, length_of_mem_merkleIn f _ _ b hb, h⟩

variable {f} {h : List UInt8 → Option Common.DigestBytes}

theorem upM_some {fL : ℕ → Option Common.DigestBytes} {i : ℕ} {v : Common.DigestBytes}
    (hv : LeanDa.upMWithHash h fL i = some v) :
    ∃ a b, fL (2 * i) = some a ∧ fL (2 * i + 1) = some b ∧ h (LeanDa.pairBytes a b) = some v := by
  simp only [LeanDa.upMWithHash, bind, Option.bind_eq_some_iff] at hv
  obtain ⟨a, ha, b, hb, hab⟩ := hv
  exact ⟨a, b, ha, hb, hab⟩

/-- **A Merkle root computed with answers in `Option`** is the root computed with a hash that
agrees with the answers, over leaves that are the given ones, and the tree's inputs are answered. -/
theorem merkleRootM_some (hf : ∀ a v, h a = some v → f a = v) :
    ∀ (d : ℕ) (fL : ℕ → Option Common.DigestBytes) {root : Common.DigestBytes},
      LeanDa.merkleRootMWithHash h d fL = some root →
        (∀ i < 2 ^ d, fL i = some ((fL i).getD default)) ∧
          LeanDa.merkleIn f d (fun i ↦ (fL i).getD default) ⊆ {a | h a ≠ none} ∧
          LeanDa.merkleRootWithHash f d (fun i ↦ (fL i).getD default) = root
  | 0, fL, root, hr => by
    refine ⟨fun i hi ↦ ?_, fun _ h ↦ h.elim, ?_⟩
    · obtain rfl : i = 0 := by simpa using hi
      simp [show fL 0 = some root from hr]
    · show (fL 0).getD default = root
      simp [show fL 0 = some root from hr]
  | d + 1, fL, root, hr => by
    obtain ⟨h1, h2, h3⟩ := merkleRootM_some hf d (LeanDa.upMWithHash h fL) hr
    have hpair : ∀ i < 2 ^ d, ∃ a b, fL (2 * i) = some a ∧ fL (2 * i + 1) = some b ∧
        h (LeanDa.pairBytes a b) = some ((LeanDa.upMWithHash h fL i).getD default) :=
      fun i hi ↦ upM_some (h1 i hi)
    set L := fun i ↦ (fL i).getD default
    have hL : ∀ i < 2 ^ (d + 1), fL i = some (L i) := by
      intro i hi
      obtain ⟨a, b, ha, hb, -⟩ := hpair (i / 2) (by rw [pow_succ] at hi; omega)
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · rw [show 2 * k / 2 = k by omega] at ha
        simp [L, ha]
      · rw [show (2 * k + 1) / 2 = k by omega] at hb
        simp [L, hb]
    have hup : ∀ i < 2 ^ d, (LeanDa.upMWithHash h fL i).getD default = LeanDa.upWithHash f L i := by
      intro i hi
      obtain ⟨a, b, ha, hb, hab⟩ := hpair i hi
      have ea : L (2 * i) = a := by simp [L, ha]
      have eb : L (2 * i + 1) = b := by simp [L, hb]
      rw [LeanDa.upWithHash, ea, eb]
      exact (hf _ _ hab).symm
    obtain ⟨hin, hroot⟩ := LeanDa.merkleIn_congr f f d
      (fun i ↦ (LeanDa.upMWithHash h fL i).getD default)
      (LeanDa.upWithHash f L) hup fun _ _ ↦ rfl
    refine ⟨hL, ?_, ?_⟩
    · rintro x (⟨i, hi, rfl⟩ | hx)
      · obtain ⟨a, b, ha, hb, hab⟩ := hpair i hi
        have ea : L (2 * i) = a := by simp [L, ha]
        have eb : L (2 * i + 1) = b := by simp [L, hb]
        show h _ ≠ none
        rw [ea, eb, hab]
        simp
      · rw [hin] at hx
        exact h2 hx
    · show LeanDa.merkleRootWithHash f d (LeanDa.upWithHash f L) = root
      rw [hroot]
      exact h3

/-- **A commitment computed with answers in `Option`** is the commitment computed with a hash that
agrees with the answers, and its inputs are answered. -/
theorem commitCellsM_some (hf : ∀ a v, h a = some v → f a = v) (c : Fin (r * 128) → LeanDa.Cell)
    {root : Common.DigestBytes} (hc : LeanDa.commitCellsMWithHash h c = some root) :
    LeanDa.commitIn f c ⊆ {a | h a ≠ none} ∧ LeanDa.commitCellsWithHash f c = root := by
  obtain ⟨h1, h2, h3⟩ := merkleRootM_some hf _ _ hc
  have hblob : ∀ i < LeanDa.paddedRowCount r,
      LeanDa.merkleIn f 7 (LeanDa.cellLeavesWithHash f c i) ⊆ {a | h a ≠ none} ∧
        (∀ j < 2 ^ 7, h (LeanDa.cellBytes (LeanDa.paddedCell c i j)) ≠ none) ∧
        LeanDa.blobRootWithHash f c i = (LeanDa.blobRootMWithHash h c i).getD default := by
    intro i hi
    obtain ⟨k1, k2, k3⟩ := merkleRootM_some hf 7 (LeanDa.cellLeavesMWithHash h c i) (h1 i hi)
    have hleaf : ∀ j < 2 ^ 7, (LeanDa.cellLeavesMWithHash h c i j).getD default =
        LeanDa.cellLeavesWithHash f c i j := by
      intro j hj
      have := k1 j hj
      rw [LeanDa.cellLeaves_eq]
      exact (hf _ _ this).symm
    obtain ⟨hin, hroot⟩ := LeanDa.merkleIn_congr f f 7 _ _ hleaf fun _ _ ↦ rfl
    refine ⟨by rw [hin]; exact k2, fun j hj ↦ ?_, ?_⟩
    · have := k1 j hj
      simp only [LeanDa.cellLeavesMWithHash] at this
      rw [this]
      simp
    · show LeanDa.merkleRootWithHash f 7 _ = _
      rw [hroot, k3]
  have htop : ∀ i < 2 ^ LeanDa.logPaddedRowCount r,
      (LeanDa.blobRootMWithHash h c i).getD default = LeanDa.blobRootWithHash f c i :=
    fun i hi ↦ ((hblob i hi).2.2).symm
  obtain ⟨hin, hroot⟩ := LeanDa.merkleIn_congr f f _ _ _ htop fun _ _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rintro x ((⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, hx⟩) | hx)
    · exact (hblob i hi).2.1 j (by simpa using hj)
    · exact (hblob i hi).1 hx
    · rw [hin] at hx
      exact h2 hx
  · show LeanDa.merkleRootWithHash f _ _ = _
    rw [hroot, h3]

end Tree

/-! ## The log's view under a seed -/

/-- The keyed hash under `seed` at a log's answers, `default` outside them. -/
def kHashOf (ℓ : Log) (seed : Digest) (a : Bytes) : Common.DigestBytes :=
  ((lookH ℓ (keyedInput seed a)).getD default).toBytes

/-- The inputs whose keyed input under `seed` the log answers. -/
def kDom (ℓ : Log) (seed : Digest) : Set Bytes := {a | lookH ℓ (keyedInput seed a) ≠ none}

/-- **The challenge a log fixes for a root under a seed**: the label's answer, the seed call's
answer, and the squeeze's challenge, each answered by the log. -/
def sChal (ℓ : Log) (seed root : Digest) : Option E :=
  (lookH ℓ LeanDa.membershipLabel).bind fun label ↦
    (lookF ℓ (membershipSeedInput label seed root)).bind fun s ↦
      (lookF ℓ (duplexInput ⟨s, []⟩)).map challengeOf

/-- **A root accepts a challenge under a seed at a log**: every matrix whose keyed commitment's
inputs the log answers, which commits to the root and passes the test at the challenge, is a
matrix of codewords. -/
def SAccepts (ℓ : Log) (seed root : Digest) (z : E) : Prop :=
  ∀ rows : List (List K),
    LeanDa.commitIn (kHashOf ℓ seed) (LeanDa.cellsOfRows rows) ⊆ kDom ℓ seed →
    LeanDa.commitCellsWithHash (kHashOf ℓ seed) (LeanDa.cellsOfRows rows) = root.toBytes →
    (∀ row ∈ rows, LeanDa.innerProduct (LeanDa.dualCodewordAt z) (rowFn row) = 0) →
    RowsAreCodewords ⟨rows⟩

/-- **A good log**: its hash answers are injective, its permutation answers have distinct
capacities, and every root accepts the challenge the log fixes for it under every seed. -/
def SGood (ℓ : Log) : Prop :=
  AnswersInj (lookH ℓ) ∧
    (∀ s s' u u', lookF ℓ s = some u → lookF ℓ s' = some u' → capOf u = capOf u' → s = s') ∧
    ∀ seed root z, sChal ℓ seed root = some z → SAccepts ℓ seed root z

theorem sGood_nil : SGood [] :=
  ⟨fun _ _ _ h ↦ by simp at h, fun _ _ _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp [sChal] at h⟩

theorem sChal_eq_some {ℓ : Log} {seed root : Digest} {z : E} (h : sChal ℓ seed root = some z) :
    ∃ label s t, lookH ℓ LeanDa.membershipLabel = some label ∧
      lookF ℓ (membershipSeedInput label seed root) = some s ∧
      lookF ℓ (duplexInput ⟨s, []⟩) = some t ∧ challengeOf t = z := by
  simp only [sChal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨label, h1, s, h2, t, h3, h4⟩ := h
  exact ⟨label, s, t, h1, h2, h3, h4⟩

theorem drop_keyedInput (seed : Digest) (b : Bytes) : (keyedInput seed b).drop 272 = b := by
  rw [keyedInput, List.drop_left' (by rw [List.length_append, digestBytes_length,
    List.length_replicate])]

theorem keyedInput_injective (seed : Digest) : Function.Injective (keyedInput seed) :=
  fun a b h ↦ by rw [← drop_keyedInput seed a, h, drop_keyedInput]

theorem injOn_kHashOf {ℓ : Log} (h : AnswersInj (lookH ℓ)) (seed : Digest) :
    Set.InjOn (kHashOf ℓ seed) (kDom ℓ seed) := by
  intro a ha b hb he
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hb
  simp only [kHashOf, hu, hv, Option.getD_some] at he
  rw [← toBytes_injective he] at hv
  exact keyedInput_injective seed (h _ _ u hu hv)

/-- **A root that commits under a seed to a matrix with a row off the code accepts every challenge
at which that row fails the test.** -/
theorem sAccepts_of_row {ℓ : Log} (hinj : AnswersInj (lookH ℓ)) {seed root : Digest} {z : E}
    {rows₀ : List (List K)}
    (h₀ : LeanDa.commitIn (kHashOf ℓ seed) (LeanDa.cellsOfRows rows₀) ⊆ kDom ℓ seed)
    (hR₀ : LeanDa.commitCellsWithHash (kHashOf ℓ seed) (LeanDa.cellsOfRows rows₀) = root.toBytes)
    {i₀ : ℕ} (hi₀ : i₀ < rows₀.length) (hcode : rowFn (rows₀.getD i₀ []) ∉ LeanDa.rsCode)
    (hz : LeanDa.innerProduct (LeanDa.dualCodewordAt z) (rowFn (rows₀.getD i₀ [])) ≠ 0) :
    SAccepts ℓ seed root z := by
  intro rows₁ h₁ hR₁ horth
  exfalso
  have hp := paddedCell_eq_of_commit (injOn_kHashOf hinj seed) h₀ h₁ (hR₀.trans hR₁.symm)
  have hrow := rowFn_eq_of_paddedCell hp hi₀
  by_cases h1 : i₀ < rows₁.length
  · simp only [h1, ↓reduceIte] at hrow
    refine hz ?_
    rw [hrow, List.getD_eq_getElem _ _ h1]
    exact horth _ (List.getElem_mem h1)
  · simp only [h1, ↓reduceIte] at hrow
    exact hcode (hrow ▸ LeanDa.rsCode.zero_mem)

/-! ## The seed call -/

theorem membershipSeedInput_seed {l s R l' s' R' : Digest}
    (h : membershipSeedInput l s R = membershipSeedInput l' s' R') : s = s' := by
  ext i hi
  have := congrArg (fun v : KeccakState ↦ v[i]'(by omega)) h
  simpa [membershipSeedInput, hi] using this

theorem membershipSeedInput_root {l s R l' s' R' : Digest}
    (h : membershipSeedInput l s R = membershipSeedInput l' s' R') : R = R' := by
  ext i hi
  have := congrArg (fun v : KeccakState ↦ v[i + 4]'(by omega)) h
  simpa [membershipSeedInput, show ¬ i + 4 < 4 by omega, show i + 4 < 8 by omega] using this

theorem membershipSeedInput_label {l s R l' s' R' : Digest}
    (h : membershipSeedInput l s R = membershipSeedInput l' s' R') : l = l' := by
  ext i hi
  have := congrArg (fun v : KeccakState ↦ v[i + 8]'(by omega)) h
  simpa [membershipSeedInput, show ¬ i + 8 < 4 by omega, show ¬ i + 8 < 8 by omega,
    show i + 8 < 12 by omega] using this

theorem capOf_duplexInput' (sp : Sponge) : capOf (duplexInput sp) = capOf sp.state := by
  rw [duplexInput_eq, capOf_duplexOf]

/-! ## A fresh hash answer -/

/-- **A fresh hash answer `u` at `x` that can spoil a good log**: one of the log's answers, a half
of a `64`-byte payload of a keyed input of the log or of `x`, or the label or the root of a seed
call among the log's permutation inputs. -/
def BadHS (ℓ : Log) (x : Bytes) (u : Digest) : Prop :=
  u ∈ hOuts ℓ ∨
    (∃ y ∈ x :: hIns ℓ, (y.drop 272).length = 64 ∧ u.toBytes ∈ LeanDa.chunks (y.drop 272)) ∨
    ∃ t ∈ fIns ℓ, ∃ label seed root, t = membershipSeedInput label seed root ∧
      (label = u ∨ root = u)

/-- **A fresh hash answer keeps a log good** unless it is bad (`BadHS`). -/
theorem sGood_append_inl {ℓ : Log} (hg : SGood ℓ) {x : Bytes} (hx : lookH ℓ x = none)
    {u : Digest} (hb : ¬ BadHS ℓ x u) : SGood (ℓ ++ [.inl (x, u)]) := by
  have hH := lookH_append_inl hx u
  have hF : ∀ s, lookF (ℓ ++ [.inl (x, u)]) s = lookF ℓ s := lookF_append_inl ℓ (x, u)
  refine ⟨fun y y' v hy hy' ↦ ?_, fun s s' v v' hs hs' ↦ ?_, fun seed R z hR ↦ ?_⟩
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
  obtain ⟨label, s₁, t, hl, hs₁, ht, rfl⟩ := sChal_eq_some hR
  rw [hF] at hs₁ ht
  rw [hH] at hl
  by_cases hxl : LeanDa.membershipLabel = x
  · simp only [hxl, ↓reduceIte, Option.some.injEq] at hl
    subst hl
    exact absurd (Or.inr (Or.inr ⟨_, mem_fIns_of_lookF hs₁, _, seed, R, rfl, Or.inl rfl⟩)) hb
  simp only [hxl, ↓reduceIte] at hl
  have hacc : SAccepts ℓ seed R (challengeOf t) := hg.2.2 seed R _ (by simp [sChal, hl, hs₁, ht])
  intro rows hsub hroot horth
  set f' := kHashOf (ℓ ++ [.inl (x, u)]) seed
  have hdom : ∀ b ∈ kDom (ℓ ++ [.inl (x, u)]) seed, keyedInput seed b = x ∨ b ∈ kDom ℓ seed :=
    fun b hb' ↦ by
      by_cases hbx : keyedInput seed b = x
      · exact Or.inl hbx
      · refine Or.inr ?_
        have : lookH (ℓ ++ [.inl (x, u)]) (keyedInput seed b) ≠ none := hb'
        exact (by simpa only [hH, hbx, ↓reduceIte] using this : lookH ℓ (keyedInput seed b) ≠ none)
  have hnot : ∀ a ∈ LeanDa.commitIn f' (LeanDa.cellsOfRows rows), keyedInput seed a ≠ x :=
    fun a hmem hax ↦ by
      have hfa : f' a = u.toBytes := by simp [f', kHashOf, hH, hax]
      rcases commitIn_parent64 f' _ a hmem with h | ⟨b, hbm, hb64, h⟩
      · rw [hfa, hroot] at h
        exact hb (Or.inr (Or.inr ⟨_, mem_fIns_of_lookF hs₁, label, seed, R, rfl,
          Or.inr (toBytes_injective h).symm⟩))
      · rw [hfa] at h
        rcases hdom b (hsub hbm) with hbx | hbd
        · refine hb (Or.inr (Or.inl ⟨x, List.mem_cons_self, ?_⟩))
          rw [← hbx, drop_keyedInput]
          exact ⟨hb64, h⟩
        · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hbd
          refine hb (Or.inr (Or.inl ⟨keyedInput seed b,
            List.mem_cons_of_mem _ (mem_hIns_of_lookH hv), ?_⟩))
          rw [drop_keyedInput]
          exact ⟨hb64, h⟩
  have hagree : ∀ a ∈ LeanDa.commitIn f' (LeanDa.cellsOfRows rows), f' a = kHashOf ℓ seed a :=
    fun a ham ↦ by simp [f', kHashOf, hH, hnot a ham]
  obtain ⟨hin, hcom⟩ := LeanDa.commitIn_congr f' (kHashOf ℓ seed) _ hagree
  refine hacc rows (fun b hbm ↦ ?_) (hcom.trans hroot) horth
  rw [hin] at hbm
  exact (hdom b (hsub hbm)).resolve_left (hnot b hbm)

/-- At most two digests are halves of a payload of `64` bytes. -/
theorem sum_halves_le (y : List UInt8) :
    ∑ u : Digest, ind ((y.drop 272).length = 64 ∧ u.toBytes ∈ LeanDa.chunks (y.drop 272)) ≤ 2 := by
  by_cases h64 : (y.drop 272).length = 64
  · have hc : (LeanDa.chunks (y.drop 272)).card ≤ 2 := by
      unfold LeanDa.chunks
      simp only [h64, true_or, ↓reduceIte]
      exact Finset.card_image_le.trans (by simp)
    rw [sum_ind_eq_card]
    have h : (Finset.univ.filter fun u : Digest ↦
        (y.drop 272).length = 64 ∧ u.toBytes ∈ LeanDa.chunks (y.drop 272)).card ≤
          (LeanDa.chunks (y.drop 272)).card :=
      Finset.card_le_card_of_injOn (fun u ↦ u.toBytes)
        (fun u hu ↦ (Finset.mem_filter.mp hu).2.2) (toBytes_injective.injOn)
    exact_mod_cast h.trans hc
  · calc ∑ u : Digest, ind ((y.drop 272).length = 64 ∧ u.toBytes ∈ LeanDa.chunks (y.drop 272))
        = ∑ _u : Digest, (0 : ℝ≥0∞) := Finset.sum_congr rfl fun u _ ↦ ind_of_not fun h ↦ h64 h.1
      _ ≤ 2 := by simp

/-- At most two digests are the label or the root of a seed call. -/
theorem sum_seedCall_le (t : KeccakState) :
    ∑ u : Digest, ind (∃ label seed root, t = membershipSeedInput label seed root ∧
      (label = u ∨ root = u)) ≤ 2 := by
  calc ∑ u : Digest, ind (∃ label seed root, t = membershipSeedInput label seed root ∧
        (label = u ∨ root = u))
      ≤ ∑ u : Digest, (ind (∃ label seed root, t = membershipSeedInput label seed root ∧
          label = u) + ind (∃ label seed root, t = membershipSeedInput label seed root ∧
          root = u)) := by
        refine Finset.sum_le_sum fun u _ ↦ (ind_mono fun ⟨l, s, R, ht, h⟩ ↦ ?_).trans
          (ind_or_le _ _)
        rcases h with h | h
        · exact Or.inl ⟨l, s, R, ht, h⟩
        · exact Or.inr ⟨l, s, R, ht, h⟩
    _ = _ := Finset.sum_add_distrib
    _ ≤ (1 : ℝ≥0∞) + 1 := add_le_add
        (sum_ind_le_one fun u u' ⟨l, s, R, ht, hu⟩ ⟨l', s', R', ht', hu'⟩ ↦
          hu.symm.trans ((membershipSeedInput_label (ht.symm.trans ht')).trans hu'))
        (sum_ind_le_one fun u u' ⟨l, s, R, ht, hu⟩ ⟨l', s', R', ht', hu'⟩ ↦
          hu.symm.trans ((membershipSeedInput_root (ht.symm.trans ht')).trans hu'))
    _ = 2 := by norm_num

/-- **The count of bad hash answers**: at most `3 |ℓ| + 2` digests. -/
theorem sum_badHS_le (ℓ : Log) (x : Bytes) :
    ∑ u, ind (BadHS ℓ x u) ≤ ((3 * ℓ.length + 2 : ℕ) : ℝ≥0∞) := by
  set T := fun (t : KeccakState) (u : Digest) ↦
    ind (∃ label seed root, t = membershipSeedInput label seed root ∧ (label = u ∨ root = u))
  set C := fun (y : List UInt8) (u : Digest) ↦
    ind ((y.drop 272).length = 64 ∧ u.toBytes ∈ LeanDa.chunks (y.drop 272))
  have hpt : ∀ u, ind (BadHS ℓ x u) ≤
      ((hOuts ℓ).map fun v ↦ ind (v = u)).sum + ((x :: hIns ℓ).map fun y ↦ C y u).sum +
        ((fIns ℓ).map fun t ↦ T t u).sum := by
    intro u
    refine (ind_or_le _ _).trans (add_le_add ?_ ?_) |>.trans_eq (add_assoc _ _ _).symm
    · exact (ind_mono fun h ↦ ⟨u, h, rfl⟩).trans (ind_exists_le _ _)
    refine (ind_or_le _ _).trans (add_le_add (ind_exists_le _ _) (ind_exists_le _ _))
  have hlen := length_leftOf_add_rightOf ℓ
  calc ∑ u, ind (BadHS ℓ x u)
      ≤ ∑ u, (((hOuts ℓ).map fun v ↦ ind (v = u)).sum + ((x :: hIns ℓ).map fun y ↦ C y u).sum +
          ((fIns ℓ).map fun t ↦ T t u).sum) := Finset.sum_le_sum fun u _ ↦ hpt u
    _ = ((hOuts ℓ).map fun v ↦ ∑ u, ind (v = u)).sum +
          ((x :: hIns ℓ).map fun y ↦ ∑ u, C y u).sum + ((fIns ℓ).map fun t ↦ ∑ u, T t u).sum := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_list_sum_comm, sum_list_sum_comm,
          sum_list_sum_comm]
    _ ≤ (hOuts ℓ).length * 1 + (x :: hIns ℓ).length * 2 + (fIns ℓ).length * 2 :=
        add_le_add (add_le_add
          (list_sum_le _ _ _ fun v _ ↦ sum_ind_le_one fun u u' hu hu' ↦ hu.symm.trans hu')
          (list_sum_le _ _ _ fun y _ ↦ sum_halves_le y))
          (list_sum_le _ _ _ fun t _ ↦ sum_seedCall_le t)
    _ ≤ _ := by
        simp only [hOuts, fIns, hIns, List.length_map, List.length_cons]
        have : (leftOf ℓ).length * 1 + ((leftOf ℓ).length + 1) * 2 + (rightOf ℓ).length * 2 ≤
            3 * ℓ.length + 2 := by omega
        exact_mod_cast this

/-! ## A fresh permutation answer -/

/-- **A fresh permutation answer keeps a log good** unless its capacity is bad (`BadF`) or it is the
squeeze after a root's seed call, at which some matrix under the root passes the test without
being codewords. -/
theorem sGood_append_inr {ℓ : Log} (hg : SGood ℓ) {s : KeccakState} (hs : lookF ℓ s = none)
    {u : KeccakState} (hb : ¬ BadF ℓ s u)
    (hacc : ∀ label seed root s₁, lookH ℓ LeanDa.membershipLabel = some label →
      lookF ℓ (membershipSeedInput label seed root) = some s₁ →
      duplexInput ⟨s₁, []⟩ = s → SAccepts ℓ seed root (challengeOf u)) :
    SGood (ℓ ++ [.inr (s, u)]) := by
  have hH : lookH (ℓ ++ [.inr (s, u)]) = lookH ℓ := funext (lookH_append_inr ℓ (s, u))
  have hF := lookF_append_inr hs u
  have hkh : ∀ seed, kHashOf (ℓ ++ [.inr (s, u)]) seed = kHashOf ℓ seed := fun seed ↦ by
    funext a
    simp only [kHashOf, hH]
  have hA : ∀ seed R z, SAccepts (ℓ ++ [.inr (s, u)]) seed R z ↔ SAccepts ℓ seed R z :=
    fun seed R z ↦ by
      unfold SAccepts kDom
      rw [hkh, hH]
  refine ⟨hH ▸ hg.1, fun y y' v v' hy hy' hc ↦ ?_, fun seed R z hR ↦ ?_⟩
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
  obtain ⟨label, s₁, t, hl, hs₁, ht, rfl⟩ := sChal_eq_some hR
  rw [hH] at hl
  rw [hF] at hs₁ ht
  by_cases hfs : membershipSeedInput label seed R = s
  · simp only [hfs, ↓reduceIte, Option.some.injEq] at hs₁
    subst hs₁
    exfalso
    by_cases hds : duplexInput ⟨u, []⟩ = s
    · refine hb (Or.inr (Or.inl ⟨s, List.mem_cons_self, ?_⟩))
      rw [← hds, capOf_duplexInput']
    · simp only [hds, ↓reduceIte] at ht
      refine hb (Or.inr (Or.inl ⟨_, List.mem_cons_of_mem _ (mem_fIns_of_lookF ht), ?_⟩))
      rw [capOf_duplexInput']
  simp only [hfs, ↓reduceIte] at hs₁
  by_cases hds : duplexInput ⟨s₁, []⟩ = s
  · simp only [hds, ↓reduceIte, Option.some.injEq] at ht
    subst ht
    exact hacc label seed R s₁ hl hs₁ hds
  · simp only [hds, ↓reduceIte] at ht
    exact hg.2.2 seed R _ (by simp [sChal, hl, hs₁, ht])

/-- The challenge of a uniform state falls into the accepting set of a row off the code with
probability at most `membershipError`. -/
theorem sum_challengeOf_accept_le {w : LeanDa.Row} (hw : w ∉ LeanDa.rsCode) :
    (∑ u : KeccakState,
        ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (challengeOf u)) w = 0)) /
      Fintype.card KeccakState ≤ membershipError := by
  have hc : ∀ inst : Fintype E, @Fintype.card E inst = 2 ^ 192 := fun inst ↦ by convert card_E
  rw [sum_challengeOf_div (fun c ↦ ind (LeanDa.innerProduct (LeanDa.dualCodewordAt c) w = 0))]
  unfold membershipError
  refine le_iSup₂_of_le w hw ?_
  simp only [hc]
  exact ENNReal.div_le_div_right (sum_ind_le_card _ (LeanDa.acceptSet w)
    fun _ hc ↦ by rw [LeanDa.mem_acceptSet]; exact hc) _

/-- **A fresh permutation answer spoils a good log** with probability at most
`(2 |ℓ| + 2) · 2^-256 + membershipError`. -/
theorem step_inr_le' {ℓ : Log} (hg : SGood ℓ) {s : KeccakState} (hs : lookF ℓ s = none) :
    (∑ u, ind (¬ SGood (ℓ ++ [.inr (s, u)]))) / Fintype.card KeccakState ≤
      ((2 * ℓ.length + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 256 + membershipError := by
  classical
  by_cases hex : ∃ label seed R s₁ rows₀ i₀, lookH ℓ LeanDa.membershipLabel = some label ∧
      lookF ℓ (membershipSeedInput label seed R) = some s₁ ∧ duplexInput ⟨s₁, []⟩ = s ∧
      LeanDa.commitIn (kHashOf ℓ seed) (LeanDa.cellsOfRows rows₀) ⊆ kDom ℓ seed ∧
      LeanDa.commitCellsWithHash (kHashOf ℓ seed) (LeanDa.cellsOfRows rows₀) = R.toBytes ∧
      i₀ < rows₀.length ∧ rowFn (rows₀.getD i₀ []) ∉ LeanDa.rsCode
  · obtain ⟨label, seed, R, s₁, rows₀, i₀, hl, hs₁, hds, h₀, hR₀, hi₀, hcode⟩ := hex
    set w := rowFn (rows₀.getD i₀ [])
    have hpt : ∀ u, ind (¬ SGood (ℓ ++ [.inr (s, u)])) ≤
        ind (BadF ℓ s u) +
          ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (challengeOf u)) w = 0) := by
      intro u
      refine (ind_mono fun hng ↦ ?_).trans (ind_or_le _ _)
      by_contra hno
      push Not at hno
      refine hng (sGood_append_inr hg hs hno.1 fun label' seed' R' s₁' hl' hs₁' hds' ↦ ?_)
      rw [hl] at hl'
      cases hl'
      have hc : capOf s₁' = capOf s₁ := by
        rw [← capOf_duplexInput' ⟨s₁', []⟩, ← capOf_duplexInput' ⟨s₁, []⟩, hds, hds']
      have he := hg.2.1 _ _ _ _ hs₁' hs₁ hc
      obtain rfl := membershipSeedInput_seed he
      obtain rfl := membershipSeedInput_root he
      exact sAccepts_of_row hg.1 h₀ hR₀ hi₀ hcode hno.2
    calc (∑ u, ind (¬ SGood (ℓ ++ [.inr (s, u)]))) / Fintype.card KeccakState
        ≤ (∑ u, (ind (BadF ℓ s u) +
            ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (challengeOf u)) w = 0))) /
            Fintype.card KeccakState := by gcongr with u; exact hpt u
      _ = (∑ u, ind (BadF ℓ s u)) / Fintype.card KeccakState +
            (∑ u, ind (LeanDa.innerProduct (LeanDa.dualCodewordAt (challengeOf u)) w = 0)) /
              Fintype.card KeccakState := by rw [Finset.sum_add_distrib, ENNReal.add_div]
      _ ≤ _ := add_le_add (sum_badF_div_le ℓ s) (sum_challengeOf_accept_le hcode)
  · have hpt : ∀ u, ind (¬ SGood (ℓ ++ [.inr (s, u)])) ≤ ind (BadF ℓ s u) := by
      intro u
      refine ind_mono fun hng ↦ ?_
      by_contra hno
      refine hng (sGood_append_inr hg hs hno fun label seed R s₁ hl hs₁ hds rows₁ h₁ hR₁ _ ↦ ?_)
      intro row hrow
      by_contra hcode
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
      exact hex ⟨label, seed, R, s₁, rows₁, i, hl, hs₁, hds, h₁, hR₁, hi,
        by rwa [List.getD_eq_getElem _ _ hi]⟩
    calc (∑ u, ind (¬ SGood (ℓ ++ [.inr (s, u)]))) / Fintype.card KeccakState
        ≤ (∑ u, ind (BadF ℓ s u)) / Fintype.card KeccakState := by gcongr with u; exact hpt u
      _ ≤ _ := (sum_badF_div_le ℓ s).trans le_self_add

/-! ## The bound -/

/-- The potential: `1` on a log that is not good. -/
noncomputable def sPot (ℓ : Log) : ℝ≥0∞ := ind (¬ SGood ℓ)

/-- **The potential's step**: below `N` entries, a fresh answer raises it by at most
`membershipError + 3N/2^256` in expectation. -/
theorem sPot_logStepBelow (N : ℕ) :
    LogStepBelow N sPot (membershipError + ((3 * N : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  refine ⟨fun ℓ x hl hx ↦ ?_, fun ℓ s hl hs ↦ ?_⟩
  · by_cases hg : SGood ℓ
    · have hx' : lookH ℓ x = none := (lookL_eq_none_iff ℓ x).mpr hx
      have hpt : ∀ u, sPot (ℓ ++ [.inl (x, u)]) ≤ ind (BadHS ℓ x u) := fun u ↦
        ind_mono fun hng ↦ by_contra fun hb ↦ hng (sGood_append_inl hg hx' hb)
      calc (∑ u, sPot (ℓ ++ [.inl (x, u)])) / Fintype.card Digest
          ≤ (∑ u, ind (BadHS ℓ x u)) / Fintype.card Digest := by gcongr with u; exact hpt u
        _ ≤ ((3 * ℓ.length + 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
            rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
            gcongr
            exact sum_badHS_le ℓ x
        _ ≤ ((3 * N : ℕ) : ℝ≥0∞) / 2 ^ 256 := by gcongr; omega
        _ ≤ sPot ℓ + (membershipError + ((3 * N : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
            le_add_self.trans le_add_self
    · rw [sPot, ind_of hg]
      exact (avg_le_of_le fun u ↦ ind_le_one _).trans le_self_add
  · by_cases hg : SGood ℓ
    · have hs' : lookF ℓ s = none := (lookR_eq_none_iff ℓ s).mpr hs
      refine (step_inr_le' hg hs').trans ?_
      rw [add_comm _ membershipError]
      refine le_add_left (add_le_add le_rfl ?_)
      rw [div_eq_mul_inv, ENNReal.inv_pow]
      gcongr
      omega
    · rw [sPot, ind_of hg]
      exact (avg_le_of_le fun u ↦ ind_le_one _).trans le_self_add

/-- **A run of at most `N` queries ends good** except with probability at most
`N · (membershipError + 3N/2^256)`. -/
theorem prob_not_sGood_le {α : Type} (X : OracleComp KeccakCalls α) (N : ℕ)
    (hX : IsTotalQueryBound X N) :
    Pr{let w ← (simulateQ loggedRO X).run []}[¬ SGood w.2] ≤
      N * (membershipError + ((3 * N : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have h := prEvent_run_loggedRO_le_of_freshStepBelow N (sPot_logStepBelow N) X N hX []
    (by simp) (fun _ ℓ ↦ ¬ SGood ℓ) (fun z _ hz ↦ by rw [sPot, ind_of hz])
  rwa [sPot, ind_of_not (not_not.mpr sGood_nil), zero_add] at h

/-! ## The game at a good log -/

/-- **At a good log the membership game is not won.** -/
theorem not_sGood_of_winsMembership {ℓ : Log} {G : SaltedGuest} {salt : Salt}
    {records : List MatrixRecord} (h : WinsMembershipWith (lookH ℓ) (lookF ℓ) G salt records) :
    ¬ SGood ℓ := by
  intro hg
  obtain ⟨seed, -, r, -, z, hz, ⟨-, -, -, hc, horth⟩, hn⟩ := h
  have hch : sChal ℓ seed r.root = some z := by
    simp only [membershipChallengeWith, Compile.squeeze, Compile.duplex, bind,
      Option.bind_eq_some_iff, pure, Option.some.injEq] at hz
    obtain ⟨label, hl, st, hst, q, ⟨sp, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩ := hz
    simp [sChal, hl, hst, ht]
  obtain ⟨hsub, hroot⟩ := commitCellsM_some (f := kHashOf ℓ seed)
    (fun a v hv ↦ by
      simp only [keyedHashWith, Option.map_eq_map, Option.map_eq_some_iff] at hv
      obtain ⟨d, hd, rfl⟩ := hv
      simp [kHashOf, hd]) _ hc
  refine hn (hg.2.2 seed r.root z hch r.matrix.rows (fun a ha ↦ ?_) hroot horth)
  have := hsub ha
  simp only [keyedHashWith, Set.mem_ofPred_eq, ne_eq, Option.map_eq_map,
    Option.map_eq_none_iff] at this
  exact this

end
end Recursion.Salted
