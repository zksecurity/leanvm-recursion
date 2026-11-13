/-
  Recursion.Doom.WhirList

  The list decoder finds every close codeword, and the decoded violation is WHIR's.
-/

module

public import RecursionStatement.Doom.WhirList
public import LeanVM.Protocol.Extraction.Prune

/-!
# The WHIR lists, decoded

* `two_pow_mul_lt_thr_sq`, `thr_le_n`: a level's threshold is past the Guruswami–Sudan bound,
  `(2^κ − 1)·2^(κ+R) < thr²`, and at most the block length. These are the conditions of leanVM's
  lane decoder (`mem_gsLaneAt`).
* `mem_decodeMsgs`: **every message whose encoding agrees with the oracle on at least `A` common
  listed positions is decoded**, past the Guruswami–Sudan bound. Its lanes agree with the oracle's
  lanes on those positions, so each is in its lane's list (`mem_gsLaneAt`) and together they survive
  the pruning (`prefix_mem_pruneUpTo'`, leanVM's `prefix_mem_pruneUpTo` for any number of lanes).
* `mem_iListOn_iff`: a member of a level's list is the encoding of a close message (through
  leanVM's `range_enc` and `decode_enc`), so **`violB_iff`**: `violB` is `Viol`.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir LeanVM.Extraction LeanVM.Extraction.PruneProofs
open LeanVM.Extraction.LaneProofs LeanVM.Extraction.NovelProofs

@[expose] public section

/-! ## The threshold -/

/-- **A level's threshold is past the Guruswami–Sudan bound**: `(2^κ − 1)·2^(κ+R) < thr²`. -/
theorem two_pow_mul_lt_thr_sq (P : LevelCode) : (2 ^ P.κ - 1) * 2 ^ (P.κ + P.R) < P.thr * P.thr := by
  have hn : (0 : ℝ) < P.n := by exact_mod_cast Nat.two_pow_pos _
  have hD0 : (0 : ℝ) ≤ P.D := Nat.cast_nonneg _
  have hs : √(ReedSolomon.HiddenDerivative.johnsonRhoMinus P.n P.D) * P.n = √(P.D * P.n) := by
    rw [show (P.D : ℝ) * P.n = (P.D / P.n) * (P.n * P.n) by field_simp,
      Real.sqrt_mul (div_nonneg hD0 hn.le), Real.sqrt_mul_self hn.le,
      ReedSolomon.HiddenDerivative.johnsonRhoMinus]
  have hthr : √(P.D * P.n) < (P.thr : ℝ) := by
    refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
    rw [ReedSolomon.HiddenDerivative.johnsonAgreement, add_mul, hs]
    have := mul_pos P.hη hn
    linarith
  have hsq : (P.D : ℝ) * P.n < (P.thr : ℝ) * P.thr := by
    have h0 : 0 ≤ √(P.D * P.n) := Real.sqrt_nonneg _
    have := mul_self_lt_mul_self h0 hthr
    rwa [Real.mul_self_sqrt (mul_nonneg hD0 hn.le)] at this
  exact_mod_cast hsq

/-- A level's threshold is at most its block length. -/
theorem thr_le_n (P : LevelCode) : P.thr ≤ 2 ^ (P.κ + P.R) := by
  have hn : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  refine Nat.ceil_le.2 ?_
  have := mul_le_mul_of_nonneg_right P.hagr hn
  rwa [one_mul] at this

/-! ## Limbs -/

/-- Limb `i` of a product by an element of `K` is the limb times it. -/
theorem limb_mul_ofK (x : E) (a : K) (i : Fin 3) : (x * ofK a).limb i = x.limb i * a := by
  rw [show x * ofK a = a • x by rw [Algebra.smul_def, mul_comm]; rfl]
  rw [mul_comm]
  exact CompPoly.Extension.Ext.coeff_smul a x i

/-- Limb `i` of a sum is the sum of the limbs. -/
theorem limb_sum {ι : Type*} (s : Finset ι) (f : ι → E) (i : Fin 3) :
    (∑ k ∈ s, f k).limb i = ∑ k ∈ s, (f k).limb i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [limb_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, limb_add, ih]

theorem natBits_bitsToNat {κ : ℕ} (u : Fin κ → Bool) : natBits κ (bitsToNat u) = u :=
  funext fun i ↦ testBit_bitsToNat u i

theorem bitsToNat_natBits {κ j : ℕ} (hj : j < 2 ^ κ) : bitsToNat (natBits κ j) = j :=
  bitsToNat_testBit hj

/-- **A limb of the encoding over `K`**: limb `l` of `enc κ R g` at column `v` is the novel-basis
sum of the limbs `l` of `g`. -/
theorem limb_enc (κ R : ℕ) (g : (Fin κ → Bool) → E) {v : ℕ} (hv : v < 2 ^ (κ + R)) (l : Fin 3) :
    (enc κ R g ⟨v, hv⟩).limb l =
      ∑ j ∈ Finset.range (2 ^ κ), (g (natBits κ j)).limb l * novelBasis j (K.ofBits v) := by
  show (∑ u, g u * ofK (novelAt (bitsToNat u) (K.ofBits v))).limb l = _
  rw [limb_sum]
  simp only [limb_mul_ofK]
  rw [← (bitsEquiv κ).symm.sum_comp, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : (bitsEquiv κ).symm j = natBits κ j := funext fun i ↦ bitsEquiv_symm_apply j i
  rw [hs, bitsToNat_natBits j.isLt]
  rfl

/-! ## Completeness of the decoder -/

/-- Lane `j` of a message: the limbs `j mod 3` of row `⌊j / 3⌋`, as novel-basis coefficients. -/
def laneArr (m κ : ℕ) (g : (Fin m → Bool) → (Fin κ → Bool) → E) (j : ℕ) : Array K :=
  Array.ofFn fun i : Fin (2 ^ κ) ↦ (g (natBits m (j / 3)) (natBits κ i)).limb
    ⟨j % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The lanes of a message. -/
def lanesOfMsg (m κ : ℕ) (g : (Fin m → Bool) → (Fin κ → Bool) → E) : List (Array K) :=
  (List.range (3 * 2 ^ m)).map (laneArr m κ g)

theorem getD_lanesOfMsg {m κ : ℕ} (g : (Fin m → Bool) → (Fin κ → Bool) → E) {j : ℕ}
    (hj : j < 3 * 2 ^ m) : (lanesOfMsg m κ g).getD j #[] = laneArr m κ g j := by
  simp [lanesOfMsg, List.getD_eq_getElem?_getD, List.getElem?_range hj]

theorem laneSymbol_limbWord {m : ℕ} (O : (Fin m → Bool) → ℕ → E) {j : ℕ} (hj : j < 3 * 2 ^ m)
    (v : ℕ) : laneSymbol (limbWord m O) j v = limbLane m O j v := by
  simp [laneSymbol, limbWord, List.getD_eq_getElem?_getD, List.getElem?_range hj]

/-- A lane's coefficient is a limb of the message. -/
theorem getD_lanesOfMsg_limb {m κ : ℕ} (g : (Fin m → Bool) → (Fin κ → Bool) → E)
    (u : Fin m → Bool) (x : Fin κ → Bool) (l : Fin 3) :
    ((lanesOfMsg m κ g).getD (3 * bitsToNat u + l) #[]).getD (bitsToNat x) 0 = (g u x).limb l := by
  have hu := bitsToNat_lt u
  have hx := bitsToNat_lt x
  have hl := l.isLt
  rw [getD_lanesOfMsg g (by omega), laneArr, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  have h1 : (3 * bitsToNat u + l) / 3 = bitsToNat u := by omega
  have h2 : (3 * bitsToNat u + ↑l) % 3 = l := by omega
  simp only [hx, dite_true, Option.getD_some, h1, h2, natBits_bitsToNat]

/-- **The messages read back from their lanes.** -/
theorem msgOfLanes_lanesOfMsg {m κ : ℕ} (g : (Fin m → Bool) → (Fin κ → Bool) → E) :
    msgOfLanes m κ (lanesOfMsg m κ g) = g := by
  funext u x
  refine E.ext fun l ↦ ?_
  have h0 := getD_lanesOfMsg_limb g u x 0
  have h1 := getD_lanesOfMsg_limb g u x 1
  have h2 := getD_lanesOfMsg_limb g u x 2
  simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  fin_cases l <;> simp only [msgOfLanes, limb_ofLimbs] <;> first | exact h0 | exact h1 | exact h2

/-- The encodings of a message's lanes are the limbs of its rows' encodings. -/
theorem novelFwd_laneArr {m κ R : ℕ} (hκ : κ ≤ 64) (g : (Fin m → Bool) → (Fin κ → Bool) → E)
    (j : ℕ) {v : ℕ} (hv : v < 2 ^ (κ + R)) :
    (novelFwd κ R (laneArr m κ g j)).getD v 0 =
      (enc κ R (g (natBits m (j / 3))) ⟨v, hv⟩).limb ⟨j % 3, Nat.mod_lt _ (by norm_num)⟩ := by
  rw [novelFwd_getD hκ _ hv, limb_enc κ R _ hv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [laneArr, Array.getD_eq_getD_getElem?, Finset.mem_range.1 hi]

/-- **A good prefix survives**, for any number `N` of lanes (leanVM's `prefix_mem_pruneUpTo` at
`N = 64`). -/
theorem prefix_mem_pruneUpTo' {κ R A N : ℕ} {W : ℕ → List K} {cs : List (Array K)}
    (hlen : cs.length = N) (hlist : ∀ u < N, cs.getD u #[] ∈ laneListAt κ R A W u)
    (hA : A ≤ (commonCols κ R W cs N).length) {U : ℕ} (hU : U ≤ N) :
    (cs.take U, commonCols κ R W cs U) ∈ pruneUpTo κ R A W U := by
  induction U with
  | zero => rw [pruneUpTo_zero, commonCols_zero]; simp
  | succ U ih =>
    rw [pruneUpTo_succ, mem_pruneStep]
    refine ⟨_, ih (by omega), (cs.getD U #[], novelFwd κ R (cs.getD U #[])), ?_, ?_, ?_⟩
    · rw [laneEncodedAt, List.mem_map]
      exact ⟨_, hlist U (by omega), rfl⟩
    · rw [← commonCols_succ]
      exact hA.trans (commonCols_sublist κ R W cs (by omega)).length_le
    · rw [← commonCols_succ, List.take_add_one]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show U < cs.length by omega)]

/-- **The decoder finds every close message**: past the Guruswami–Sudan bound, a message whose
encoding agrees with the oracle on at least `A` common positions of `Λ` is decoded. -/
theorem mem_decodeMsgs {κ R A m : ℕ} (hκ : 1 ≤ κ) (hn : κ + R ≤ 64) (hA : A ≤ 2 ^ (κ + R))
    (hcap : (2 ^ κ - 1) * 2 ^ (κ + R) < A * A) (Λ : Finset (Fin (2 ^ (κ + R))))
    (O : (Fin m → Bool) → Fin (2 ^ (κ + R)) → E) (g : (Fin m → Bool) → (Fin κ → Bool) → E)
    (hg : A ≤ (Λ ∩ agreeSet O fun u ↦ enc κ R (g u)).card) :
    g ∈ decodeMsgs κ R A m (natOracle O) := by
  set W := limbWord m (natOracle O)
  set cs := lanesOfMsg m κ g
  set S := (Λ ∩ agreeSet O fun u ↦ enc κ R (g u)).image Fin.val
  have hκ64 : κ ≤ 64 := by omega
  have hcard : A ≤ S.card := by rwa [Finset.card_image_of_injective _ Fin.val_injective]
  -- At a column of `S`, every lane of `g` agrees with the oracle's lane.
  have hagree : ∀ v ∈ S, ∀ j < 3 * 2 ^ m,
      (novelFwd κ R (cs.getD j #[])).getD v 0 = laneSymbol W j v := by
    intro v hv j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rw [getD_lanesOfMsg g hj, novelFwd_laneArr hκ64 g j x.isLt, laneSymbol_limbWord _ hj,
      limbLane, natOracle]
    simp only [x.isLt, ↓reduceDIte]
    have hxa := (Finset.mem_inter.1 hx).2
    simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxa
    rw [hxa]
  -- Each lane is in its lane's list.
  have hlist : ∀ j < 3 * 2 ^ m, cs.getD j #[] ∈ laneListAt κ R A W j := by
    intro j hj
    set c : ℕ → K := fun i ↦ (cs.getD j #[]).getD i 0
    have hdeg := degree_novelSum_lt hκ64 c
    have hag : A ≤ ((Finset.range (2 ^ (κ + R))).filter fun v ↦
        (∑ i ∈ Finset.range (2 ^ κ), Polynomial.C (c i) * novelPoly i).eval (K.ofBits v) =
          laneSymbol W j v).card := by
      refine hcard.trans (Finset.card_le_card fun v hv ↦ ?_)
      have hvn : v < 2 ^ (κ + R) := by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
        exact x.isLt
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hvn, ?_⟩
      rw [← hagree v hv j hj, novelFwd_getD hκ64 _ hvn, Polynomial.eval_finsetSum]
      simp [eval_novelPoly, c]
    obtain ⟨cp, hcp, hcpq⟩ := mem_gsLaneAt hκ hn hA hcap W j hdeg hag
    rw [laneListAt, List.mem_mergeSort, List.mem_dedup, List.mem_map]
    refine ⟨cp, hcp, ?_⟩
    rw [toNovel_of_toPoly hκ64 cp c hcpq]
    have hsize : (cs.getD j #[]).size = 2 ^ κ := by
      rw [getD_lanesOfMsg g hj, laneArr, Array.size_ofFn]
    apply Array.ext (by rw [Array.size_ofFn, hsize])
    intro i _ hi2
    rw [Array.getElem_ofFn]
    show (cs.getD j #[]).getD i 0 = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2]
    rfl
  -- The common columns hold `S`.
  have hcols : A ≤ (commonCols κ R W cs (3 * 2 ^ m)).length := by
    rw [← List.toFinset_card_of_nodup (nodup_commonCols ..)]
    refine hcard.trans (Finset.card_le_card fun v hv ↦ ?_)
    have hvn : v < 2 ^ (κ + R) := by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
      exact x.isLt
    simp only [List.mem_toFinset, commonCols, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hvn, fun j hj ↦ hagree v hv j hj⟩
  have hmem := prefix_mem_pruneUpTo' (by simp [cs, lanesOfMsg]) hlist hcols le_rfl
  rw [List.take_of_length_le (by simp [cs, lanesOfMsg])] at hmem
  rw [decodeMsgs, List.mem_map]
  exact ⟨_, hmem, msgOfLanes_lanesOfMsg g⟩

/-! ## The violation -/

/-- Closeness on `Λ` is agreement on at least `A` coordinates of `Λ`. -/
theorem isCloseOn_iff {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] (A : ℕ)
    (Λ : Finset ι) (O U : ρ → ι → E) : IsCloseOn A Λ O U ↔ A ≤ (Λ ∩ agreeSet O U).card := by
  constructor
  · rintro ⟨S, hSΛ, hS, hag⟩
    exact hS.trans (Finset.card_le_card fun x hx ↦ Finset.mem_inter.mpr
      ⟨hSΛ hx, (agreeOn_iff_subset_agreeSet O U S).mp hag hx⟩)
  · intro h
    exact ⟨Λ ∩ agreeSet O U, Finset.inter_subset_left, h,
      (agreeOn_iff_subset_agreeSet O U _).mpr Finset.inter_subset_right⟩

/-- **A member of a level's list on `Λ` is the encoding of a close message.** -/
theorem mem_iListOn_iff (P : LevelCode) {m : ℕ} (Λ : Finset (Fin P.n))
    (O V : (Fin m → Bool) → Fin P.n → E) :
    V ∈ iListOn P.code P.thr Λ O ↔ ∃ g : (Fin m → Bool) → (Fin P.κ → Bool) → E,
      V = (fun u ↦ enc P.κ P.R (g u)) ∧ P.thr ≤ (Λ ∩ agreeSet O V).card := by
  classical
  rw [mem_iListOn, isCloseOn_iff]
  constructor
  · rintro ⟨hcw, hcl⟩
    have hex : ∀ u, ∃ g, enc P.κ P.R g = V u := fun u ↦ by
      have : V u ∈ ReedSolomon.code (domain P.κ P.R P.h64) (2 ^ P.κ) := hcw u
      rw [← range_enc P.h64] at this
      exact this
    refine ⟨fun u ↦ (hex u).choose, funext fun u ↦ (hex u).choose_spec.symm, hcl⟩
  · rintro ⟨g, rfl, hcl⟩
    refine ⟨fun u ↦ ?_, hcl⟩
    show _ ∈ ReedSolomon.code (domain P.κ P.R P.h64) (2 ^ P.κ)
    rw [← range_enc P.h64]
    exact LinearMap.mem_range_self _ _

/-- At a level's code, every close message is decoded. -/
theorem mem_decodeMsgs_level (P : LevelCode) {m : ℕ} (Λ : Finset (Fin P.n))
    (O : (Fin m → Bool) → Fin P.n → E) (g : (Fin m → Bool) → (Fin P.κ → Bool) → E)
    (hg : P.thr ≤ (Λ ∩ agreeSet O fun u ↦ enc P.κ P.R (g u)).card) :
    g ∈ decodeMsgs P.κ P.R P.thr m (natOracle O) :=
  mem_decodeMsgs P.hκ P.h64 (thr_le_n P) (two_pow_mul_lt_thr_sq P) Λ O g hg

/-- **`Viol`, decided.** -/
theorem violB_iff (P : LevelCode) {m : ℕ} (Λ : Finset (Fin P.n))
    (O : (Fin m → Bool) → Fin P.n → E) (Φ : List E → E) (σ : E) :
    violB P.κ P.R P.thr Λ O Φ σ = true ↔ Viol P Λ O Φ σ := by
  simp only [violB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', closeB,
    decide_eq_false_iff_not, Viol]
  constructor
  · intro H V hV
    obtain ⟨g, rfl, hcl⟩ := (mem_iListOn_iff P Λ O V).1 hV
    rw [decode_enc]
    rcases H g (mem_decodeMsgs_level P Λ O g hcl) with h | h
    · exact absurd hcl h
    · exact of_decide_eq_true h
  · intro H g _
    by_cases hc : P.thr ≤ (Λ ∩ agreeSet O fun u ↦ enc P.κ P.R (g u)).card
    · refine .inr (decide_eq_true ?_)
      have := H _ ((mem_iListOn_iff P Λ O _).2 ⟨g, rfl, hc⟩)
      rwa [decode_enc] at this
    · exact .inl hc

end
end Recursion.Doom
