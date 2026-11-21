/-
  Recursion.Extractor.Interpolate

  The reference decoder, interpolation, recovers the message of a codeword from its values on
  `2^κ` distinct columns; the extractor's erasure decoder is equal to it, and a level's lanes are
  the messages of a codeword that agrees with the word on the agreeing columns.
-/

module

public import RecursionStatement.Extractor
public import Recursion.Doom.WhirList
public import Recursion.Decoder.Locator
public import Mathlib.LinearAlgebra.Lagrange
public import LeanVM.Protocol.Extraction.Novel

/-!
# The reference decoder

`interpolate κ T y`, the reference decoder, evaluates the Lagrange interpolant of the values `y v`
at the points `x_v`, `v ∈ T`, on the first `2^κ` points, and applies leanVM's inverse transform
`novelInv` limb by limb. For a codeword, the encoding `enc κ R g` of a message `g`, sampled on `2^κ`
distinct columns:

* limb by limb, the polynomial `Σ_u g(u)_l · X_⟨u⟩` over `K` has degree below `2^κ` and the values
  of the codeword's limb at the columns' points, so it is the Lagrange interpolant (Mathlib's
  `eq_interpolate_of_eval_eq`), whose value at any point is the extractor's formula
  (`lagrangeAt_limb_eq`);
* on the first `2^κ` points its values are the forward transform of the limb's coefficients, which
  `novelInv` inverts (`novelInv_eval`).

So **`interpolate_enc`**: the decoder returns `g`.

**A level's lanes** (`levelLanes_of_codeword`): the agreeing columns are distinct and below
`2^(κ+R)` (`agreeingColumns_nodup`, `mem_agreeingColumns`), so if an interleaved codeword agrees
with the committed word's lanes on them and there are at least `2^κ` of them, the extractor's
lanes at a level are the codeword's messages.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile
open Polynomial Finset

@[expose] public section

/-! ## The reference decoder -/

/-- **Lagrange interpolation** of the values `y v` at the points `x_v`, `v ∈ T`, evaluated at
`x`. -/
def lagrangeAt (T : List ℕ) (y : ℕ → E) (x : K) : E :=
  (T.map fun v ↦ y v * ofK ((T.filter (· ≠ v)).foldr
    (fun w acc ↦ (x - K.ofBits w) * (K.ofBits v - K.ofBits w)⁻¹ * acc) 1)).sum

/-- **The interpolating message**: the novel-basis coefficients, `2^κ` of them, of the polynomial of
degree below `|T|` with the values `y v` at the points `x_v`, `v ∈ T`: its values on the first `2^κ`
points through leanVM's inverse transform `novelInv`, limb by limb. -/
def interpolate (κ : ℕ) (T : List ℕ) (y : ℕ → E) : ℕ → E :=
  let limbs : Fin 3 → Array K := fun l ↦
    Extraction.novelInv κ (Array.ofFn fun j : Fin (2 ^ κ) ↦ (lagrangeAt T y (K.ofBits j)).limb l)
  fun j ↦ E.ofLimbs ((limbs 0).getD j 0) ((limbs 1).getD j 0) ((limbs 2).getD j 0)

/-! ## The limbs of the Lagrange formula -/

/-- The Lagrange weight of the column `v` among `T`, at the point `x`. -/
def lagrangeWeight (T : List ℕ) (v : ℕ) (x : K) : K :=
  (T.filter (· ≠ v)).foldr
    (fun w acc ↦ (x - K.ofBits w) * (K.ofBits v - K.ofBits w)⁻¹ * acc) 1

theorem limb_listSum (l : List E) (i : Fin 3) : l.sum.limb i = (l.map (·.limb i)).sum := by
  induction l with
  | nil => simp [limb_zero]
  | cons a l ih => rw [List.sum_cons, limb_add, ih, List.map_cons, List.sum_cons]

theorem limb_lagrangeAt (T : List ℕ) (y : ℕ → E) (x : K) (i : Fin 3) :
    (lagrangeAt T y x).limb i = (T.map fun v ↦ (y v).limb i * lagrangeWeight T v x).sum := by
  rw [lagrangeAt, limb_listSum, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ ↦ ?_
  simp only [Function.comp_apply, Doom.limb_mul_ofK, lagrangeWeight]

/-- The weight as a product over the other columns. -/
theorem lagrangeWeight_eq {T : List ℕ} (hT : T.Nodup) (v : ℕ) (x : K) :
    lagrangeWeight T v x = ∏ w ∈ T.toFinset.erase v, ((K.ofBits v - K.ofBits w)⁻¹ * (x - K.ofBits w)) := by
  have hf : (T.filter (· ≠ v)).Nodup := hT.filter _
  have hs : (T.filter (· ≠ v)).toFinset = T.toFinset.erase v := by
    ext w
    simp [and_comm]
  rw [← hs, List.prod_toFinset _ hf, lagrangeWeight]
  induction (T.filter (· ≠ v)) with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, List.map_cons, List.prod_cons, mul_comm (x - _)]

/-- **The extractor's Lagrange formula evaluates the interpolant** of a polynomial of degree below
`|T|` that takes the values `r v` at the columns' points. -/
theorem lagrange_eval {T : List ℕ} (hT : T.Nodup) (hlt : ∀ v ∈ T, v < 2 ^ 64) {f : K[X]}
    (hdeg : f.degree < T.length) {r : ℕ → K} (hr : ∀ v ∈ T, f.eval (K.ofBits v) = r v) (x : K) :
    f.eval x = (T.map fun v ↦ r v * lagrangeWeight T v x).sum := by
  have hinj : Set.InjOn (fun v ↦ K.ofBits v) (T.toFinset : Set ℕ) := fun a ha b hb hab ↦
    Extraction.Words.ofBits_injOn (hlt a (by simpa using ha)) (hlt b (by simpa using hb)) hab
  have hcard : (T.toFinset).card = T.length := List.toFinset_card_of_nodup hT
  rw [Lagrange.eq_interpolate_of_eval_eq (s := T.toFinset) (v := fun v ↦ K.ofBits v) (r := r)
    hinj (by rw [hcard]; exact hdeg) (fun v hv ↦ hr v (by simpa using hv))]
  rw [← List.sum_toFinset _ hT]
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
    Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [lagrangeWeight_eq hT]

/-! ## The decoder -/

/-- Limb `l` of a message, as a polynomial in the novel basis. -/
noncomputable def limbPoly {κ : ℕ} (g : (Fin κ → Bool) → E) (l : Fin 3) : K[X] :=
  ∑ u, C ((g u).limb l) * novel (bitsToNat u)

theorem degree_limbPoly {κ : ℕ} (hκ : κ ≤ 64) (g : (Fin κ → Bool) → E) (l : Fin 3) :
    (limbPoly g l).degree < ((2 ^ κ : ℕ) : WithBot ℕ) := by
  rw [← mem_degreeLT, limbPoly]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  have hu : bitsToNat u < 2 ^ 64 :=
    lt_of_lt_of_le (bitsToNat_lt u) (Nat.pow_le_pow_right (by norm_num) hκ)
  rw [mem_degreeLT, degree_eq_natDegree (novel_ne_zero _), natDegree_novel hu]
  exact_mod_cast bitsToNat_lt u

theorem eval_limbPoly {κ : ℕ} (g : (Fin κ → Bool) → E) (l : Fin 3) (x : K) :
    (limbPoly g l).eval x = ∑ u, (g u).limb l * novelAt (bitsToNat u) x := by
  simp only [limbPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    eval_novel]

/-- The coefficients of limb `l` of a message, indexed by the integers. -/
noncomputable def limbCoeff {κ : ℕ} (g : (Fin κ → Bool) → E) (l : Fin 3) (j : ℕ) : K :=
  if h : j < 2 ^ κ then (g ((bitsEquiv κ).symm ⟨j, h⟩)).limb l else 0

theorem limbCoeff_bitsToNat {κ : ℕ} (g : (Fin κ → Bool) → E) (l : Fin 3) (u : Fin κ → Bool) :
    limbCoeff g l (bitsToNat u) = (g u).limb l := by
  have hu : (bitsEquiv κ).symm ⟨bitsToNat u, bitsToNat_lt u⟩ = u := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (bitsEquiv_val u).symm
  simp only [limbCoeff, bitsToNat_lt u, ↓reduceDIte, hu]

theorem sum_limbCoeff {κ : ℕ} (g : (Fin κ → Bool) → E) (l : Fin 3) (x : K) :
    ∑ j ∈ Finset.range (2 ^ κ), limbCoeff g l j * Extraction.novelBasis j x =
      ∑ u, (g u).limb l * novelAt (bitsToNat u) x := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ limbCoeff g l j * Extraction.novelBasis j x),
    ← (bitsEquiv κ).sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [bitsEquiv_val, limbCoeff_bitsToNat]
  rfl

/-- **The reference decoder recovers a codeword's message** from its values on `2^κ` distinct
columns below `2^(κ+R)`. -/
theorem interpolate_enc {κ R : ℕ} (hκR : κ + R ≤ 64) {T : List ℕ} (hT : T.Nodup)
    (hlen : T.length = 2 ^ κ) (hlt : ∀ v ∈ T, v < 2 ^ (κ + R)) (g : (Fin κ → Bool) → E)
    {y : ℕ → E} (hy : ∀ v (hv : v ∈ T), y v = enc κ R g ⟨v, hlt v hv⟩) (u : Fin κ → Bool) :
    interpolate κ T y (bitsToNat u) = g u := by
  have hκ : κ ≤ 64 := by omega
  have h64 : ∀ v ∈ T, v < 2 ^ 64 := fun v hv ↦
    lt_of_lt_of_le (hlt v hv) (Nat.pow_le_pow_right (by norm_num) hκR)
  have hlimb : ∀ (l : Fin 3) (j : ℕ),
      (lagrangeAt T y (K.ofBits j)).limb l = (limbPoly g l).eval (K.ofBits j) := by
    intro l j
    rw [limb_lagrangeAt, lagrange_eval hT h64 (f := limbPoly g l)
      (by rw [hlen]; exact degree_limbPoly hκ g l) (r := fun v ↦ (y v).limb l)]
    intro v hv
    rw [hy v hv, limb_enc, eval_limbPoly]
    rfl
  have harr : ∀ l : Fin 3, Extraction.novelInv κ
      (Array.ofFn fun j : Fin (2 ^ κ) ↦ (lagrangeAt T y (K.ofBits j)).limb l) =
      Array.ofFn fun j : Fin (2 ^ κ) ↦ limbCoeff g l j := by
    intro l
    refine Extraction.NovelProofs.novelInv_eval hκ (limbCoeff g l) _ (Array.size_ofFn) fun v hv ↦ ?_
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [hv, ↓reduceDIte, Option.getD_some, hlimb, eval_limbPoly, sum_limbCoeff]
  have hu := bitsToNat_lt u
  simp only [interpolate, harr, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hu,
    ↓reduceDIte, Option.getD_some, limbCoeff_bitsToNat, ofLimbs_limb]

/-! ## A level's lanes -/

theorem mem_agreeingColumns {i κ R : ℕ} {cs : List (ℕ × ℕ × Word)} {lf : List E} {G : ℕ → E}
    {v : ℕ} : v ∈ agreeingColumns i κ R cs lf G ↔ ∃ h : v < 2 ^ (κ + R),
      ⟨v, h⟩ ∈ listedO i cs (2 ^ (κ + R)) ∧
        foldsN lf (laneO i cs (2 ^ (κ + R))) 0 ⟨v, h⟩ =
          enc κ R (fun u ↦ G (bitsToNat u)) ⟨v, h⟩ := by
  unfold agreeingColumns
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨w, hw⟩
    split at hw
    · rename_i hc
      obtain rfl := Option.some.inj hw
      exact ⟨w.isLt, hc⟩
    · cases hw
  · rintro ⟨h, hc⟩
    exact ⟨⟨v, h⟩, by simp [hc]⟩

theorem agreeingColumns_nodup (i κ R : ℕ) (cs : List (ℕ × ℕ × Word)) (lf : List E)
    (G : ℕ → E) : (agreeingColumns i κ R cs lf G).Nodup := by
  unfold agreeingColumns
  refine (List.nodup_finRange _).filterMap fun a a' b ha ha' ↦ ?_
  rw [Option.mem_def] at ha ha'
  split at ha
  · split at ha'
    · exact Fin.ext ((Option.some.inj ha).trans (Option.some.inj ha').symm)
    · cases ha'
  · cases ha

/-- **A level's lanes are the messages of an interleaved codeword** that agrees with the committed
word on the agreeing columns, when there are at least `2^κ` of them. -/
theorem levelLanes_of_codeword {i κ R ℓ : ℕ} (hκR : κ + R < 64) {cs : List (ℕ × ℕ × Word)}
    {lf : List E} {G : ℕ → E} (g : (Fin ℓ → Bool) → (Fin κ → Bool) → E)
    (hlanes : ∀ (u : Fin ℓ → Bool) (v : ℕ) (hv : v ∈ agreeingColumns i κ R cs lf G),
      (lanesOf i (wordOf cs i v)).getD (bitsToNat u) 0 =
        enc κ R (g u) ⟨v, (mem_agreeingColumns.1 hv).1⟩)
    (hS : 2 ^ κ ≤ (agreeingColumns i κ R cs lf G).length) :
    ∃ lanes, levelLanes i κ R cs lf G = some lanes ∧
      ∀ u x, lanes (bitsToNat u) (bitsToNat x) = g u x := by
  set S := agreeingColumns i κ R cs lf G with hSdef
  refine ⟨fun u ↦ Decoder.erasureDecode κ R S fun v ↦ (lanesOf i (wordOf cs i v)).getD u 0,
    by simp only [levelLanes, ← hSdef, hS, ↓reduceIte]; rfl, fun u x ↦ ?_⟩
  exact Decoder.erasureDecode_enc hκR (agreeingColumns_nodup i κ R cs lf G)
    (fun v hv ↦ (mem_agreeingColumns.1 hv).1) hS (g u) (fun v hv ↦ hlanes u v hv) x

/-! ## The erasure decoder is the reference decoder -/

theorem degree_lagrange {T : List ℕ} (hT : T.Nodup) (hlt : ∀ v ∈ T, v < 2 ^ 64) (r : ℕ → K) :
    (Lagrange.interpolate T.toFinset (fun v ↦ K.ofBits v) r).degree < T.length := by
  have hinj : Set.InjOn (fun v ↦ K.ofBits v) (T.toFinset : Set ℕ) := fun a ha b hb hab ↦
    Extraction.Words.ofBits_injOn (hlt a (by simpa using ha)) (hlt b (by simpa using hb)) hab
  rw [← List.toFinset_card_of_nodup hT]
  exact Lagrange.degree_interpolate_lt _ hinj

/-- **The erasure decoder is the reference decoder**: on `2^κ` distinct columns below `2^(κ+R)`, at
any values, the decoder with the columns' locator returns the interpolating message. -/
theorem decode_eq_interpolate {κ R : ℕ} (hκR : κ + R < 64) {T : List ℕ}
    (hT : Decoder.Columns κ R T) (y : ℕ → E) :
    Decoder.decode κ R (Decoder.locator κ R T) y = interpolate κ T y := by
  have hκ : κ ≤ 64 := by omega
  have h64 : ∀ v ∈ T, v < 2 ^ 64 := fun v hv ↦ Decoder.lt_two_pow_64 (by omega) (hT.lt v hv)
  have hinj : Set.InjOn (fun v ↦ K.ofBits v) (T.toFinset : Set ℕ) := fun a ha b hb hab ↦
    Extraction.Words.ofBits_injOn (h64 a (by simpa using ha)) (h64 b (by simpa using hb)) hab
  -- limb `l` of the interpolant, and its novel-basis coefficients
  let f : Fin 3 → K[X] := fun l ↦
    Lagrange.interpolate T.toFinset (fun v ↦ K.ofBits v) fun v ↦ (y v).limb l
  let c : Fin 3 → Array K := fun l ↦
    Extraction.novelInv κ (Array.ofFn fun j : Fin (2 ^ κ) ↦ (lagrangeAt T y (K.ofBits j)).limb l)
  have hf : ∀ l x, (f l).eval x = (lagrangeAt T y x).limb l := by
    intro l x
    rw [limb_lagrangeAt]
    exact lagrange_eval hT.nodup h64 (degree_lagrange hT.nodup h64 _)
      (fun v hv ↦ Lagrange.eval_interpolate_at_node _ hinj (by simpa using hv)) x
  have hfwd : ∀ l, ∀ p < 2 ^ κ, ∑ j ∈ Finset.range (2 ^ κ), (c l).getD j 0 *
      Extraction.novelBasis j (K.ofBits p) = (f l).eval (K.ofBits p) := by
    intro l p hp
    have hsz : (Array.ofFn fun j : Fin (2 ^ κ) ↦ (lagrangeAt T y (K.ofBits j)).limb l).size =
        2 ^ κ := Array.size_ofFn
    have h := congrArg (fun a : Array K ↦ a.getD p 0)
      (Extraction.NovelProofs.novelFwd_novelInv _ hsz)
    rw [Extraction.NovelProofs.novelFwd_getD hκ _ (by rwa [Nat.add_zero])] at h
    rw [h, Extraction.NovelProofs.getD_ofFn _ hp, hf]
  have hpoly : ∀ l, Decoder.msgPolyK (2 ^ κ) (fun j ↦ (c l).getD j 0) = f l := by
    intro l
    have hinjU : Set.InjOn (fun v ↦ K.ofBits v) (Finset.range (2 ^ κ) : Set ℕ) := fun a ha b hb hab ↦
      Extraction.Words.ofBits_injOn
        (show a < 2 ^ 64 from Decoder.lt_two_pow_64 hκ (by simpa using ha))
        (show b < 2 ^ 64 from Decoder.lt_two_pow_64 hκ (by simpa using hb)) hab
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq _ hinjU ?_ ?_ fun p hp ↦ ?_
    · rw [Finset.card_range]
      exact Decoder.degree_msgPolyK (Decoder.two_pow_le_two_pow_64 hκ) _
    · rw [Finset.card_range, ← hT.length]
      exact degree_lagrange hT.nodup h64 _
    · rw [Decoder.eval_msgPolyK, hfwd l p (Finset.mem_range.1 hp)]
  have hy : ∀ v ∈ T, ∀ l, (y v).limb l =
      ∑ j ∈ Finset.range (2 ^ κ), (c l).getD j 0 * Extraction.novelBasis j (K.ofBits v) := by
    intro v hv l
    rw [← Decoder.eval_msgPolyK, hpoly l]
    exact (Lagrange.eval_interpolate_at_node (fun v ↦ (y v).limb l) hinj (by simpa using hv)).symm
  funext j
  rw [Decoder.decode_eq hκR hT (Decoder.locatorSpec_locator hκR hT) (fun l j ↦ (c l).getD j 0) y hy]
  split_ifs with hj
  · rfl
  · have hsz : ∀ l, (c l).size ≤ j := fun l ↦ by
      rw [Extraction.NovelProofs.size_novelInv _ Array.size_ofFn]
      omega
    show 0 = E.ofLimbs ((c 0).getD j 0) ((c 1).getD j 0) ((c 2).getD j 0)
    rw [Decoder.getD_size_le (hsz 0), Decoder.getD_size_le (hsz 1), Decoder.getD_size_le (hsz 2)]
    exact E.ext fun i ↦ by fin_cases i <;> simp [limb_zero]

end
end Recursion
