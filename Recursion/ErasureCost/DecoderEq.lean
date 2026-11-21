/-
  Recursion.ErasureCost.DecoderEq

  The erasure decoder written for the machine is the decoder.
-/

module

public import Recursion.ErasureCost.DecodeCost

/-!
# The machine's decoder is the decoder

* `scatterFrom_eq_foldl`: on pairs with strictly increasing columns below `n`, the scatter is the
  fold of writes into `n` zeros that `decodeLimb` makes;
* **`decodeLimbM_eq`**: `decodeLimbM = decodeLimb` on a locator whose weights' columns are strictly
  increasing and below `2^(κ+R)`; the locator of strictly increasing columns has such weights
  (`locator_weights_fst`);
* **`decodeM_getD`**, **`levelDecodeM_getD`**: the coefficients and the lanes of the machine's
  decoder are those of `decode`.
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast.FFT
open Recursion.Decoder

public section

/-- The value of the first pair at column `v`, `0` if no pair is at `v`. -/
def valAt (ps : List (ℕ × K)) (v : ℕ) : K := ((ps.find? fun p ↦ p.1 = v).map (·.2)).getD 0

theorem valAt_cons_of_ne {p : ℕ × K} {ps : List (ℕ × K)} {v : ℕ} (h : p.1 ≠ v) :
    valAt (p :: ps) v = valAt ps v := by
  simp [valAt, h]

theorem valAt_cons_self (p : ℕ × K) (ps : List (ℕ × K)) : valAt (p :: ps) p.1 = p.2 := by
  simp [valAt]

theorem valAt_of_forall_ne {ps : List (ℕ × K)} {v : ℕ} (h : ∀ p ∈ ps, p.1 ≠ v) : valAt ps v = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [valAt_cons_of_ne (h p List.mem_cons_self)]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

/-- The scatter at column `v₀ + i` is the value of the pairs there. -/
theorem scatterFrom_getD : ∀ (k v₀ : ℕ) (ps : List (ℕ × K)), (ps.map (·.1)).Pairwise (· < ·) →
    (∀ p ∈ ps, v₀ ≤ p.1) → ∀ i < k, (scatterFrom k v₀ ps).getD i 0 = valAt ps (v₀ + i) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ i hi; omega
  | succ k ih =>
    intro v₀ ps hs hge i hi
    cases ps with
    | nil =>
      rw [scatterFrom]
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getD_cons_succ, ih (v₀ + 1) [] (by simp) (by simp) i (by omega)]
        rfl
    | cons p ps =>
      rw [List.map_cons, List.pairwise_cons] at hs
      have hp := hge p List.mem_cons_self
      have hps : ∀ q ∈ ps, p.1 < q.1 := fun q hq ↦ hs.1 q.1 (List.mem_map_of_mem hq)
      rw [scatterFrom]
      by_cases h : p.1 = v₀
      · simp only [h, ↓reduceIte]
        cases i with
        | zero => rw [List.getD_cons_zero, Nat.add_zero, ← h, valAt_cons_self]
        | succ i =>
          rw [List.getD_cons_succ, ih (v₀ + 1) ps hs.2 (fun q hq ↦ by have := hps q hq; omega) i
            (by omega), valAt_cons_of_ne (by omega)]
          congr 1
          omega
      · simp only [h, ↓reduceIte]
        cases i with
        | zero =>
          rw [List.getD_cons_zero, Nat.add_zero, valAt_of_forall_ne]
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact h
          · have := hps q hq; omega
        | succ i =>
          rw [List.getD_cons_succ, ih (v₀ + 1) (p :: ps) (by rw [List.map_cons, List.pairwise_cons]; exact hs)
            (fun q hq ↦ by
              rcases List.mem_cons.1 hq with rfl | hq
              · omega
              · have := hps q hq; omega) i (by omega)]
          congr 1
          omega

theorem size_foldl_set (ps : List (ℕ × K)) (A : Array K) :
    (ps.foldl (fun A p ↦ A.setIfInBounds p.1 p.2) A).size = A.size := by
  induction ps generalizing A with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]

theorem getD_setIfInBounds (A : Array K) (i v : ℕ) (x : K) (hi : i < A.size) :
    (A.setIfInBounds i x).getD v 0 = if i = v then x else A.getD v 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all

/-- The fold of writes at distinct columns below the array's size: at a written column the value
written there, elsewhere the array's. -/
theorem foldl_set_getD : ∀ (ps : List (ℕ × K)) (A : Array K), (ps.map (·.1)).Nodup →
    (∀ p ∈ ps, p.1 < A.size) → ∀ v,
      (ps.foldl (fun A p ↦ A.setIfInBounds p.1 p.2) A).getD v 0 =
        if v ∈ ps.map (·.1) then valAt ps v else A.getD v 0
  | [], A, _, _, v => by simp
  | p :: ps, A, hnd, hlt, v => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, foldl_set_getD ps _ hnd.2
      (fun q hq ↦ by rw [Array.size_setIfInBounds]; exact hlt q (List.mem_cons_of_mem _ hq)),
      getD_setIfInBounds _ _ _ _ (hlt p List.mem_cons_self)]
    by_cases hv : p.1 = v
    · subst hv
      simp [hnd.1, valAt_cons_self]
    · have hv' : ¬v = p.1 := fun h ↦ hv h.symm
      by_cases hm : v ∈ ps.map (·.1) <;> simp [hv, hv', hm, valAt_cons_of_ne hv]

/-- **The scatter is the fold of writes** into `n` zeros, on pairs with strictly increasing columns
below `n`. -/
theorem scatterFrom_eq_foldl (n : ℕ) (ps : List (ℕ × K)) (hs : (ps.map (·.1)).Pairwise (· < ·))
    (hlt : ∀ p ∈ ps, p.1 < n) :
    (scatterFrom n 0 ps).toArray =
      ps.foldl (fun A p ↦ A.setIfInBounds p.1 p.2) (Array.replicate n 0) := by
  have hnd : (ps.map (·.1)).Nodup := hs.imp fun h ↦ Nat.ne_of_lt h
  have hlen := length_scatterFrom n 0 ps
  apply array_eq_of_getD (by rw [size_foldl_set, Array.size_replicate, List.size_toArray, hlen])
  intro v hv
  rw [List.size_toArray, hlen] at hv
  rw [foldl_set_getD ps _ hnd (fun p hp ↦ by rw [Array.size_replicate]; exact hlt p hp),
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
    scatterFrom_getD n 0 ps hs (fun _ _ ↦ Nat.zero_le _) v hv, Nat.zero_add]
  split_ifs with hm
  · rfl
  · rw [valAt_of_forall_ne fun p hp h ↦ hm (by rw [← h]; exact List.mem_map_of_mem hp)]
    simp [Array.getD_eq_getD_getElem?, hv]

/-- **The machine's limb decoder is the limb decoder** on a locator whose weights' columns are
strictly increasing and below `2^(κ+R)`. -/
theorem decodeLimbM_eq {κ R : ℕ} {loc : Locator} (hs : (loc.weights.map (·.1)).Pairwise (· < ·))
    (hlt : ∀ p ∈ loc.weights, p.1 < 2 ^ (κ + R)) (y : ℕ → K) :
    decodeLimbM κ R loc y = decodeLimb κ R loc y := by
  have hA : (scatterFrom (2 ^ (κ + R)) 0 (loc.weights.map fun p ↦ (p.1, y p.1 * p.2))).toArray =
      loc.weights.foldl (fun A p ↦ A.setIfInBounds p.1 (y p.1 * p.2))
        (Array.replicate (2 ^ (κ + R)) 0) := by
    rw [scatterFrom_eq_foldl _ _ (by rw [List.map_map]; exact hs)
      (fun q hq ↦ by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact hlt p hp), List.foldl_map]
  simp only [decodeLimbM, decodeLimb, hA]

/-- The weights' columns of the locator of `T` are `T`. -/
theorem locator_weights_fst (κ R : ℕ) (T : List ℕ) : (locator κ R T).weights.map (·.1) = T := by
  simp only [locator]
  rw [List.map_fst_zip]
  simp [batchInv, length_batchInvAux]

theorem decodeM_getD {κ R : ℕ} {loc : Locator} (hs : (loc.weights.map (·.1)).Pairwise (· < ·))
    (hlt : ∀ p ∈ loc.weights, p.1 < 2 ^ (κ + R)) (y : ℕ → E) {j : ℕ} (hj : j < 2 ^ κ) :
    (decodeM κ R loc y).getD j 0 = decode κ R loc y j := by
  simp only [decodeM, decode, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj, dite_true,
    Option.getD_some, decodeLimbM_eq hs hlt]

/-- **The machine's lanes are the decoder's**: lane `u < 2^ℓ` of `levelDecodeM` on strictly
increasing columns below `2^(κ+R)` is the message `decode` returns, at every coefficient below
`2^κ`. -/
theorem levelDecodeM_getD {κ R ℓ : ℕ} {T : List ℕ} (hs : T.Pairwise (· < ·))
    (hlt : ∀ v ∈ T, v < 2 ^ (κ + R)) (Y : ℕ → ℕ → E) {u j : ℕ} (hu : u < 2 ^ ℓ) (hj : j < 2 ^ κ) :
    ((levelDecodeM κ R ℓ T Y).getD u #[]).getD j 0 = decode κ R (locator κ R T) (Y u) j := by
  have hs' : ((locator κ R T).weights.map (·.1)).Pairwise (· < ·) := by
    rw [locator_weights_fst]; exact hs
  have hlt' : ∀ p ∈ (locator κ R T).weights, p.1 < 2 ^ (κ + R) := fun p hp ↦
    hlt p.1 (by rw [← locator_weights_fst κ R T]; exact List.mem_map_of_mem hp)
  simp only [levelDecodeM, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hu, dite_true,
    Option.getD_some]
  rw [← Array.getD_eq_getD_getElem?, decodeM_getD hs' hlt' _ hj]

end

end Recursion.ErasureCost
