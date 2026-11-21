/-
  Recursion.ErasureCost.DecodeCost

  The prices of the erasure decoder's decoding, compiled.
-/

module

public import Recursion.ErasureCost.LocatorCost

/-!
# The price of the decoding

* `scatterFromC_cost`: the scatter, `31` per column;
* **`decodeLimbMC_cost`**: one limb, on a locator with the plans of sizes `2^(κ+R)` and `2^κ` and
  at most `2^κ` weights, each value read at most `Y`: `decodeLimbPrice κ R + Y·2^κ`;
* **`decodeMC_cost`**: a word over `E`, `decodePrice κ R Y`;
* **`levelDecodeMC_cost`**: the locator of `2^κ` columns below `2^(κ+R)` and the `2^ℓ` lanes,
  `levelDecodePrice κ R ℓ Y`.
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Bounds.PMFFT LeanVM.Cost.Library
open LeanVM.Cost.Extractor LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast.FFT
open Recursion.Decoder Finset

public section

variable (P : MachineProgram)

theorem length_scatterFrom : ∀ (k v : ℕ) (ps : List (ℕ × K)), (scatterFrom k v ps).length = k
  | 0, _, _ => rfl
  | k + 1, v, [] => by rw [scatterFrom, List.length_cons, length_scatterFrom k]
  | k + 1, v, p :: ps => by
    rw [scatterFrom]
    split_ifs <;> rw [List.length_cons, length_scatterFrom k]

/-- **The scatter** (`scatterFrom`) of `k` columns below `2^64`: `31` per column. -/
theorem scatterFromC_cost (hP : Includes P scatterFromC.costDeps) :
    ∀ (k v : ℕ) (ps : List (ℕ × K)), v + k < 2 ^ 64 → (∀ p ∈ ps, p.1 < 2 ^ 64) →
      machineCost P scatterFromC.costIdx [encodeValue k, encodeValue v, encodeValue ps] ≤
        31 * k + 5
  | 0, v, ps, _, _ => by rw [scatterFromC.costEq_zero P hP]
  | k + 1, v, [], hk, _ => by
    rw [scatterFromC.costEq_succ P hP]
    have := scatterFromC_cost hP k (v + 1) [] (by omega) (by simp)
    dsimp only
    rw [limbs_of_lt (by omega : v + 1 < 2 ^ 64), limbs_of_lt (by omega : v < 2 ^ 64),
      limbs_of_lt (by omega : k + 1 < 2 ^ 64)]
    simp only [max_self]
    omega
  | k + 1, v, p :: ps, hk, hps => by
    rw [scatterFromC.costEq_succ P hP]
    have h1 := scatterFromC_cost hP k (v + 1) ps (by omega)
      fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
    have h2 := scatterFromC_cost hP k (v + 1) (p :: ps) (by omega) hps
    dsimp only
    rw [limbs_of_lt (hps p List.mem_cons_self), limbs_of_lt (by omega : v + 1 < 2 ^ 64),
      limbs_of_lt (by omega : v < 2 ^ 64), limbs_of_lt (by omega : k + 1 < 2 ^ 64)]
    simp only [max_self]
    by_cases hpv : p.1 = v
    · simp only [hpv, ↓reduceIte]; omega
    · simp only [hpv, ↓reduceIte]; omega

/-- **The decoding of one limb** (`decodeLimbM`), `κ + R ≤ 40`, on a locator with the plans of
sizes `2^(κ+R)` and `2^κ` and at most `2^κ` weights at columns below `2^64`, each value read at most
`Y`: within `decodeLimbPrice κ R + Y·2^κ`. -/
theorem decodeLimbMC_cost (hP : Includes P decodeLimbMC.costDeps) {κ R : ℕ} (hκR : κ + R ≤ 40)
    (loc : Locator) (hD : loc.planD.log = κ + R) (hC : loc.planC.log = κ)
    (hw : loc.weights.length ≤ 2 ^ κ) (hv : ∀ p ∈ loc.weights, p.1 < 2 ^ 64)
    (y : ℕ → K) (yVal : MachineValue) (hy : ∀ a : ℕ, RunsApp P yVal [encodeValue a] (encodeValue (y a)))
    (Y : ℕ) (hY : ∀ a : ℕ, appCost P yVal [encodeValue a] ≤ Y) :
    machineCost P decodeLimbMC.costIdx [encodeValue κ, encodeValue R, encodeValue loc, yVal] ≤
      decodeLimbPrice κ R + Y * 2 ^ κ := by
  rw [decodeLimbMC.costEq P hP κ R loc y yVal hy]
  have hn : 2 ^ (κ + R) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hκR
  have hN : 2 ^ κ ≤ 2 ^ (κ + R) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnN : 2 ^ (κ + R) = 2 ^ R * 2 ^ κ := by rw [pow_add, mul_comm]
  have c1 := map_cost P (by includes) _ (.closure decodeLimbMC.lam0.costIdx [yVal])
    (fun p ↦ RunsApp.of_spec (decodeLimbMC.lam0.costSpec P (by includes) y yVal hy p)) (Y + 39)
    loc.weights
    (fun p _ ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [decodeLimbMC.lam0.costEq P (by includes) y yVal hy]
      have := hY p.1
      omega)
  have c1' : (Y + 39 + 13) * loc.weights.length ≤ Y * 2 ^ κ + 52 * 2 ^ κ := by
    have := Nat.mul_le_mul_left (Y + 39 + 13) hw
    nlinarith
  have c2 := scatterFromC_cost P (by includes) (2 ^ (κ + R)) 0
    (loc.weights.map fun p ↦ (p.1, y p.1 * p.2)) (by omega)
    (fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact hv p hp)
  have c3 := length_scatterFrom (2 ^ (κ + R)) 0 (loc.weights.map fun p ↦ (p.1, y p.1 * p.2))
  have c4 := planInvQ_cost P (by includes) hD hκR
    (scatterFrom (2 ^ (κ + R)) 0 (loc.weights.map fun p ↦ (p.1, y p.1 * p.2))).toArray
  set A := (scatterFrom (2 ^ (κ + R)) 0 (loc.weights.map fun p ↦ (p.1, y p.1 * p.2))).toArray
  set h := planInv loc.planD A
  have c5 := ofFnFrom_cost P (by includes) (n := 2 ^ κ) (by omega) _
    (.closure decodeLimbMC.lam1.costIdx [encodeValue κ, encodeValue R, encodeValue loc,
      encodeValue h, encodeValue A])
    (fun j ↦ RunsApp.of_spec (decodeLimbMC.lam1.costSpec P (by includes) κ R loc h A j))
    (88 * 2 ^ R + 36)
    (fun j ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [decodeLimbMC.lam1.costEq P (by includes)]
      have hj := j.isLt
      have hR : 2 ^ R ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have d1 := rangeLoop_cost P (by includes) (2 ^ R) [] (by omega)
      have d2 := map_cost P (by includes) _
        (.closure decodeLimbMC.lam1.lam0.costIdx [encodeValue κ, encodeValue loc, encodeValue h,
          encodeValue j])
        (fun m ↦ RunsApp.of_spec (decodeLimbMC.lam1.lam0.costSpec P (by includes) κ loc h j m)) 46
        (List.range (2 ^ R))
        (fun m hm ↦ by
          have hm := List.mem_range.1 hm
          simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
            List.length_nil]
          rw [decodeLimbMC.lam1.lam0.costEq P (by includes)]
          have hkm : 2 ^ κ * m < 2 ^ κ * 2 ^ R := Nat.mul_lt_mul_of_pos_left hm (Nat.two_pow_pos κ)
          rw [← pow_add] at hkm
          rw [limbs_shift (by omega), limbs_of_lt (by omega : κ < 2 ^ 64),
            limbs_of_lt (by omega : 2 ^ κ * m < 2 ^ 64), limbs_two_pow (by omega),
            limbs_of_lt (by omega : m < 2 ^ 64),
            limbs_of_lt (by omega : j.val + 2 ^ κ * m < 2 ^ 64),
            limbs_of_lt (by omega : j.val < 2 ^ 64)]
          simp only [max_self, Nat.mul_one]
          omega)
      have d3 := sumKC_cost P (by includes) ((List.range (2 ^ R)).map fun m ↦
        loc.theta.getD m 0 * h.getD (j.val + 2 ^ κ * m) 0)
      rw [List.length_map, List.length_range] at d3
      rw [List.length_range] at d2
      rw [limbs_shift (by omega), limbs_of_lt (by omega : R < 2 ^ 64)]
      simp only [max_self]
      omega) 0 (Nat.zero_le _)
  set e := Array.ofFn fun j : Fin (2 ^ κ) ↦
    ((List.range (2 ^ R)).map fun m ↦ loc.theta.getD m 0 * h.getD (j.val + 2 ^ κ * m) 0).sum
  have c6 := planFwdQ_cost P (by includes) hC (by omega) e
  set g := planFwd loc.planC e
  have c7 := ofFnFrom_cost P (by includes) (n := 2 ^ κ) (by omega) _
    (.closure decodeLimbMC.lam2.costIdx [encodeValue κ, encodeValue loc, encodeValue g,
      encodeValue e, encodeValue h, encodeValue A])
    (fun j ↦ RunsApp.of_spec (decodeLimbMC.lam2.costSpec P (by includes) κ loc g e h A j)) 42
    (fun j ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [decodeLimbMC.lam2.costEq P (by includes)]) 0 (Nat.zero_le _)
  have c8 := planInvQ_cost P (by includes) hC (by omega)
    (Array.ofFn fun j : Fin (2 ^ κ) ↦ g.getD j.val 0 * loc.coset.getD j.val 0)
  rw [ofFnFrom_length, ofFnFrom_length, c3, limbs_of_lt (by omega : κ + R < 2 ^ 64),
    limbs_of_lt (by omega : κ < 2 ^ 64), limbs_of_lt (by omega : R < 2 ^ 64), limbs_shift (by omega),
    limbs_shift (by omega)]
  simp only [max_self, Nat.sub_zero] at c5 c7 ⊢
  have e5 : (88 * 2 ^ R + 36 + 16) * 2 ^ κ = 88 * 2 ^ (κ + R) + 52 * 2 ^ κ := by
    rw [hnN]; ring
  unfold decodeLimbPrice
  omega

/-- **The decoding of a word over `E`** (`decodeM`), each value read at most `Y`: within
`decodePrice κ R Y`. -/
theorem decodeMC_cost (hP : Includes P decodeMC.costDeps) {κ R : ℕ} (hκR : κ + R ≤ 40)
    (loc : Locator) (hD : loc.planD.log = κ + R) (hC : loc.planC.log = κ)
    (hw : loc.weights.length ≤ 2 ^ κ) (hv : ∀ p ∈ loc.weights, p.1 < 2 ^ 64)
    (y : ℕ → E) (yVal : MachineValue) (hy : ∀ a : ℕ, RunsApp P yVal [encodeValue a] (encodeValue (y a)))
    (Y : ℕ) (hY : ∀ a : ℕ, appCost P yVal [encodeValue a] ≤ Y) :
    machineCost P decodeMC.costIdx [encodeValue κ, encodeValue R, encodeValue loc, yVal] ≤
      decodePrice κ R Y := by
  rw [decodeMC.costEq P hP κ R loc y yVal hy]
  have hN : 2 ^ κ ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c0 := decodeLimbMC_cost P (by includes) hκR loc hD hC hw hv _
    (.closure decodeMC.lam0.costIdx [yVal])
    (fun v ↦ RunsApp.of_spec (decodeMC.lam0.costSpec P (by includes) y yVal hy v)) (Y + 5)
    (fun v ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [decodeMC.lam0.costEq P (by includes) y yVal hy]
      have := hY v
      omega)
  have c1 := decodeLimbMC_cost P (by includes) hκR loc hD hC hw hv _
    (.closure decodeMC.lam1.costIdx [yVal])
    (fun v ↦ RunsApp.of_spec (decodeMC.lam1.costSpec P (by includes) y yVal hy v)) (Y + 5)
    (fun v ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [decodeMC.lam1.costEq P (by includes) y yVal hy]
      have := hY v
      omega)
  have c2 := decodeLimbMC_cost P (by includes) hκR loc hD hC hw hv _
    (.closure decodeMC.lam2.costIdx [yVal])
    (fun v ↦ RunsApp.of_spec (decodeMC.lam2.costSpec P (by includes) y yVal hy v)) (Y + 5)
    (fun v ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [decodeMC.lam2.costEq P (by includes) y yVal hy]
      have := hY v
      omega)
  have c3 := ofFnFrom_cost P (by includes) (n := 2 ^ κ) (by omega) _
    (.closure decodeMC.lam3.costIdx [encodeValue κ,
      encodeValue (decodeLimbM κ R loc fun v ↦ (y v).limb 0),
      encodeValue (decodeLimbM κ R loc fun v ↦ (y v).limb 2),
      encodeValue (decodeLimbM κ R loc fun v ↦ (y v).limb 1)])
    (fun j ↦ RunsApp.of_spec (decodeMC.lam3.costSpec P (by includes) κ _ _ _ j)) 20
    (fun j ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [decodeMC.lam3.costEq P (by includes)]) 0 (Nat.zero_le _)
  rw [ofFnFrom_length, limbs_of_lt (by omega : κ < 2 ^ 64), limbs_shift (by omega)]
  simp only [max_self, Nat.sub_zero] at c3 ⊢
  unfold decodePrice
  have e : (Y + 5) * 2 ^ κ = Y * 2 ^ κ + 5 * 2 ^ κ := by ring
  omega

theorem locator_planD (κ R : ℕ) (T : List ℕ) : (locator κ R T).planD.log = κ + R := rfl

theorem locator_planC (κ R : ℕ) (T : List ℕ) : (locator κ R T).planC.log = κ := rfl

theorem locator_weights_length (κ R : ℕ) (T : List ℕ) :
    (locator κ R T).weights.length ≤ T.length := by
  simp only [locator, List.length_zip]
  omega

theorem locator_weights_mem {κ R : ℕ} {T : List ℕ} {p : ℕ × K} (hp : p ∈ (locator κ R T).weights) :
    p.1 ∈ T := (List.of_mem_zip hp).1

/-- **A level's lanes** (`levelDecodeM`): the locator of `2^κ` columns below `2^(κ+R)`, `κ + R ≤
40`, and the `2^ℓ` lanes, each value read at most `Y`: within `levelDecodePrice κ R ℓ Y`. -/
theorem levelDecodeMC_cost (hP : Includes P levelDecodeMC.costDeps) {κ R ℓ : ℕ} (hκR : κ + R ≤ 40)
    (hℓ : ℓ < 64) (T : List ℕ) (hT : T.length = 2 ^ κ) (hlt : ∀ v ∈ T, v < 2 ^ (κ + R))
    (Y : ℕ → ℕ → E) (YVal : MachineValue)
    (hY : ∀ a b : ℕ, RunsApp P YVal [encodeValue a, encodeValue b] (encodeValue (Y a b)))
    (B : ℕ) (hB : ∀ a b : ℕ, appCost P YVal [encodeValue a, encodeValue b] ≤ B) :
    machineCost P levelDecodeMC.costIdx [encodeValue κ, encodeValue R, encodeValue ℓ,
      encodeValue T, YVal] ≤ levelDecodePrice κ R ℓ B := by
  rw [levelDecodeMC.costEq P hP κ R ℓ T Y YVal hY]
  have hn : 2 ^ (κ + R) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hκR
  have hL : 2 ^ ℓ < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hℓ
  have c1 := locatorC_cost P (by includes) hκR T hT hlt
  have c2 := ofFnFrom_cost P (by includes) (n := 2 ^ ℓ) hL _
    (.closure levelDecodeMC.lam0.costIdx [encodeValue κ, encodeValue R, encodeValue ℓ, YVal,
      encodeValue (locator κ R T)])
    (fun u ↦ RunsApp.of_spec (levelDecodeMC.lam0.costSpec P (by includes) κ R ℓ Y YVal hY _ u))
    (decodePrice κ R (B + 6) + 14)
    (fun u ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [levelDecodeMC.lam0.costEq P (by includes) κ R ℓ Y YVal hY]
      have := decodeMC_cost P (by includes) hκR (locator κ R T) (locator_planD κ R T)
        (locator_planC κ R T) ((locator_weights_length κ R T).trans hT.le)
        (fun p hp ↦ by have := hlt _ (locator_weights_mem hp); omega) _
        (.closure levelDecodeMC.lam0.lam0.costIdx [YVal, encodeValue u.val])
        (fun v ↦ RunsApp.of_spec (levelDecodeMC.lam0.lam0.costSpec P (by includes) Y YVal hY _ v))
        (B + 6)
        (fun v ↦ by
          simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
            List.length_nil]
          rw [levelDecodeMC.lam0.lam0.costEq P (by includes) Y YVal hY]
          have := hB u.val v
          omega)
      omega) 0 (Nat.zero_le _)
  rw [ofFnFrom_length, limbs_of_lt (by omega : ℓ < 2 ^ 64), limbs_shift hℓ]
  simp only [max_self, Nat.sub_zero] at c2 ⊢
  unfold levelDecodePrice
  have e : (decodePrice κ R (B + 6) + 14 + 16) * 2 ^ ℓ + 2 ^ ℓ =
      2 ^ ℓ * (decodePrice κ R (B + 6) + 31) := by ring
  omega

end

end Recursion.ErasureCost
