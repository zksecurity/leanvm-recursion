/-
  Recursion.Count.Rel.Encode

  The counted encodings compute leanVM's, within their prices.
-/

module

public import RecursionStatement.Count.Rel.Encode
public import Recursion.Count.Ops
public import Recursion.Count.Rel.BusCost

/-!
# Encodings, counted: values and steps

Each counted definition of `RecursionStatement/Count/Rel/Encode.lean` computes the function of the
same name (`novelAtC_val`, `novelBasisC_val`, `agreementC_val`, `encC_val`, `closeBC_val`,
`oodValC_val`, `msgEqC_val`), and is within its price at indices below `2^κ`
(`novelAtC_steps_le`, …, `msgEqC_steps_le`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Verifier LeanVM.Parameters.Whir Recursion.Doom Recursion.Counted

@[expose] public section

/-! ## Values -/

theorem vanishingAtC_val (i : ℕ) (a : K) : (vanishingAtC i a).val = vanishingAt i a := by
  simp only [vanishingAtC, prodRange_val, priced_val, vanishingAt]

theorem normVanishingAtC_val (i : ℕ) (a : K) :
    (normVanishingAtC i a).val = normVanishingAt i a := by
  simp only [normVanishingAtC, bind_val, priced_val, vanishingAtC_val, normVanishingAt, basisVec]

theorem novelAtC_val (j : ℕ) (a : K) : (novelAtC j a).val = novelAt j a := by
  simp only [novelAtC, prodRange_val, novelAt]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split <;> simp [normVanishingAtC_val]

theorem subspacePolyC_val (i : ℕ) (a : K) :
    (subspacePolyC i a).val = Extraction.subspacePoly i a := by
  simp only [subspacePolyC, prodRange_val, priced_val, Extraction.subspacePoly]

theorem normSubspacePolyC_val (i : ℕ) (a : K) :
    (normSubspacePolyC i a).val = Extraction.normSubspacePoly i a := by
  simp only [normSubspacePolyC, bind_val, priced_val, subspacePolyC_val,
    Extraction.normSubspacePoly]

theorem novelBasisC_val (j : ℕ) (a : K) : (novelBasisC j a).val = Extraction.novelBasis j a := by
  simp only [novelBasisC, prodRange_val, Extraction.novelBasis]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split <;> simp [normSubspacePolyC_val]

theorem encodeC_val {μ : ℕ} (q : Vector K (2 ^ μ)) (u v : ℕ) :
    (encodeC q u v).val = Extraction.encode q u v := by
  simp only [encodeC, sumRange_val, bind_val, priced_val, novelBasisC_val, Extraction.encode]

theorem toFinset_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).toFinset = (Finset.range n).filter fun v ↦ p v = true := by
  ext v
  simp [List.mem_toFinset, List.mem_range]

theorem agreeColC_iff {μ : ℕ} (W : ℕ → List K) (q : Vector K (2 ^ μ)) (v : ℕ) :
    (agreeColC W q v).val = true ↔
      ∀ u : Fin (2 ^ initialFold), (W v).reverse.getD u 0 = Extraction.encode q u v := by
  rw [agreeColC, forallFin_val]
  refine forall_congr' fun u ↦ ?_
  simp only [bind_val, step_val, priced_val, getD_val, encodeC_val, decide_eq_true_eq]

theorem agreementC_val {μ : ℕ} (R : ℕ) (W : ℕ → List K) (q : Vector K (2 ^ μ)) :
    (agreementC R W q).val = Extraction.agreement R W q := by
  simp only [agreementC, bind_val, range_val, filter_val, priced_val, toFinset_filter_range,
    Extraction.agreement]
  exact Finset.filter_congr fun v _ ↦ agreeColC_iff W q v

theorem encC_val (κ R : ℕ) {g : (Fin κ → Bool) → Counted E} {g' : (Fin κ → Bool) → E}
    (hg : ∀ w, (g w).val = g' w) (x : Fin (2 ^ (κ + R))) : (encC κ R g x).val = enc κ R g' x := by
  simp only [encC, sumCube_val, bind_val, priced_val, hg, novelAtC_val, enc_apply]

theorem length_filter_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (Finset.univ.filter fun x ↦ p x = true).card := by
  have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp

theorem agreeAtC_iff {n m : ℕ} (Λ : Finset (Fin n)) {O U : (Fin m → Bool) → Fin n → Counted E}
    {O' U' : (Fin m → Bool) → Fin n → E} (hO : ∀ u x, (O u x).val = O' u x)
    (hU : ∀ u x, (U u x).val = U' u x) (x : Fin n) :
    (agreeAtC Λ O U x).val = true ↔ x ∈ Λ ∩ agreeSet O' U' := by
  rw [Finset.mem_inter, mem_agreeSet, agreeAtC, bind_val, priced_val, ite_val]
  by_cases hx : x ∈ Λ
  · simp only [hx, decide_true, ↓reduceIte, forallCube_val, bind_val, step_val, hO, hU,
      decide_eq_true_eq, true_and]
  · simp [hx]

theorem closeBC_val {n m : ℕ} (thr : ℕ) (Λ : Finset (Fin n))
    {O U : (Fin m → Bool) → Fin n → Counted E} {O' U' : (Fin m → Bool) → Fin n → E}
    (hO : ∀ u x, (O u x).val = O' u x) (hU : ∀ u x, (U u x).val = U' u x) :
    (closeBC thr Λ O U).val = closeB thr Λ O' U' := by
  simp only [closeBC, bind_val, priced_val, filter_val, closeB]
  rw [length_filter_finRange]
  have : (Finset.univ.filter fun x ↦ (agreeAtC Λ O U x).val = true) = Λ ∩ agreeSet O' U' := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact agreeAtC_iff Λ hO hU x
  rw [this]

theorem oodValC_val {m κ : ℕ} (z : List E) {g : (Fin m → Bool) → (Fin κ → Bool) → Counted E}
    {g' : (Fin m → Bool) → (Fin κ → Bool) → E} (hg : ∀ u x, (g u x).val = g' u x) :
    (oodValC z g).val = oodVal z g' := by
  simp only [oodValC, sumCube_val, bind_val, priced_val, hg, oodVal, claimSum]

theorem msgEqC_val {m κ : ℕ} {g g₂ : (Fin m → Bool) → (Fin κ → Bool) → Counted E}
    {g' g₂' : (Fin m → Bool) → (Fin κ → Bool) → E} (hg : ∀ u x, (g u x).val = g' u x)
    (hg₂ : ∀ u x, (g₂ u x).val = g₂' u x) : (msgEqC g g₂).val = decide (g' = g₂') := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
  simp only [msgEqC, forallCube_val, bind_val, step_val, hg, hg₂, decide_eq_true_eq]
  exact ⟨fun h ↦ funext fun u ↦ funext fun x ↦ h u x, fun h u x ↦ by rw [h]⟩

/-! ## Steps -/

theorem msgPrice_mono {m M κ : ℕ} (h : m ≤ M) : msgPrice m κ ≤ msgPrice M κ := by
  unfold msgPrice
  have := pow_le_pow_two h
  omega

theorem encPrice_mono {m M κ : ℕ} (h : m ≤ M) : encPrice m κ ≤ encPrice M κ := by
  unfold encPrice
  have := msgPrice_mono (κ := κ) h
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1


theorem testBit_lt {j κ i : ℕ} (hj : j < 2 ^ κ) (hb : j.testBit i = true) : i < κ := by
  by_contra h
  have : j < 2 ^ i := hj.trans_le (pow_le_pow_two (by omega))
  rw [Nat.testBit_eq_false_of_lt this] at hb
  exact Bool.false_ne_true hb

theorem prod_aux_le {κ i : ℕ} (hi : i ≤ κ) : 2 ^ i * (3 + 1) + 1 ≤ 2 ^ κ * 4 + 1 := by
  have := pow_le_pow_two hi
  omega

theorem normVanishingAtC_steps_le {κ i : ℕ} (hi : i ≤ κ) (a : K) :
    (normVanishingAtC i a).steps ≤ normPrice κ := by
  have h1 : (vanishingAtC i a).steps ≤ 2 ^ κ * 4 + 1 :=
    (prodRange_steps_le (B := 3) fun _ _ ↦ le_refl _).trans (prod_aux_le hi)
  have h2 : (vanishingAtC i (basisVec i)).steps ≤ 2 ^ κ * 4 + 1 :=
    (prodRange_steps_le (B := 3) fun _ _ ↦ le_refl _).trans (prod_aux_le hi)
  simp only [normVanishingAtC, bind_steps, priced_steps, normPrice]
  omega

theorem novelAtC_steps_le {κ j : ℕ} (hj : j < 2 ^ κ) (a : K) :
    (novelAtC j a).steps ≤ novelPrice κ :=
  (prodRange_steps_le (B := normPrice κ) fun i _ ↦ by
    split
    · rename_i hb
      exact normVanishingAtC_steps_le (testBit_lt hj hb).le a
    · simp only [step_steps]; unfold normPrice; omega).trans (by unfold novelPrice; omega)

theorem normSubspacePolyC_steps_le {κ i : ℕ} (hi : i ≤ κ) (a : K) :
    (normSubspacePolyC i a).steps ≤ normPrice κ := by
  have h1 : (subspacePolyC i a).steps ≤ 2 ^ κ * 4 + 1 :=
    (prodRange_steps_le (B := 3) fun _ _ ↦ le_refl _).trans (prod_aux_le hi)
  have h2 : (subspacePolyC i (K.ofBits (2 ^ i))).steps ≤ 2 ^ κ * 4 + 1 :=
    (prodRange_steps_le (B := 3) fun _ _ ↦ le_refl _).trans (prod_aux_le hi)
  simp only [normSubspacePolyC, bind_steps, priced_steps, normPrice]
  omega

theorem novelBasisC_steps_le {κ j : ℕ} (hj : j < 2 ^ κ) (a : K) :
    (novelBasisC j a).steps ≤ novelPrice κ :=
  (prodRange_steps_le (B := normPrice κ) fun i _ ↦ by
    split
    · rename_i hb
      exact normSubspacePolyC_steps_le (testBit_lt hj hb).le a
    · simp only [step_steps]; unfold normPrice; omega).trans (by unfold novelPrice; omega)

theorem encodeC_steps_le {μ κ : ℕ} (hκ : μ - initialFold ≤ κ) (q : Vector K (2 ^ μ)) (u v : ℕ) :
    (encodeC q u v).steps ≤ encodePrice κ := by
  refine (sumRange_steps_le (B := 2 + novelPrice κ + 1) fun j hj ↦ ?_).trans ?_
  · have := novelBasisC_steps_le (κ := κ) (hj.trans_le (pow_le_pow_two hκ)) (K.ofBits v)
    simp only [bind_steps, priced_steps]
    omega
  · unfold encodePrice
    exact Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_two hκ) (le_refl _)) 1

theorem agreementC_steps_le {μ κ c Lw : ℕ} (R : ℕ) (hκ : μ - initialFold ≤ κ)
    (hc : μ - initialFold + R ≤ c) {W : ℕ → List K} (hW : ∀ v, (W v).length ≤ Lw)
    (q : Vector K (2 ^ μ)) : (agreementC R W q).steps ≤ agreementPrice κ c Lw := by
  have hp := pow_le_pow_two hc
  have hf := filter_steps_le (agreeColC W q)
    (2 ^ initialFold * (1 + (Lw + 1) + (2 ^ initialFold + 1) + encodePrice κ + 1 + 1) + 1)
    (List.range (2 ^ (μ - initialFold + R))) fun v _ ↦
      (forallFin_steps_le fun u ↦ by
        have := hW v
        have := encodeC_steps_le hκ q u v
        have : (getD (W v).reverse u 0).steps ≤ 2 ^ initialFold + 1 := by
          simp only [getD, priced_steps]; have := u.isLt; omega
        simp only [bind_steps, step_steps, priced_steps, step_val, priced_val]
        omega).trans (le_refl _)
  have hl := length_filter_val_le (agreeColC W q) (List.range (2 ^ (μ - initialFold + R)))
  rw [List.length_range] at hf hl
  have := Nat.mul_le_mul_right
    (2 ^ initialFold * (1 + (Lw + 1) + (2 ^ initialFold + 1) + encodePrice κ + 1 + 1) + 1 + 1) hp
  simp only [agreementC, bind_steps, range_steps, range_val, priced_steps]
  unfold agreementPrice
  omega

theorem msgC_steps (m κ : ℕ) (cs : List (Array K)) (u : Fin m → Bool) (x : Fin κ → Bool) :
    (msgC m κ cs u x).steps = msgPrice m κ := rfl

theorem encC_steps_le {m κ R : ℕ} {g : (Fin κ → Bool) → Counted E}
    (hg : ∀ w, (g w).steps ≤ msgPrice m κ) (x : Fin (2 ^ (κ + R))) :
    (encC κ R g x).steps ≤ encPrice m κ :=
  (sumCube_steps_le (B := msgPrice m κ + (2 * κ + 1) + novelPrice κ + 2) fun w ↦ by
    have := hg w
    have := novelAtC_steps_le (bitsToNat_lt w) (K.ofBits x)
    simp only [bind_steps, priced_steps, priced_val]
    omega).trans (le_refl _)

theorem closeBC_steps_le {n m c κ B : ℕ} (hn : n ≤ 2 ^ c) (thr : ℕ) (Λ : Finset (Fin n))
    {O U : (Fin m → Bool) → Fin n → Counted E} (hO : ∀ u x, (O u x).steps ≤ B)
    (hU : ∀ u x, (U u x).steps ≤ encPrice m κ) {M : ℕ} (hm : m ≤ M) :
    (closeBC thr Λ O U).steps ≤ closePrice c M κ B := by
  have hf := filter_steps_le (agreeAtC Λ O U)
    (2 ^ c + 1 + (2 ^ M * (B + encPrice M κ + 1 + 1) + 1)) (List.finRange n) fun x _ ↦ by
      have hc : (forallCube m fun u ↦ (do
          let a ← O u x
          let b ← U u x
          step (decide (a = b)) : Counted Bool)).steps ≤ 2 ^ M * (B + encPrice M κ + 1 + 1) + 1 :=
        (forallCube_steps_le (B := B + encPrice M κ + 1) fun u ↦ by
          have := hO u x
          have := (hU u x).trans (encPrice_mono (κ := κ) hm)
          simp only [bind_steps, step_steps]
          omega).trans (Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_two hm) (le_refl _)) 1)
      simp only [agreeAtC, bind_steps, priced_steps, priced_val]
      by_cases hx : x ∈ Λ
      · simp only [hx, decide_true, ↓reduceIte]; omega
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, step_steps]; omega
  have hl := length_filter_val_le (agreeAtC Λ O U) (List.finRange n)
  rw [List.length_finRange] at hf hl
  have := Nat.mul_le_mul_right (2 ^ c + 1 + (2 ^ M * (B + encPrice M κ + 1 + 1) + 1) + 1) hn
  simp only [closeBC, bind_steps, priced_steps, priced_val]
  unfold closePrice
  omega

theorem oodValC_steps_le {m κ M : ℕ} (hm : m ≤ M) (z : List E)
    {g : (Fin m → Bool) → (Fin κ → Bool) → Counted E} (hg : ∀ u x, (g u x).steps ≤ msgPrice M κ) :
    (oodValC z g).steps ≤ oodPrice M κ := by
  refine (sumCube_steps_le (B := 2 ^ κ * (3 * (M + κ) + 5 + msgPrice M κ + 2 + 1) + 1) fun u ↦
    (sumCube_steps_le (B := 3 * (M + κ) + 5 + msgPrice M κ + 2) fun x ↦ by
      have := hg u x
      simp only [bind_steps, priced_steps]
      omega).trans (le_refl _)).trans ?_
  unfold oodPrice
  exact Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_two hm) (le_refl _)) 1

theorem msgEqC_steps_le {m κ M : ℕ} (hm : m ≤ M)
    {g g₂ : (Fin m → Bool) → (Fin κ → Bool) → Counted E}
    (hg : ∀ u x, (g u x).steps ≤ msgPrice M κ) (hg₂ : ∀ u x, (g₂ u x).steps ≤ msgPrice M κ) :
    (msgEqC g g₂).steps ≤ msgEqPrice M κ := by
  refine (forallCube_steps_le (B := 2 ^ κ * (2 * msgPrice M κ + 1 + 1) + 1) fun u ↦
    (forallCube_steps_le (B := 2 * msgPrice M κ + 1) fun x ↦ by
      have := hg u x
      have := hg₂ u x
      simp only [bind_steps, step_steps]
      omega).trans (le_refl _)).trans ?_
  unfold msgEqPrice
  exact Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_two hm) (le_refl _)) 1


theorem normPrice_mono {κ κ' : ℕ} (h : κ ≤ κ') : normPrice κ ≤ normPrice κ' := by
  unfold normPrice
  have := pow_le_pow_two h
  omega

theorem novelPrice_mono {κ κ' : ℕ} (h : κ ≤ κ') : novelPrice κ ≤ novelPrice κ' := by
  unfold novelPrice
  have := normPrice_mono h
  omega

theorem msgPrice_mono_κ {m κ κ' : ℕ} (h : κ ≤ κ') : msgPrice m κ ≤ msgPrice m κ' := by
  unfold msgPrice; omega

theorem encPrice_mono_κ {m κ κ' : ℕ} (h : κ ≤ κ') : encPrice m κ ≤ encPrice m κ' := by
  unfold encPrice
  have := msgPrice_mono_κ (m := m) h
  have := novelPrice_mono h
  exact Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_two h) (by omega)) 1

theorem closePrice_mono {c M κ κ' B B' : ℕ} (h : κ ≤ κ') (hB : B ≤ B') :
    closePrice c M κ B ≤ closePrice c M κ' B' := by
  unfold closePrice
  have := encPrice_mono_κ (m := M) h
  have : 2 ^ M * (B + encPrice M κ + 1 + 1) ≤ 2 ^ M * (B' + encPrice M κ' + 1 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have : 2 ^ c * (2 ^ c + 1 + (2 ^ M * (B + encPrice M κ + 1 + 1) + 1) + 1) ≤
      2 ^ c * (2 ^ c + 1 + (2 ^ M * (B' + encPrice M κ' + 1 + 1) + 1) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem oodPrice_mono {m κ κ' : ℕ} (h : κ ≤ κ') : oodPrice m κ ≤ oodPrice m κ' := by
  unfold oodPrice
  have := msgPrice_mono_κ (m := m) h
  have : 2 ^ κ * (3 * (m + κ) + 5 + msgPrice m κ + 2 + 1) ≤
      2 ^ κ' * (3 * (m + κ') + 5 + msgPrice m κ' + 2 + 1) :=
    Nat.mul_le_mul (pow_le_pow_two h) (by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1

theorem msgEqPrice_mono {m κ κ' : ℕ} (h : κ ≤ κ') : msgEqPrice m κ ≤ msgEqPrice m κ' := by
  unfold msgEqPrice
  have := msgPrice_mono_κ (m := m) h
  have : 2 ^ κ * (2 * msgPrice m κ + 1 + 1) ≤ 2 ^ κ' * (2 * msgPrice m κ' + 1 + 1) :=
    Nat.mul_le_mul (pow_le_pow_two h) (by omega)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1

end
end Recursion.Steps
