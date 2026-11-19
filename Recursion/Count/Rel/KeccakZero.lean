/-
  Recursion.Count.Rel.KeccakZero

  The counted Keccak predicate along a point decides it, within its price.
-/

module

public import RecursionStatement.Count.Rel.KeccakZero
public import Recursion.Count.Rel.M3Cost

/-!
# The Keccak predicate along a point, counted: values and steps

On a reader of the stack, `holdsOnC` decides `HoldsOn` and `auxAtC` decides `auxAt`
(`holdsOnC_val`, `auxAtC_val`); `holdsOnC` is within `holdsOnPrice` (`holdsOnC_steps_le`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Recursion.Counted

@[expose] public section

theorem foldHiC_val {δ : ℕ → Counted E} {δ' : ℕ → E} (hδ : ∀ x, (δ x).val = δ' x) (n : ℕ)
    (acc : List E) (v : ℕ) : (foldHiC δ n acc v).val = KeccakZero.foldHi δ' n acc v := by
  simp only [foldHiC, sumRange_val, bind_val, priced_val, eqAtC, hδ]
  rfl

theorem zeroOnHiC_iff {δ : ℕ → Counted E} {δ' : ℕ → E} (hδ : ∀ x, (δ x).val = δ' x)
    (acc : List E) (n : ℕ) : (zeroOnHiC δ acc n).val = true ↔ KeccakZero.ZeroOnHi δ' acc n := by
  simp only [zeroOnHiC, bind_val, range_val, all_val, List.all_eq_true, List.mem_range, step_val,
    decide_eq_true_iff, foldHiC_val hδ, KeccakZero.ZeroOnHi]

variable {I : M3Instance} {cell : CellReader I} {q : Column I.μ}

theorem deltaC_val (hc : ReadsAs I cell q) (r : KeccakRegion I.toShape) (l : Fin 25) (x : ℕ) :
    (deltaC I cell r l x).val = r.delta (I.keccakColumn r q) l x := by
  unfold deltaC KeccakRegion.delta
  split
  · simp only [bind_val, priced_val, keccakSegmentC, stateC_val hc, wordC_val hc]
  · rfl

theorem holdsOnC_iff (hc : ReadsAs I cell q) (r : KeccakRegion I.toShape) (acc : List E) :
    (holdsOnC I cell r acc).val = true ↔ r.HoldsOn (I.keccakColumn r q) acc := by
  unfold holdsOnC KeccakRegion.HoldsOn
  rw [forallFin_val]
  exact forall_congr' fun l ↦ zeroOnHiC_iff (deltaC_val hc r l) acc r.logSteps

theorem auxAtC_iff (hc : ReadsAs I cell q) (p : List E) :
    (auxAtC I cell p).val = true ↔ I.auxAt p q := by
  unfold auxAtC M3Instance.auxAt
  split
  · rename_i h
    simp only [step_val, h, Option.mem_def, reduceCtorEq, false_implies, implies_true]
  · rename_i r h
    simp only [bind_val, priced_val, holdsOnC_iff hc, h, Option.mem_def, Option.some.injEq,
      forall_eq']

/-! ## Steps -/

variable {Rc : ℕ} (hR : ∀ c x, (cell c x).steps ≤ Rc)

include hR in
theorem deltaC_steps_le (r : KeccakRegion I.toShape) (l : Fin 25) (x : ℕ) :
    (deltaC I cell r l x).steps ≤ statePrice Rc + segmentPrice + Rc + 5 := by
  unfold deltaC
  split
  · rename_i hx
    have h1 := stateC_steps_le hR r 0 ⟨x, hx⟩
    have h2 : (wordC I cell r (25 + l) ⟨x, hx⟩).steps ≤ Rc + 1 := by
      unfold wordC
      split
      · have := hR r.col ⟨_, ‹_›⟩; omega
      · simp only [step_steps]; omega
    simp only [bind_steps, keccakSegmentC, priced_steps]
    omega
  · simp only [step_steps]; omega

theorem zeroOnHiC_steps_le {δ : ℕ → Counted E} {D : ℕ} (hδ : ∀ x, (δ x).steps ≤ D) {acc : List E}
    {n : ℕ} (ha : acc.length ≤ n) :
    (zeroOnHiC δ acc n).steps ≤ 2 ^ n + 1 + (2 ^ n * (5 * acc.length + D + 9) + 1) := by
  have hpow : 2 ^ (n - acc.length) * 2 ^ acc.length = 2 ^ n := by
    rw [← Nat.pow_add, Nat.sub_add_cancel ha]
  have hle : 2 ^ (n - acc.length) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hF : ∀ v, (foldHiC δ n acc v).steps ≤ 2 ^ acc.length * (5 * acc.length + D + 6) + 1 :=
    fun v ↦ (sumRange_steps_le (B := 5 * acc.length + D + 5) fun w _ ↦ by
      have := hδ (v + 2 ^ (n - acc.length) * w)
      simp only [bind_steps, eqAtC, priced_steps]
      omega).trans (le_of_eq (by
        rw [show 5 * acc.length + D + 5 + 1 = 5 * acc.length + D + 6 from by omega]))
  have hall := all_steps_le (fun v ↦ (do
      let f ← foldHiC δ n acc v
      step (decide (f = 0)) : Counted Bool)) (2 ^ acc.length * (5 * acc.length + D + 6) + 2)
    (List.range (2 ^ (n - acc.length))) fun v _ ↦ by
      have := hF v
      simp only [bind_steps, step_steps]
      omega
  rw [List.length_range] at hall
  have : 2 ^ (n - acc.length) * (2 ^ acc.length * (5 * acc.length + D + 6) + 2 + 1) =
      2 ^ n * (5 * acc.length + D + 6) + 3 * 2 ^ (n - acc.length) := by
    rw [show 2 ^ acc.length * (5 * acc.length + D + 6) + 2 + 1 =
      2 ^ acc.length * (5 * acc.length + D + 6) + 3 from rfl, Nat.mul_add, ← Nat.mul_assoc, hpow,
      Nat.mul_comm (2 ^ (n - acc.length)) 3]
  simp only [zeroOnHiC, bind_steps, range_steps, range_val]
  nlinarith

include hR in
theorem holdsOnC_steps_le (r : KeccakRegion I.toShape) {acc : List E}
    (ha : acc.length ≤ r.logSteps) :
    (holdsOnC I cell r acc).steps ≤ holdsOnPrice Rc r.logSteps acc.length := by
  refine (forallFin_steps_le fun l ↦ zeroOnHiC_steps_le (deltaC_steps_le hR r l) ha).trans ?_
  unfold holdsOnPrice
  have : 2 ^ r.logSteps * (5 * acc.length + (statePrice Rc + segmentPrice + Rc + 5) + 9) ≤
      2 ^ r.logSteps * (5 * acc.length + statePrice Rc + segmentPrice + Rc + 15) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem holdsOnPrice_mono {Rc n a n' a' : ℕ} (hn : n ≤ n') (ha : a ≤ a') :
    holdsOnPrice Rc n a ≤ holdsOnPrice Rc n' a' := by
  unfold holdsOnPrice
  have h2 : 2 ^ n ≤ 2 ^ n' := Nat.pow_le_pow_right (by norm_num) hn
  gcongr

include hR in
theorem auxAtC_steps_le {n : ℕ} (hK : ∀ r ∈ I.keccak, r.logSteps ≤ n) (p : List E) :
    (auxAtC I cell p).steps ≤ n + 20 + holdsOnPrice Rc n n := by
  unfold auxAtC
  split
  · simp only [step_steps]; omega
  · rename_i r h
    have hr := hK r (by simp [h])
    have ha : (p.take (min r.logSteps I.τmax)).length ≤ r.logSteps := by
      rw [List.length_take]; omega
    have := holdsOnC_steps_le hR r ha
    have := holdsOnPrice_mono (Rc := Rc) hr (ha.trans hr)
    simp only [bind_steps, priced_steps, priced_val]
    omega

end
end Recursion.Steps
