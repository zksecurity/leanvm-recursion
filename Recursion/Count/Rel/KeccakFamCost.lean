/-
  Recursion.Count.Rel.KeccakFamCost

  The counted Keccak reduction's states, families and alive predicates within their prices.
-/

module

public import Recursion.Count.Rel.KeccakFam
public import Recursion.Count.Rel.BusCost

/-!
# The Keccak reduction, counted: steps

For a column read in at most `Rq` steps and a bit oracle of at most `B` steps a bit, at `P ≤ PB`,
steps on at most `H` bits and lists of at most `L` entries, each counted definition of
`RecursionStatement/Count/Rel/KeccakFam.lean` is within its price (`statesAtC_steps_le`,
`afterRoundC_steps_le`, the families' `…C_steps_le`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front
open Recursion.Doom Recursion.Counted

@[expose] public section

theorem keqAtC_steps_le {L : ℕ} {pt : List E} (h : pt.length ≤ L) (w : ℕ) :
    (keqAtC pt w).steps ≤ eqPrice L := by
  simp only [keqAtC, priced_steps, eqPrice]; omega

theorem getD_lt_steps_le {α : Type} (l : List α) {i n : ℕ} (hi : i < n) (d : α) :
    (getD l i d).steps ≤ n := by
  simp only [getD, priced_steps]; omega

theorem kappaAtC_steps_le (s : E) : (kappaAtC s).steps ≤ 1937 :=
  (sumRange_steps_le (B := 120) fun _ _ ↦ le_refl _).trans (by norm_num)

theorem roundsPrice_le {e : ℕ} (he : e ≤ 12) : roundsPrice e ≤ roundsPrice 12 := by
  unfold roundsPrice
  have := Nat.mul_le_mul_right keccakRoundPrice he
  omega

section States

variable (h : ℕ) {Q : ℕ → Counted K} {Rq : ℕ} (hQ : ∀ n, (Q n).steps ≤ Rq)

include hQ

theorem inStateC_steps_le (m x : ℕ) : (inStateC h Q m x).steps ≤ 25 * (Rq + 2) + 1 :=
  ofFn_steps_le fun l ↦ by
    have := hQ (x + 2 ^ h * (25 * m + l.val))
    simp only [bind_steps, step_steps]
    omega

theorem segStateC_steps_le (m e x : ℕ) (he : e ≤ 12) :
    (segStateC h Q m e x).steps ≤ 25 * (Rq + 2) + 1 + roundsPrice 12 := by
  have := inStateC_steps_le h hQ m x
  have := roundsPrice_le he
  simp only [segStateC, bind_steps, priced_steps]
  omega

theorem statesAtC_steps_le (d m x j : ℕ) : (statesAtC h Q d m x j).steps ≤ stBitPrice Rq := by
  have := segStateC_steps_le h hQ m (12 - d) x (by omega)
  simp only [statesAtC, bind_steps, step_steps, stBitPrice]
  omega

theorem laneOutC_steps_le (m l x : ℕ) : (laneOutC h Q m l x).steps ≤ laneOutPrice Rq := by
  have := segStateC_steps_le h hQ m 12 x (le_refl _)
  simp only [laneOutC, bind_steps, priced_steps, laneOutPrice]
  omega

end States

section Rounds

variable {f : ℕ → Counted Bool} {B : ℕ} (hf : ∀ p, (f p).steps ≤ B)

include hf

theorem colBC_steps_le (x z : ℕ) : (colBC f x z).steps ≤ 5 * B + 10 := by
  have := hf (64 * x + z); have := hf (64 * (x + 5) + z); have := hf (64 * (x + 10) + z)
  have := hf (64 * (x + 15) + z); have := hf (64 * (x + 20) + z)
  simp only [colBC, bind_steps, priced_steps]
  omega

theorem thetaBC_steps_le (p : ℕ) : (thetaBC f p).steps ≤ 11 * B + 30 := by
  have := hf p
  have := colBC_steps_le hf ((p / 64 % 5 + 4) % 5) (p % 64)
  have := colBC_steps_le hf ((p / 64 % 5 + 1) % 5) ((p % 64 + 63) % 64)
  simp only [thetaBC, bind_steps, priced_steps]
  omega

theorem LbC_steps_le (j : ℕ) : (LbC f j).steps ≤ lbPrice B := by
  have := thetaBC_steps_le hf (rhoPiSrc j)
  simp only [LbC, bind_steps, tick_steps, lbPrice]
  omega

theorem roundBC_steps_le (rc : UInt64) (j : ℕ) : (roundBC rc f j).steps ≤ roundBitPrice B := by
  have := LbC_steps_le hf j
  have := LbC_steps_le hf (keccakAlong j 1)
  have := LbC_steps_le hf (keccakAlong j 2)
  simp only [roundBC, bind_steps, priced_steps, roundBitPrice]
  omega

end Rounds

section Bits

variable {T : BitsC} {B : ℕ} (hT : ∀ m x j, (T m x j).steps ≤ B)

include hT

theorem afterRoundC_steps_le (stp m x j : ℕ) :
    (afterRoundC T stp m x j).steps ≤ roundBitPrice B :=
  roundBC_steps_le (fun p ↦ hT m x p) _ j

theorem stAtC_steps_le {P PB : ℕ} (hP : P ≤ PB) (z i j : ℕ) :
    (stAtC T P z i j).steps ≤ packBitPrice B PB := by
  have := hT (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) j
  simp only [stAtC, bind_steps, tick_steps, packBitPrice]
  omega

end Bits

/-! ## The families -/

section Fam

variable {T : BitsC} {B : ℕ} (hT : ∀ m x j, (T m x j).steps ≤ B) {P PB L : ℕ} (hP : P ≤ PB)
  (s : E)

include hT hP

theorem shat0C_steps_le (z j : ℕ) : (shat0C T P s z j).steps ≤ shat0Price B PB := by
  refine (sumRange_steps_le (B := 120 + lbPrice (packBitPrice B PB) + 2) fun i _ ↦ ?_).trans
    (by unfold shat0Price; omega)
  have := LbC_steps_le (stAtC_steps_le hT hP z i) j
  simp only [bind_steps, embEvalC, priced_steps]
  omega

theorem shatC_steps_le (j : ℕ) {c : List E} (hc : c.length ≤ L) :
    (shatC T P s j c).steps ≤ shatPrice B PB L := by
  refine (sumRange_steps_le (B := eqPrice L + shat0Price B PB + 1) fun z _ ↦ ?_).trans ?_
  · have := keqAtC_steps_le hc z
    have := shat0C_steps_le hT hP s z j
    simp only [bind_steps, priced_steps]
    omega
  · unfold shatPrice
    have := pow_le_pow_two (show P + 1 ≤ PB + 1 by omega)
    exact Nat.add_le_add_right (Nat.mul_le_mul this (by omega)) 1

theorem gtC_steps_le (w : List E) {c : List E} (hc : c.length ≤ L) :
    (gtC T P s w c).steps ≤ gtPrice B PB L := by
  have h1 := kappaAtC_steps_le s
  have h2 : (sumRange 1600 fun j ↦ (do
      let wj ← getD w j 0
      let a ← shatC T P s j c
      let b ← shatC T P s (keccakAlong j 1) c
      let d ← shatC T P s (keccakAlong j 2) c
      priced 15 (wj * ((kappaAtC s).val * a + ((kappaAtC s).val + b) * d)) : Counted E)).steps ≤
      1600 * (1601 + 3 * shatPrice B PB L + 16) + 1 := by
    refine (sumRange_steps_le (B := 1601 + 3 * shatPrice B PB L + 15) fun j hj ↦ ?_).trans
      (by omega)
    have := getD_lt_steps_le w (show j < 1601 by omega) 0
    have := shatC_steps_le hT hP s j hc
    have := shatC_steps_le hT hP s (keccakAlong j 1) hc
    have := shatC_steps_le hT hP s (keccakAlong j 2) hc
    simp only [bind_steps, priced_steps]
    omega
  simp only [gtC, bind_steps]
  unfold gtPrice
  omega

theorem fpC_steps_le (w : List E) {r acc : List E} (hr : r.length ≤ L) (ha : acc.length ≤ L)
    (hPL : PB + 1 ≤ L) : (fpC T P s w r acc).steps ≤ fpPrice B PB L := by
  have h1 : (Counted.drop acc.length r).steps ≤ L + 1 := by
    simp only [drop_steps]; omega
  have hd : (Counted.drop acc.length r).val.length ≤ L := by
    rw [drop_val, List.length_drop]; omega
  have h2 : ∀ rd : List E, rd.length ≤ L →
      (sumRange (2 ^ (P + 1 - acc.length)) fun z ↦ (do
        let e ← keqAtC rd z
        let pt ← priced (P + 2 + acc.length) (acc ++ bitsE z (P + 1 - acc.length))
        let g ← gtC T P s w pt
        priced 1 (e * g) : Counted E)).steps ≤
        2 ^ (PB + 1) * (eqPrice L + (PB + 2 + L) + gtPrice B PB L + 2) + 1 := fun rd hrd ↦ by
    refine (sumRange_steps_le (B := eqPrice L + (PB + 2 + L) + gtPrice B PB L + 1) fun z _ ↦ ?_).trans
      ?_
    · have := keqAtC_steps_le hrd z
      have := gtC_steps_le hT hP s w (L := L) (c := acc ++ bitsE z (P + 1 - acc.length))
        (by rw [List.length_append, bitsE_length]; omega)
      simp only [bind_steps, priced_steps, priced_val]
      omega
    · have := pow_le_pow_two (show P + 1 - acc.length ≤ PB + 1 by omega)
      exact Nat.add_le_add_right (Nat.mul_le_mul this (by omega)) 1
  have := h2 _ hd
  simp only [fpC, bind_steps]
  unfold fpPrice
  omega

theorem tkC_steps_le {c p : List E} (hc : c.length ≤ L) (hp : p.length ≤ L) (k : ℕ) :
    (tkC T P s c k p).steps ≤ tkPrice B PB L :=
  (sumRange_steps_le (B := eqPrice L + shatPrice B PB L + 3) fun j _ ↦ by
    have := keqAtC_steps_le hp j
    have := shatC_steps_le hT hP s (keccakAlong j k) hc
    simp only [bind_steps, priced_steps]
    omega).trans (by unfold tkPrice; omega)

omit hT hP in
theorem wtC_steps_le (w : List E) {p : List E} (hp : p.length ≤ L) : (wtC w p).steps ≤ wtPrice L :=
  (sumRange_steps_le (B := eqPrice L + 1601 + 1) fun j hj ↦ by
    have := keqAtC_steps_le hp j
    have := getD_lt_steps_le w (show j < 1601 by omega) 0
    simp only [bind_steps, priced_steps]
    omega).trans (by unfold wtPrice; omega)

theorem phiC_steps_le (w : List E) {c p : List E} (hc : c.length ≤ L) (hp : p.length ≤ L) :
    (phiC T P s w c p).steps ≤ phiPrice B PB L := by
  have := wtC_steps_le w hp
  have := kappaAtC_steps_le s
  have := tkC_steps_le hT hP s hc hp 0
  have := tkC_steps_le hT hP s hc hp 1
  have := tkC_steps_le hT hP s hc hp 2
  simp only [phiC, bind_steps, priced_steps]
  unfold phiPrice
  omega

theorem fxC_steps_le (w : List E) {c acc : List E} (hc : c.length ≤ L) (ha : acc.length ≤ L)
    (h11 : 11 ≤ L) (scale : E) : (fxC T P s w c scale acc).steps ≤ fxPrice B PB L := by
  have h1 : (sumRange (2 ^ (11 - acc.length)) fun u ↦ (do
      let pt ← priced (12 + acc.length) (acc ++ bitsE u (11 - acc.length))
      phiC T P s w c pt : Counted E)).steps ≤ 2 ^ 11 * (12 + L + phiPrice B PB L + 1) + 1 := by
    refine (sumRange_steps_le (B := 12 + L + phiPrice B PB L) fun u _ ↦ ?_).trans ?_
    · have := phiC_steps_le hT hP s w (L := L) hc (p := acc ++ bitsE u (11 - acc.length))
        (by rw [List.length_append, bitsE_length]; omega)
      simp only [bind_steps, priced_steps, priced_val]
      omega
    · have := pow_le_pow_two (show 11 - acc.length ≤ 11 by omega)
      exact Nat.add_le_add_right (Nat.mul_le_mul this (le_refl _)) 1
  simp only [fxC, bind_steps, priced_steps]
  unfold fxPrice
  omega

theorem gEvalC_steps_le {point : List E} (hpt : point.length ≤ L) (w : List E) :
    (gEvalC T P s point w).steps ≤ gEvalPrice B PB L := by
  have h1 := kappaAtC_steps_le s
  have h2 : (sumRange (2 ^ (P + 1)) fun z ↦ (do
      let e ← keqAtC point z
      let v ← sumRange 1600 fun j ↦ do
        let wj ← getD w j 0
        let a ← shat0C T P s z j
        let b ← shat0C T P s z (keccakAlong j 1)
        let d ← shat0C T P s z (keccakAlong j 2)
        priced 15 (wj * ((kappaAtC s).val * a + ((kappaAtC s).val + b) * d))
      priced 1 (e * v) : Counted E)).steps ≤
      2 ^ (PB + 1) * (eqPrice L + (1600 * (1601 + 3 * shat0Price B PB + 16) + 1) + 2) + 1 := by
    refine (sumRange_steps_le
      (B := eqPrice L + (1600 * (1601 + 3 * shat0Price B PB + 16) + 1) + 1) fun z _ ↦ ?_).trans ?_
    · have := keqAtC_steps_le hpt z
      have : (sumRange 1600 fun j ↦ (do
          let wj ← getD w j 0
          let a ← shat0C T P s z j
          let b ← shat0C T P s z (keccakAlong j 1)
          let d ← shat0C T P s z (keccakAlong j 2)
          priced 15 (wj * ((kappaAtC s).val * a + ((kappaAtC s).val + b) * d)) : Counted E)).steps ≤
          1600 * (1601 + 3 * shat0Price B PB + 16) + 1 :=
        (sumRange_steps_le (B := 1601 + 3 * shat0Price B PB + 15) fun j hj ↦ by
          have := getD_lt_steps_le w (show j < 1601 by omega) 0
          have := shat0C_steps_le hT hP s z j
          have := shat0C_steps_le hT hP s z (keccakAlong j 1)
          have := shat0C_steps_le hT hP s z (keccakAlong j 2)
          simp only [bind_steps, priced_steps]
          omega).trans (by omega)
      simp only [bind_steps, priced_steps]
      omega
    · have := pow_le_pow_two (show P + 1 ≤ PB + 1 by omega)
      exact Nat.add_le_add_right (Nat.mul_le_mul this (le_refl _)) 1
  simp only [gEvalC, bind_steps]
  unfold gEvalPrice
  omega

omit s in
theorem claimTrueC_steps_le (c : KeccakClaim) (hc : c.point.length ≤ L) :
    (claimTrueC T P c).steps ≤ claimTruePrice B PB L := by
  have h1 : (claimSumC T P c.point c.mu c.weights).steps ≤
      2 ^ (PB + 1) * (eqPrice L + (16 * (17 + (1600 * (1601 + packBitPrice B PB + 3) + 1) + 2) + 1) +
        2) + 1 := by
    refine (sumRange_steps_le (B := eqPrice L + (16 * (17 + (1600 * (1601 + packBitPrice B PB + 3) +
      1) + 2) + 1) + 1) fun z _ ↦ ?_).trans ?_
    · have := keqAtC_steps_le hc z
      have : (sumRange 16 fun i ↦ (do
          let m ← getD c.mu i 0
          let u ← sumRange 1600 fun j ↦ do
            let wj ← getD c.weights j 0
            let b ← stAtC T P z i j
            priced 2 (wj * bitE b)
          priced 1 (m * u) : Counted E)).steps ≤
          16 * (17 + (1600 * (1601 + packBitPrice B PB + 3) + 1) + 2) + 1 :=
        (sumRange_steps_le (B := 17 + (1600 * (1601 + packBitPrice B PB + 3) + 1) + 1) fun i hi ↦ by
          have := getD_lt_steps_le c.mu (show i < 17 by omega) 0
          have : (sumRange 1600 fun j ↦ (do
              let wj ← getD c.weights j 0
              let b ← stAtC T P z i j
              priced 2 (wj * bitE b) : Counted E)).steps ≤
              1600 * (1601 + packBitPrice B PB + 3) + 1 :=
            (sumRange_steps_le (B := 1601 + packBitPrice B PB + 2) fun j hj ↦ by
              have := getD_lt_steps_le c.weights (show j < 1601 by omega) 0
              have := stAtC_steps_le hT hP z i j
              simp only [bind_steps, priced_steps]
              omega).trans (by omega)
          simp only [bind_steps, priced_steps]
          omega).trans (by omega)
      simp only [bind_steps, priced_steps]
      omega
    · have := pow_le_pow_two (show P + 1 ≤ PB + 1 by omega)
      exact Nat.add_le_add_right (Nat.mul_le_mul this (le_refl _)) 1
  simp only [claimTrueC, bind_steps, step_steps]
  unfold claimTruePrice
  omega

end Fam

theorem cubeSumC_steps_le {φ : List E → Counted E} {Φ L : ℕ} (n : ℕ) {acc : List E}
    (ha : acc.length ≤ L) (hφ : ∀ pt, pt.length ≤ L → (φ pt).steps ≤ Φ) (hn : n ≤ L) :
    (cubeSumC φ n acc).steps ≤ cubePrice L n Φ := by
  refine (sumRange_steps_le (B := n + 1 + L + Φ) fun u _ ↦ ?_).trans ?_
  · have := hφ (acc ++ bitsE u (n - acc.length)) (by rw [List.length_append, bitsE_length]; omega)
    simp only [bind_steps, priced_steps, priced_val]
    omega
  · have := pow_le_pow_two (show n - acc.length ≤ n by omega)
    exact Nat.add_le_add_right (Nat.mul_le_mul this (le_refl _)) 1

theorem stepMleC_steps_le {h H L : ℕ} (hh : h ≤ H) {pt : List E} (hpt : pt.length ≤ L)
    {F : ℕ → Counted K} {Fp : ℕ} (hF : ∀ x, (F x).steps ≤ Fp) :
    (stepMleC h pt F).steps ≤ stepMlePrice H L Fp := by
  refine (sumRange_steps_le (B := eqPrice L + Fp + 2) fun x _ ↦ ?_).trans ?_
  · have := keqAtC_steps_le hpt x
    have := hF x
    simp only [bind_steps, priced_steps]
    omega
  · have := pow_le_pow_two hh
    exact Nat.add_le_add_right (Nat.mul_le_mul this (le_refl _)) 1

theorem woC_steps_le {L : ℕ} (ek fw : List E) {pt : List E} (hpt : pt.length ≤ L) :
    (woC ek fw pt).steps ≤ slotSumPrice L :=
  (sumRange_steps_le (B := eqPrice L + 1700 + 1) fun o _ ↦ by
    have := keqAtC_steps_le hpt o
    simp only [bind_steps, slotWC, priced_steps]
    omega).trans (by unfold slotSumPrice; omega)

theorem wsC_steps_le {L : ℕ} (ek : List E) (claim : KeccakClaim) (z : ℕ) {pt : List E}
    (hpt : pt.length ≤ L) : (wsC ek claim z pt).steps ≤ slotSumPrice L :=
  (sumRange_steps_le (B := eqPrice L + 1700 + 1) fun o _ ↦ by
    have := keqAtC_steps_le hpt o
    simp only [bind_steps, slotWC, priced_steps]
    omega).trans (by unfold slotSumPrice; omega)

theorem muTC_steps_le {L : ℕ} (mu : List E) {pt : List E} (hpt : pt.length ≤ L) :
    (muTC mu pt).steps ≤ muTPrice L :=
  (sumRange_steps_le (B := eqPrice L + 17 + 1) fun i hi ↦ by
    have := keqAtC_steps_le hpt i
    have := getD_lt_steps_le mu (show i < 17 by omega) 0
    simp only [bind_steps, priced_steps]
    omega).trans (by unfold muTPrice; omega)

theorem eqKernelC_steps_le {L : ℕ} {pt : List E} (hpt : pt.length ≤ L) :
    (eqKernelC pt).steps ≤ 3 * 2 ^ L + L + 1 := by
  have := pow_le_pow_two hpt
  simp only [eqKernelC, priced_steps]
  omega

theorem firstWeightsC_steps_le {L : ℕ} {pt : List E} (hpt : pt.length ≤ L) :
    (firstWeightsC pt).steps ≤ 1600 * (3 * 2 ^ L + 80) + 1 := by
  have := pow_le_pow_two hpt
  simp only [firstWeightsC, priced_steps]
  omega

section Col

variable (h : ℕ) {Q : ℕ → Counted K} {Rq : ℕ} (hQ : ∀ n, (Q n).steps ≤ Rq) {H L : ℕ} (hh : h ≤ H)

include hQ hh

theorem qoC_steps_le {inst pt : List E} (hi : inst.length ≤ L) (hpt : pt.length ≤ L) :
    (qoC h Q inst pt).steps ≤ qoPrice Rq H L :=
  (sumRange_steps_le (B := eqPrice L + stepMlePrice H L Rq + 1) fun o _ ↦ by
    have := keqAtC_steps_le hpt o
    have := stepMleC_steps_le hh hi (F := fun x ↦ Q (x + 2 ^ h * o)) fun x ↦ hQ _
    simp only [bind_steps, priced_steps]
    omega).trans (by unfold qoPrice; omega)

theorem foC_steps_le {inst segment lanesPt acc : List E} (hi : inst.length ≤ L)
    (hs : segment.length ≤ L) (hl : lanesPt.length ≤ L) (ha : acc.length ≤ L) (h6 : 6 ≤ L) :
    (foC h Q inst segment lanesPt acc).steps ≤ foPrice Rq H L := by
  have h1 := eqKernelC_steps_le hs
  have h2 := firstWeightsC_steps_le hl
  have h3 := cubeSumC_steps_le (φ := fun pt ↦ (do
      let wo ← woC (eqKernelC segment).val (firstWeightsC lanesPt).val pt
      let qo ← qoC h Q inst pt
      priced 1 (wo * qo) : Counted E)) 6 ha (Φ := slotSumPrice L + qoPrice Rq H L + 1)
    (fun pt hpt ↦ by
      have := woC_steps_le (eqKernelC segment).val (firstWeightsC lanesPt).val hpt
      have := qoC_steps_le h hQ hh hi hpt
      simp only [bind_steps, priced_steps]
      omega) h6
  simp only [foC, bind_steps]
  unfold foPrice weightListsPrice
  omega

omit hh

variable {PB : ℕ} {P : ℕ} (hP : P ≤ PB)

include hP

omit h in
theorem phiIC_steps_le (claim : KeccakClaim) (hc : claim.point.length ≤ L) (i : ℕ) :
    (phiIC Q P claim i).steps ≤ phiIPrice Rq PB L := by
  refine (sumRange_steps_le (B := eqPrice L + (1600 * (1601 + packBitPrice (stBitPrice Rq) PB + 3) +
    1) + 1) fun z _ ↦ ?_).trans ?_
  · have := keqAtC_steps_le hc z
    have : (sumRange 1600 fun j ↦ (do
        let wj ← getD claim.weights j 0
        let b ← stAtC (statesAtC (P + 4) Q 12) P z i j
        priced 2 (wj * bitE b) : Counted E)).steps ≤
        1600 * (1601 + packBitPrice (stBitPrice Rq) PB + 3) + 1 :=
      (sumRange_steps_le (B := 1601 + packBitPrice (stBitPrice Rq) PB + 2) fun j hj ↦ by
        have := getD_lt_steps_le claim.weights (show j < 1601 by omega) 0
        have := stAtC_steps_le (statesAtC_steps_le (P + 4) hQ 12) hP z i j
        simp only [bind_steps, priced_steps]
        omega).trans (by omega)
    simp only [bind_steps, priced_steps]
    omega
  · unfold phiIPrice
    have := pow_le_pow_two (show P + 1 ≤ PB + 1 by omega)
    exact Nat.add_le_add_right (Nat.mul_le_mul this (le_refl _)) 1

omit h in
theorem flC_steps_le (claim : KeccakClaim) (hc : claim.point.length ≤ L) {acc : List E}
    (ha : acc.length ≤ L) (h4 : 4 ≤ L) : (flC Q P claim acc).steps ≤ flPrice Rq PB L :=
  cubeSumC_steps_le 4 ha (fun pt hpt ↦ by
    have := muTC_steps_le claim.mu hpt
    have : (phiTC Q P claim pt).steps ≤ 16 * (eqPrice L + phiIPrice Rq PB L + 2) + 1 :=
      (sumRange_steps_le (B := eqPrice L + phiIPrice Rq PB L + 1) fun i _ ↦ by
        have := keqAtC_steps_le hpt i
        have := phiIC_steps_le hQ hP claim hc i
        simp only [bind_steps, priced_steps]
        omega).trans (by omega)
    simp only [bind_steps, priced_steps]
    omega) h4

omit h in
theorem qsC_steps_le {a : List E} (ha : a.length ≤ L) (z : ℕ) {pt : List E}
    (hpt : pt.length ≤ L) : (qsC Q P a z pt).steps ≤ qsPrice Rq PB L :=
  (sumRange_steps_le (B := eqPrice L + (2 ^ (PB + 4) * (eqPrice L + Rq + 3) + 1) + 1) fun o _ ↦ by
    have := keqAtC_steps_le hpt o
    have : (sliceMleC Q P a o z).steps ≤ 2 ^ (PB + 4) * (eqPrice L + Rq + 3) + 1 :=
      (sumRange_steps_le (B := eqPrice L + Rq + 2) fun x _ ↦ by
        have := keqAtC_steps_le ha x
        have := hQ (x + 2 ^ (P + 4) * o)
        simp only [bind_steps, priced_steps]
        omega).trans (Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_two (by omega))
          (by omega)) 1)
    simp only [bind_steps, priced_steps]
    omega).trans (by unfold qsPrice; omega)

omit h in
theorem fsC_steps_le (claim : KeccakClaim) (hc : claim.point.length ≤ L) {low acc : List E}
    (hlow : low.length + P ≤ L) (ha : acc.length ≤ L) (h6 : 6 ≤ L) :
    (fsC Q P claim low acc).steps ≤ fsPrice Rq PB L := by
  have h1 := eqKernelC_steps_le (L := L) (pt := claim.point.drop P)
    (by rw [List.length_drop]; omega)
  have hA : (priced (low.length + P + 2) (low ++ claim.point.take P)).val.length ≤ L := by
    rw [priced_val, List.length_append, List.length_take]; omega
  have h3 := cubeSumC_steps_le (φ := fun pt ↦ (do
      let m ← muTC claim.mu low
      let v ← sumRange 64 fun z ↦ do
        let ws ← wsC (eqKernelC (claim.point.drop P)).val claim z pt
        let qs ← qsC Q P (priced (low.length + P + 2) (low ++ claim.point.take P)).val z pt
        priced 1 (ws * qs)
      priced 1 (m * v) : Counted E)) 6 ha
    (Φ := muTPrice L + (64 * (slotSumPrice L + qsPrice Rq PB L + 2) + 1) + 1)
    (fun pt hpt ↦ by
      have := muTC_steps_le (L := L) claim.mu (pt := low) (by omega)
      have : (sumRange 64 fun z ↦ (do
          let ws ← wsC (eqKernelC (claim.point.drop P)).val claim z pt
          let qs ← qsC Q P (priced (low.length + P + 2) (low ++ claim.point.take P)).val z pt
          priced 1 (ws * qs) : Counted E)).steps ≤
          64 * (slotSumPrice L + qsPrice Rq PB L + 2) + 1 :=
        (sumRange_steps_le (B := slotSumPrice L + qsPrice Rq PB L + 1) fun z _ ↦ by
          have := wsC_steps_le (eqKernelC (claim.point.drop P)).val claim z hpt
          have := qsC_steps_le hQ hP hA z hpt
          simp only [bind_steps, priced_steps]
          omega).trans (by omega)
      simp only [bind_steps, priced_steps]
      omega) h6
  simp only [fsC, bind_steps, priced_steps]
  unfold fsPrice
  omega

end Col

section Alive

variable (h : ℕ) {Q : ℕ → Counted K} {Rq : ℕ} (hQ : ∀ n, (Q n).steps ≤ Rq) {H L : ℕ} (hh : h ≤ H)

include hQ hh

theorem midMleC_steps_le {inst : List E} (hi : inst.length ≤ L) (l : ℕ) :
    (midMleC h Q inst l).steps ≤ stepMlePrice H L Rq :=
  stepMleC_steps_le hh hi fun _ ↦ hQ _

theorem openTrueC_steps_le {inst segment lanesPt : List E} (hi : inst.length ≤ L)
    (hs : segment.length ≤ L) (hl : lanesPt.length ≤ L) (committed : E) :
    (openTrueC h Q inst segment lanesPt committed).steps ≤ openTruePrice Rq H L := by
  have h1 := keqAtC_steps_le hs 0
  have h2 : (sumRange 25 fun l ↦ (do
      let e ← keqAtC lanesPt l
      let m ← midMleC h Q inst l
      priced 1 (e * m) : Counted E)).steps ≤ 25 * (eqPrice L + stepMlePrice H L Rq + 2) + 1 :=
    (sumRange_steps_le (B := eqPrice L + stepMlePrice H L Rq + 1) fun l _ ↦ by
      have := keqAtC_steps_le hl l
      have := midMleC_steps_le h hQ hh hi l
      simp only [bind_steps, priced_steps]
      omega).trans (by omega)
  simp only [openTrueC, bind_steps, step_steps]
  unfold openTruePrice
  omega

theorem colTrueC_steps_le (c : ColumnClaim) (hc : c.point.length ≤ L) :
    (colTrueC h Q c).steps ≤ colTruePrice Rq H L := by
  unfold colTrueC colTruePrice
  simp only [bind_steps, priced_steps, priced_val]
  by_cases ht : (decide (c.column = qkeccak) && decide (c.point.length = h + 6)) = true
  · simp only [ht, ↓reduceIte]
    have : (sumRange (2 ^ (h + 6)) fun n ↦ (do
        let e ← keqAtC c.point n
        let w ← Q n
        priced 2 (e * ofK w) : Counted E)).steps ≤ 2 ^ (H + 6) * (eqPrice L + Rq + 3) + 1 :=
      (sumRange_steps_le (B := eqPrice L + Rq + 2) fun n _ ↦ by
        have := keqAtC_steps_le hc n
        have := hQ n
        simp only [bind_steps, priced_steps]
        omega).trans (Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_two (by omega))
          (le_refl _)) 1)
    simp only [bind_steps, step_steps]
    omega
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, step_steps]; omega

theorem startDeltaC_steps_le {inst : List E} (hi : inst.length ≤ L) (output : List E) (u : ℕ) :
    (startDeltaC h Q inst output u).steps ≤ startDeltaPrice Rq H L := by
  have h1 := stepMleC_steps_le hh hi (fun x ↦ laneOutC_steps_le h hQ 0 (u / 2) x)
  have h2 := stepMleC_steps_le hh hi (fun x ↦ laneOutC_steps_le h hQ 1 (u / 2) x)
  have h3 := midMleC_steps_le h hQ hh hi (u / 2)
  unfold startDeltaC startDeltaPrice
  simp only [bind_steps, tick_steps]
  split
  · split
    · simp only [bind_steps, priced_steps]; omega
    · rename_i hu _
      have := getD_lt_steps_le output (show u / 2 < 26 by omega) 0
      simp only [bind_steps, priced_steps]; omega
  · simp only [step_steps]; omega

end Alive

theorem zeroOnC_steps_le {δ : ℕ → Counted E} {D L : ℕ} (hδ : ∀ x, (δ x).steps ≤ D) {acc : List E}
    (ha : acc.length ≤ L) (n : ℕ) : (zeroOnC δ acc n).steps ≤ zeroOnPrice L n D := by
  have hF : ∀ v, (foldTC δ acc v).steps ≤ 2 ^ L * (eqPrice L + D + 2) + 1 := fun v ↦
    (sumRange_steps_le (B := eqPrice L + D + 1) fun w _ ↦ by
      have := keqAtC_steps_le ha w
      have := hδ (w + 2 ^ acc.length * v)
      simp only [bind_steps, priced_steps]
      omega).trans (Nat.add_le_add_right (Nat.mul_le_mul (pow_le_pow_two ha) (le_refl _)) 1)
  have hall := all_steps_le (fun v ↦ (do
      let f ← foldTC δ acc v
      step (decide (f = 0)) : Counted Bool)) (2 ^ L * (eqPrice L + D + 2) + 1 + 1)
    (List.range (2 ^ (n - acc.length))) fun v _ ↦ by
      have := hF v
      simp only [bind_steps, step_steps]
      omega
  rw [List.length_range] at hall
  have hp := pow_le_pow_two (show n - acc.length ≤ n by omega)
  have := Nat.mul_le_mul_right (2 ^ L * (eqPrice L + D + 2) + 1 + 1 + 1) hp
  simp only [zeroOnC, bind_steps, range_steps, range_val]
  unfold zeroOnPrice
  rw [show 2 ^ L * (eqPrice L + D + 2) + 1 + 2 = 2 ^ L * (eqPrice L + D + 2) + 1 + 1 + 1 from rfl]
  omega

end
end Recursion.Steps
