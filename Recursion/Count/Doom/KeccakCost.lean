/-
  Recursion.Count.Doom.KeccakCost

  The counted Keccak reduction and ring switching within their constants.
-/

module

public import Recursion.Count.Doom.Keccak
public import Recursion.Count.Doom.PubCost
public import Recursion.Count.Rel.Ring
public import Recursion.Count.Rel.KeccakFamCost

/-!
# The Keccak reduction's steps

Over candidates of a history within `Cs` steps and at most `M` (`HistCandsWithin`), and alive
predicates of at most `R + 8` steps per candidate, `doomedB` is within `Cs + M·(R + 10) + 1`,
and each definition of `RecursionStatement/Count/Doom/Keccak.lean` within `D + j·S`,
`D = N + 3 + Cs + M·(R + 10)`, `S = 3N + 4`; a recursion through a sequence that reads an event
keeps its constant. The reduction's families and alive predicates on a candidate are within
`KF` (`KFam`, `KAlive`; `keccakFamPrice` at leanISA's sizes), each nested predicate adding `KF`
to `R`, a test of a family's value at most `101` more (`famTest_le`). The length tests are
within the phase's additive constant: a layer's at most `PB + 1800` (`claimShapePrice_le`), the
slot weights' test at most `P + 80000` (`slotTestPrice_le`), the Keccak phase's at most
`200000`.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open Recursion.Doom
open Recursion.Counted

@[expose] public section

variable {N Lw : ℕ}

theorem consumes_verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaim) :
    Consumes (CV.verifyKeccakLayerC logSteps step claim) :=
  consumes_of_ne_ret fun _ h ↦ by rw [CV.erase_verifyKeccakLayerC] at h; cases h

theorem andThen_le {x : Counted Bool} {n : ℕ} (hx : x.steps ≤ n) (b : Bool) :
    (Steps.andThen 1 b x).steps ≤ n + 2 := by
  have := andThen_steps_le 1 b x; omega

section Generic

variable {β : Type} {cl : List Ev → Counted (List β)} {Cs M R : ℕ}
  (hcl : HistCandsWithin N Lw Cs M cl)

include hcl

theorem doomedB_le {a : β → Counted Bool} (ha : ∀ q, (a q).steps ≤ R + 8) :
    PredWithin N Lw (Cs + M * (R + 10) + 1) (Steps.doomedB cl a) := fun h hg ↦ by
  have hc := hcl h hg
  have := all_steps_le (fun q ↦ do
    let b ← a q
    step (!b)) (R + 9) (cl h).val fun q _ ↦ by
      simp only [bind_steps, step_steps]
      have := ha q
      omega
  have : (cl h).val.length * (R + 9 + 1) ≤ M * (R + 10) := Nat.mul_le_mul hc.2 (by omega)
  simp only [Steps.doomedB, bind_steps]
  omega

theorem doomReadNB_le {a : β → Counted Bool} (ha : ∀ q, (a q).steps ≤ R + 8) :
    ∀ n, Within N Lw (N + 3 + Cs + M * (R + 10) + 2 * (3 * N + 4)) (Steps.doomReadNB cl a n)
  | 0 => bindB_le_consumes walk_readScalar consumes_readScalar
      (readB_le (fun _ ↦ doomedB_le hcl ha) (le_refl _))
      (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by unfold doomK; omega)
  | n + 1 => bindB_le_consumes walk_readScalar consumes_readScalar
      (readB_le (fun _ ↦ doomedB_le hcl ha) (le_refl _))
      (fun _ ↦ bindB_le (walk_readScalars _) (C := N + 3 + Cs + M * (R + 10) + 3 * (3 * N + 4))
        (doomReadNB_le ha n)
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by unfold doomK; omega)

theorem kReadNB_le {a : β → Counted Bool} (ha : ∀ q, (a q).steps ≤ R + 8) :
    ∀ n, Within N Lw (N + 3 + Cs + M * (R + 10) + 2 * (3 * N + 4)) (Steps.kReadNB cl a n)
  | 0 => noneB_le (by omega)
  | n + 1 => doomReadNB_le hcl ha n

theorem roundKB_le {a : β → Counted Bool} (ha : ∀ q, (a q).steps ≤ R + 8) (count : ℕ)
    (eq : Option E) :
    Within N Lw (N + 3 + Cs + M * (R + 10) + 3 * (3 * N + 4)) (Steps.roundKB cl a count eq) := by
  cases eq with
  | none =>
    exact bindB_le_consumes walk_readScalar consumes_readScalar
      (readB_le (fun _ ↦ doomedB_le hcl ha) (le_refl _))
      (fun _ ↦ bindB_le (walk_readScalars _) (C := N + 3 + Cs + M * (R + 10) + 3 * (3 * N + 4))
        (kReadNB_le hcl ha _)
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by unfold doomK; omega)
  | some _ =>
    exact bindB_le (walk_readScalars _) (doomReadNB_le hcl ha _) (fun _ ↦ noneB_le (le_refl 1))
      (by omega) (by omega)

theorem doomSampleB_le {a : E → β → Counted Bool} (ha : ∀ c q, (a c q).steps ≤ R + 8) :
    Within N Lw (N + 3 + Cs + M * (R + 10)) (Steps.doomSampleB cl a) :=
  sampleB_le (fun c ↦ doomedB_le hcl (ha c)) (by omega)

theorem doomSampleNB_le {a : List E → β → Counted Bool} (ha : ∀ acc q, (a acc q).steps ≤ R + 8) :
    ∀ n acc, Within N Lw (N + 3 + Cs + M * (R + 10) + (3 * N + 4)) (Steps.doomSampleNB cl a n acc)
  | 0, _ => noneB_le (by omega)
  | n + 1, acc => bindB_le_consumes walk_sampleChallenge consumes_sampleChallenge
      (doomSampleB_le hcl fun c ↦ ha (acc ++ [c]))
      (fun c ↦ bindB_le (walk_sampleChallenges _) (C := N + 3 + Cs + M * (R + 10) + 2 * (3 * N + 4))
        (doomSampleNB_le ha n (acc ++ [c])) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega))
      (by omega) (by unfold doomK; omega)

theorem doomSampleNB_le' {a : List E → β → Counted Bool} {A : ℕ}
    (ha : ∀ acc q, acc.length ≤ A → (a acc q).steps ≤ R + 8) :
    ∀ n acc, acc.length + n ≤ A →
      Within N Lw (N + 3 + Cs + M * (R + 10) + (3 * N + 4)) (Steps.doomSampleNB cl a n acc)
  | 0, _, _ => noneB_le (by omega)
  | n + 1, acc, hn => bindB_le_consumes walk_sampleChallenge consumes_sampleChallenge
      (doomSampleB_le hcl fun c q ↦ ha (acc ++ [c]) q (by simp; omega))
      (fun c ↦ bindB_le (walk_sampleChallenges _) (C := N + 3 + Cs + M * (R + 10) + 2 * (3 * N + 4))
        (doomSampleNB_le' ha n (acc ++ [c]) (by simp; omega)) (fun _ ↦ noneB_le (le_refl 1))
        (by omega) (by omega)) (by omega) (by unfold doomK; omega)

omit hcl in
theorem famTest_le {n : ℕ} {v : Counted E} {F : ℕ} (hv : v.steps + n ≤ F + 101) (t : E → Prop)
    [DecidablePred t] {b : Counted Bool} (hb : b.steps ≤ R + 6) :
    (Steps.famTest n v t b).steps ≤ R + F + 100 + 8 := by
  have := andThen_steps_le n (decide (t v.val)) b
  simp only [Steps.famTest, bind_steps]
  omega

variable {f : β → List E → Counted E} {F A : ℕ}
  (hf : ∀ q acc, acc.length ≤ A → (f q acc).steps ≤ F) {r : β → Counted Bool}
  (hr : ∀ q, (r q).steps ≤ R + 6)

include hf hr

theorem sumcheckKB_le (count : ℕ) (hcount : count ≤ 4) : ∀ n acc claim, acc.length + n ≤ A →
    Within N Lw (N + 3 + Cs + M * (R + F + 100 + 10) + 5 * (3 * N + 4) + 8)
      (Steps.sumcheckKB cl f r count n acc claim)
  | 0, _, _, _ => noneB_le (by omega)
  | n + 1, acc, claim, hn => by
    unfold Steps.sumcheckKB
    refine bindB_le (walk_sumcheckRoundPolyC (by omega) _ _)
      (C₂ := N + 3 + Cs + M * (R + F + 100 + 10) + 3 * (3 * N + 4) + 8)
      (roundKB_le hcl (R := R + F + 100)
        (fun q ↦ famTest_le (by have := hf q acc (by omega); omega) _ (hr q)) count none)
      (fun msg ↦ ?_) (by omega) (by omega)
    have := lenTest_le msg count
    refine iteD_le' _ _ (C₁ := N + 3 + Cs + M * (R + F + 100 + 10) + 3 * (3 * N + 4)) (fun hm ↦ ?_)
      (by omega)
    exact bindB_le_consumes walk_sampleChallenge consumes_sampleChallenge
      (doomSampleB_le hcl (R := R + F + 100) fun c q ↦
        famTest_le (by have := hf q (acc ++ [c]) (by simp; omega); omega) _ (hr q))
      (fun c ↦ bindB_le (walk_sumcheckC (by omega) _ _)
        (C := N + 3 + Cs + M * (R + F + 100 + 10) + 6 * (3 * N + 4) + 8)
        (sumcheckKB_le count hcount n (acc ++ [c]) (polyEval msg c) (by simp; omega))
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by unfold doomK; omega)

theorem packKB_le : ∀ rs acc value scale, acc.length + rs.length ≤ A →
    Within N Lw (N + 3 + Cs + M * (R + F + 100 + 10) + 5 * (3 * N + 4) + 8)
      (Steps.packKB cl f r rs acc value scale)
  | [], _, _, _, _ => noneB_le (by omega)
  | rk :: rs, acc, value, scale, hn => by
    simp only [List.length_cons] at hn
    unfold Steps.packKB
    refine bindB_le (walk_sumcheckRoundPolyC (by omega) _ _)
      (C₂ := N + 3 + Cs + M * (R + F + 100 + 10) + 3 * (3 * N + 4) + 8)
      (roundKB_le hcl (R := R + F + 100)
        (fun q ↦ famTest_le (by have := hf q acc (by omega); omega) _ (hr q)) 3 (some rk))
      (fun msg ↦ ?_) (by omega) (by omega)
    have := lenTest_le msg 3
    refine iteD_le' _ _ (C₁ := N + 3 + Cs + M * (R + F + 100 + 10) + 3 * (3 * N + 4)) (fun hm ↦ ?_)
      (by omega)
    exact bindB_le_consumes walk_sampleChallenge consumes_sampleChallenge
      (doomSampleB_le hcl (R := R + F + 100) fun c q ↦
        famTest_le (by have := hf q (acc ++ [c]) (by simp; omega); omega) _ (hr q))
      (fun c ↦ bindB_le (walk_keccakPackRoundsC _ _ _)
        (C := N + 3 + Cs + M * (R + F + 100 + 10) + 6 * (3 * N + 4) + 8)
        (packKB_le rs (acc ++ [c]) ((1 + rk + c) * polyEval msg c) (scale * (1 + rk + c))
          (by simp; omega))
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by unfold doomK; omega)

end Generic

/-- **The layer families within `KF`**, on a bit oracle of `B` steps a bit, at `P ≤ PB` and
lists of at most `L` entries. -/
structure KFam (B PB L KF : ℕ) : Prop where
  pl : PB + 1 ≤ L
  l11 : 11 ≤ L
  tail : phiPrice B PB L + 3 * tkPrice B PB L ≤ KF
  claim : claimTruePrice (roundBitPrice B) PB L ≤ KF
  gEval : gEvalPrice B PB L ≤ KF
  fp : fpPrice B PB L ≤ KF
  fx : fxPrice B PB L ≤ KF

/-- **The reduction's families and alive predicates within `KF`**, `QKECCAK` read in `Rq` steps
a cell, steps on at most `H` bits. -/
structure KAlive (Rq PB H L KF : ℕ) : Prop where
  fam : KFam (stBitPrice Rq) PB L KF
  claim0 : claimTruePrice (stBitPrice Rq) PB L ≤ KF
  fl : flPrice Rq PB L ≤ KF
  fs : fsPrice Rq PB L ≤ KF
  fo : foPrice Rq H L ≤ KF
  openT : openTruePrice Rq H L ≤ KF
  colT : colTruePrice Rq H L + 2 ≤ KF
  zero : zeroOnPrice L 6 (startDeltaPrice Rq H L) ≤ KF
  ph : PB + 4 ≤ H
  pl10 : PB + 10 ≤ L

theorem claimShapePrice_le {P PB : ℕ} (hP : P ≤ PB) (c : KeccakClaim) :
    claimShapePrice P c ≤ PB + 1650 := by
  unfold claimShapePrice lenTest; omega

theorem slotTestPrice_le {P : ℕ} (claim : KeccakClaim) (hc : claim.point.length = P + 1)
    (hw : claim.weights.length = 1600) {count : ℕ} (hcount : count ≤ 2) (slot row : List E) :
    slotTestPrice (P + 4) claim count slot row ≤ P + 80000 := by
  have h2 : 2 ^ (claim.point.length - (P + 4 - 4)) = 2 := by
    rw [show claim.point.length - (P + 4 - 4) = 1 by omega]; rfl
  have h3 : count * (1600 * (count + 11) + 2) ≤ 2 * (1600 * (2 + 11) + 2) :=
    Nat.mul_le_mul hcount (by omega)
  have h4 : min slot.length 7 * 70 ≤ 7 * 70 := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  unfold slotTestPrice lenTest
  rw [h2]
  omega

section Reduction

variable {β : Type} {cl : List Ev → Counted (List β)} {Cs M R : ℕ}
  (hcl : HistCandsWithin N Lw Cs M cl)

section Layer

variable {r : β → Counted Bool} (hr : ∀ q, (r q).steps ≤ R + 6) {tq : β → BitsC} {B : ℕ}
  (htq : ∀ q m x j, (tq q m x j).steps ≤ B) {P PB L KF : ℕ} (hP : P ≤ PB) (hK : KFam B PB L KF)

include hcl hr htq hP hK

theorem tailKB_le (claim : KeccakClaim) (s : E) (res : E × E × List E) (res2 : List E × E)
    (h1 : res.2.2.length = P + 1) (h2 : res2.1.length = 11) :
    Within N Lw (N + 3 + Cs + M * (R + KF + 100 + 10) + 3 * (3 * N + 4))
      (Steps.tailKB cl r tq P claim s res res2) := by
  have hc : res.2.2.length ≤ L := by have := hK.pl; omega
  have hp : res2.1.length ≤ L := by have := hK.l11; omega
  unfold Steps.tailKB
  have hBP : CV.layerBitPrice res2.1 + 2 * CV.muPrice ≤ 2 ^ 39 := by
    unfold CV.layerBitPrice CV.eqKPrice CV.muPrice; rw [h2]; norm_num
  refine bindB_le (walk_readScalars _)
    (C₂ := N + 3 + Cs + M * (R + KF + 100 + 10) + 2 * (3 * N + 4))
    (doomReadNB_le hcl (R := R + KF + 100) (fun q ↦ famTest_le
      (by have := (phiC_steps_le (htq q) hP s claim.weights hc hp).trans
            (by have := hK.tail; omega : _ ≤ KF); omega) _
      (hr q)) _) (fun t ↦ ?_) (by omega) (by omega)
  refine bindB_le (walk_require _ hBP) (C₂ := N + 3 + Cs + M * (R + KF + 100 + 10) + (3 * N + 4))
    (noneB_le (le_refl 1))
    (fun _ ↦ bindB_le walk_sampleChallenge (doomSampleB_le hcl (R := R + KF + 100) fun b q ↦ ?_)
      (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by omega)
  have := tkC_steps_le (htq q) hP s hc hp 0
  have := tkC_steps_le (htq q) hP s hc hp 1
  have := tkC_steps_le (htq q) hP s hc hp 2
  have := hK.tail
  have := andThen_steps_le 20 (decide (t.getD 0 0 + b * (t.getD 1 0 + b * t.getD 2 0) =
    (tkC (tq q) P s res.2.2 0 res2.1).val + b * ((tkC (tq q) P s res.2.2 1 res2.1).val +
      b * (tkC (tq q) P s res.2.2 2 res2.1).val))) (r q)
  have := hr q
  simp only [Steps.tkTest, bind_steps]
  omega

theorem layerKB_le (hP32 : P ≤ 32) (stp : ℕ) (claim : KeccakClaim)
    (hc : claim.point.length = P + 1) (hmu : claim.mu.length = 16) :
    Within N Lw (N + 3 + Cs + M * (R + KF + 100 + 10) + 11 * (3 * N + 4) + (PB + 120))
      (Steps.layerKB cl r tq stp P claim) := by
  have hcL : claim.point.length ≤ L := by have := hK.pl; omega
  have hTP : CV.layerTestPrice (P + 4) claim ≤ 2 ^ 39 := by
    unfold CV.layerTestPrice
    have := CV.eqKPrice_le (n := claim.point.length - (P + 4 - 4)) (by omega)
    omega
  unfold Steps.layerKB
  refine bindB_le (walk_readScalars _)
    (C₂ := N + 3 + Cs + M * (R + KF + 100 + 10) + 10 * (3 * N + 4) + (PB + 120))
    (doomReadNB_le hcl (R := R + KF + 100) (fun q ↦ (andC_steps_le _ _).trans (by
      have := (claimTrueC_steps_le (afterRoundC_steps_le (htq q) stp) hP claim hcL).trans hK.claim
      have := hr q; omega)) _) (fun product ↦ ?_) (by omega) (by omega)
  refine bindB_le (walk_require _ hTP)
    (C₂ := N + 3 + Cs + M * (R + KF + 100 + 10) + 9 * (3 * N + 4) + (PB + 120))
    (noneB_le (le_refl 1)) (fun _ ↦ ?_) (by omega) (by omega)
  have := lenTest_le product 47
  refine iteD_le' _ _ (C₁ := N + 3 + Cs + M * (R + KF + 100 + 10) + 8 * (3 * N + 4) + (PB + 70))
    (fun hpr ↦ ?_) (by omega)
  refine bindB_le walk_sampleChallenge
    (C₂ := N + 3 + Cs + M * (R + KF + 100 + 10) + 7 * (3 * N + 4) + (PB + 70))
    (doomSampleB_le hcl (R := R + KF + 100) fun s q ↦ famTest_le
      (by have := (gEvalC_steps_le (htq q) hP s hcL claim.weights).trans hK.gEval; omega) _
      (hr q))
    (fun s ↦ ?_) (by omega) (by omega)
  refine bindB_le (walk_keccakPackRoundsC _ _ _)
    (C₂ := N + 3 + Cs + M * (R + KF + 100 + 10) + 6 * (3 * N + 4) + (PB + 70))
    (packKB_le hcl (A := L) (fun q acc ha ↦
      (fpC_steps_le (htq q) hP s claim.weights hcL ha hK.pl).trans hK.fp) hr _ _ _ _
      (by simp; exact hcL)) (fun res ↦ ?_) (by omega) (by omega)
  have := lenTest_le res.2.2 (P + 1)
  refine iteD_le' _ _ (C₁ := N + 3 + Cs + M * (R + KF + 100 + 10) + 6 * (3 * N + 4) + 30)
    (fun h1 ↦ ?_) (by omega)
  have hres : res.2.2.length ≤ L := by have := hK.pl; omega
  refine bindB_le (walk_sumcheckC (by norm_num) _ _)
    (C₂ := N + 3 + Cs + M * (R + KF + 100 + 10) + 3 * (3 * N + 4) + 20)
    (sumcheckKB_le hcl (A := 11) (fun q acc ha ↦
      (fxC_steps_le (htq q) hP s claim.weights hres (by have := hK.l11; omega) hK.l11 _).trans
        hK.fx)
      hr 4 (by norm_num) _ _ _ (by simp)) (fun res2 ↦ ?_) (by omega) (by omega)
  have := lenTest_le res2.1 11
  exact iteD_le' _ _ (fun h2 ↦ tailKB_le hcl hr htq hP hK claim s res res2 h1 h2) (by omega)

end Layer

variable {qk : β → ℕ → Counted K} {Rq : ℕ} (hqk : ∀ q n, (qk q n).steps ≤ Rq) {P PB H L KF : ℕ}
  (hP : P ≤ PB) (hA : KAlive Rq PB H L KF)

include hcl hqk hP hA

theorem layersKB_le (hP32 : P ≤ 32) {r : β → Counted Bool} (hr : ∀ q, (r q).steps ≤ R + 6) :
    ∀ n d claim, ClaimShape P claim →
    Within N Lw (N + 3 + Cs + M * (R + KF + 100 + 10) + 12 * (3 * N + 4) + n * (PB + 1800))
      (Steps.layersKB cl r qk P n d claim)
  | 0, _, _, _ => noneB_le (by omega)
  | n + 1, d, claim, hc => by
    rw [Nat.add_mul, Nat.one_mul]
    unfold Steps.layersKB
    exact bindB_le_consumes (walk_verifyKeccakLayerC _ _ ⟨by rw [hc.1], by rw [hc.2.2],
        by rw [hc.2.1]; omega⟩) (consumes_verifyKeccakLayer _ _ _)
      (layerKB_le hcl hr (fun q ↦ statesAtC_steps_le (P + 4) (hqk q) (d + 1)) hP hA.fam hP32 d
        claim hc.2.1 hc.1)
      (fun c ↦ iteD_le' _ _
        (C₁ := N + 3 + Cs + M * (R + KF + 100 + 10) + 12 * (3 * N + 4) + n * (PB + 1800))
        (fun hs ↦ layersKB_le hP32 hr n (d + 1) c hs)
        (by have := claimShapePrice_le hP c; omega)
        (C := N + 3 + Cs + M * (R + KF + 100 + 10) + 12 * (3 * N + 4) + n * (PB + 1800) + PB +
          1651))
      (by omega) (by unfold doomK; omega)

theorem inputKB_le (hP32 : P ≤ 32) {r : β → Counted Bool} (hr : ∀ q, (r q).steps ≤ R + 6)
    (claim : KeccakClaim) (hc : claim.point.length = P + 1) (hw : claim.weights.length = 1600)
    (hmu : claim.mu.length = 16) :
    Within N Lw (N + 3 + Cs + M * (R + KF + 100 + 10) + 9 * (3 * N + 4) + (PB + 80100))
      (Steps.inputKB cl r qk P claim) := by
  have hcL : claim.point.length ≤ L := by have := hA.pl10; omega
  have h6 : 6 ≤ L := by have := hA.pl10; omega
  unfold Steps.inputKB
  have hok : CV.KClaimOK claim := ⟨by rw [hmu], by rw [hw], by rw [hc]; omega⟩
  refine bindB_le (walk_sumcheckC (by norm_num) _ _)
    (C₂ := N + 3 + Cs + M * (R + KF + 100 + 10) + 7 * (3 * N + 4) + (PB + 80100))
    (sumcheckKB_le hcl (A := 4) (fun q acc ha ↦
      (flC_steps_le (hqk q) hP claim hcL (by omega) (by omega)).trans hA.fl) hr 3 (by norm_num)
      _ _ _ (by simp))
    (fun y ↦ ?_) (by omega) (by omega)
  have := lenTest_le y.1 4
  refine iteD_le' _ _ (C₁ := N + 3 + Cs + M * (R + KF + 100 + 10) + 7 * (3 * N + 4) + (PB + 80090))
    (fun hy ↦ ?_) (by omega)
  have hlow : y.1.length + P ≤ L := by have := hA.pl10; omega
  refine bindB_le (walk_keccakOpenC _ hok _ (by decide) _)
    (C₂ := N + 3 + Cs + M * (R + KF + 100 + 10) + 3 * (3 * N + 4) + (PB + 80080))
    (bindB_le (walk_sumcheckC (by norm_num) _ _) (sumcheckKB_le hcl (A := 6) (fun q acc ha ↦
      (fsC_steps_le (hqk q) hP claim hcL hlow (acc := acc) (by omega) h6).trans hA.fs) hr 3
        (by norm_num) _ _ _ (by simp))
      (fun _ ↦ noneB_le (le_refl 1)) (le_refl _) (by omega)) (fun x ↦ ?_) (by omega) (by omega)
  have := slotTestPrice_le claim hc hw (count := keccakSegments) (by decide) x.1 x.2.1
  refine iteD_le' _ _ (C₁ := N + 3 + Cs + M * (R + KF + 100 + 10) + 3 * (3 * N + 4)) (fun hx ↦ ?_)
    (by omega)
  exact bindB_le (walk_readScalars _) (doomReadNB_le hcl (R := R + KF + 100) (fun q ↦ famTest_le
    (by have := (fsC_steps_le (hqk q) hP claim hcL hlow (acc := x.1) (by have := hx.1; omega)
      h6).trans hA.fs; omega) _ (hr q)) _)
    (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)

theorem midKB_le (hP32 : P ≤ 32) {r : β → Counted Bool} (hr : ∀ q, (r q).steps ≤ R + 4)
    (inst segment lanesPt output : List E) (hi : inst.length = P + 4) (hs : segment.length = 1)
    (hl : lanesPt.length = 5) (committed : E) :
    Within N Lw (N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 14 * (3 * N + 4) + (13 * PB + 190000))
      (Steps.midKB cl r qk P inst segment lanesPt output committed) := by
  have hL := hA.pl10
  have hH := hA.ph
  have hiL : inst.length ≤ L := by omega
  unfold Steps.midKB
  have hr1 : ∀ q, (Steps.andC (openTrueC (P + 4) (qk q) inst segment lanesPt committed)
      (r q)).steps ≤ (R + KF) + 6 := fun q ↦ (andC_steps_le _ _).trans (by
    have := (openTrueC_steps_le (P + 4) (hqk q) (show P + 4 ≤ H by omega) (inst := inst)
      (segment := segment) (lanesPt := lanesPt) hiL (by omega) (by omega) committed).trans hA.openT
    have := hr q; omega)
  have hfs : ClaimShape P (firstClaim inst segment lanesPt output committed) :=
    ⟨by simp only [firstClaim, CV.eqKernel_length, List.length_take]
        rw [Nat.min_eq_left (by omega)]; rfl,
      by simp [firstClaim]; omega, by simp only [firstClaim, firstWeights_length]⟩
  have hfok : CV.KClaimOK (firstClaim inst segment lanesPt output committed) :=
    ⟨by rw [hfs.1], by rw [hfs.2.2], by rw [hfs.2.1]; omega⟩
  refine bindB_le (walk_keccakLayersC _ _ hfok)
    (C₂ := N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 12 * (3 * N + 4) + (13 * PB + 189000))
    ((layersKB_le hcl hqk hP hA hP32 hr1 _ _ _ hfs).mono
      (by rw [show R + KF + KF + 100 + 10 = R + 2 * KF + 100 + 10 by omega])) (fun claim ↦ ?_)
    (by omega) (by omega)
  refine iteD_le' _ _
    (C₁ := N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 12 * (3 * N + 4) + (12 * PB + 187000))
    (fun hc ↦ ?_) (by have := claimShapePrice_le hP claim; omega)
  have hcL : claim.point.length ≤ L := by have := hc.2.1; omega
  have hr' : ∀ q, (Steps.andC (claimTrueC (statesAtC (P + 4) (qk q) 12) P claim) (r q)).steps ≤
      (R + KF) + 6 := fun q ↦ (andC_steps_le _ _).trans (by
    have := (claimTrueC_steps_le (statesAtC_steps_le (P + 4) (hqk q) 12) hP claim hcL).trans
      hA.claim0
    have := hr q; omega)
  refine bindB_le (walk_keccakOpenC _ hfok _ (by decide) _)
    (C₂ := N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 11 * (3 * N + 4) + (12 * PB + 186000))
    (bindB_le (walk_sumcheckC (by norm_num) _ _) ((sumcheckKB_le hcl (A := 6) (fun q acc ha ↦
      (foC_steps_le (P + 4) (hqk q) (show P + 4 ≤ H by omega) (segment := segment)
        (lanesPt := lanesPt) (acc := acc) hiL (by omega) (by omega) (by omega) (by omega)).trans
        hA.fo) hr' 3 (by norm_num) _ _ _ (by simp)).mono
        (by rw [show R + KF + KF + 100 + 10 = R + 2 * KF + 100 + 10 by omega]))
      (fun _ ↦ noneB_le (le_refl 1)) (le_refl _) (by omega)) (fun x ↦ ?_) (by omega) (by omega)
  have hfirst : (firstClaim inst segment lanesPt output committed).point.length = P + 1 := by
    simp [firstClaim]; omega
  have := slotTestPrice_le (firstClaim inst segment lanesPt output committed) hfirst
    (by simp only [firstClaim, firstWeights_length]) (count := 1) (by norm_num) x.1 x.2.1
  refine iteD_le' _ _
    (C₁ := N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 11 * (3 * N + 4) + (11 * PB + 105000))
    (fun hx ↦ ?_) (by omega)
  refine bindB_le walk_readScalar
    (C₂ := N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 10 * (3 * N + 4) + (11 * PB + 105000))
    (readB_le (fun _ ↦ (doomedB_le hcl (R := R + 2 * KF + 100) fun q ↦ (famTest_le (F := KF)
      (by have := (foC_steps_le (P + 4) (hqk q) (show P + 4 ≤ H by omega) (segment := segment)
        (lanesPt := lanesPt) (acc := x.1) hiL (by omega) (by omega) (by have := hx.1; omega)
        (by omega)).trans hA.fo; omega) _ (hr' q)).trans (by omega))) (le_refl _))
    (fun word ↦ ?_) (by omega) (by omega)
  have hr3 : ∀ q, (Steps.andC (Counted.all [(⟨qkeccak, inst.take 4 ++ inst.drop 4 ++ x.1, word⟩ :
      ColumnClaim)] fun c ↦ colTrueC (P + 4) (qk q) c) (r q)).steps ≤ (R + KF) + 6 := fun q ↦
    (andC_steps_le _ _).trans (by
      have := all_steps_le (fun c ↦ colTrueC (P + 4) (qk q) c) (colTruePrice Rq H L)
        [(⟨qkeccak, inst.take 4 ++ inst.drop 4 ++ x.1, word⟩ : ColumnClaim)] fun c hc' ↦ by
          rw [List.mem_singleton] at hc'
          subst hc'
          exact colTrueC_steps_le (P + 4) (hqk q) (show P + 4 ≤ H by omega) _ (by
            simp only [List.length_append, List.length_take, List.length_drop]; omega)
      have := hA.colT
      have := hr q
      simp only [List.length_singleton] at *
      omega)
  exact bindB_le (walk_require _ (by norm_num)) (noneB_le (le_refl 1))
    (fun _ ↦ (inputKB_le hcl hqk hP hA hP32 hr3 claim hc.2.1 hc.2.2 hc.1).mono
      (by rw [show R + KF + KF + 100 + 10 = R + 2 * KF + 100 + 10 by omega]))
    (by omega) (by omega)

theorem gkrKB_le (hP32 : P ≤ 32) {r : β → Counted Bool} (hr : ∀ q, (r q).steps ≤ R + 4)
    (inst output : List E)
    (hi : inst.length = P + 4) :
    Within N Lw (N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 18 * (3 * N + 4) + (13 * PB + 190020))
      (Steps.gkrKB cl r qk P inst output) := by
  have hL := hA.pl10
  have hH := hA.ph
  have hiL : inst.length ≤ L := by omega
  have hz : ∀ acc q, acc.length ≤ 6 → (Steps.andC (zeroOnC (startDeltaC (P + 4) (qk q) inst output)
      acc 6) (r q)).steps ≤ (R + 2 * KF + 100) + 8 := fun acc q ha ↦ (andC_steps_le _ _).trans (by
    have := (zeroOnC_steps_le (fun u ↦ startDeltaC_steps_le (P + 4) (hqk q)
      (show P + 4 ≤ H by omega) hiL output u) (L := L) (acc := acc) (by omega) 6).trans hA.zero
    have := hr q; omega)
  unfold Steps.gkrKB
  refine bindB_le (walk_sampleChallenges _)
    (C₂ := N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 16 * (3 * N + 4) + 4 + (13 * PB + 190010))
    (doomSampleNB_le' hcl (R := R + 2 * KF + 100) (A := 6)
      (fun acc q ha ↦ hz ([] ++ acc) q (by simpa)) _ _ (by simp)) (fun segment ↦ ?_)
    (by omega) (by omega)
  have := lenTest_le segment 1
  refine iteD_le' _ _
    (C₁ := N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 16 * (3 * N + 4) + (13 * PB + 190010))
    (fun hs ↦ ?_) (by omega)
  refine bindB_le (walk_sampleChallenges _)
    (C₂ := N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 15 * (3 * N + 4) + (13 * PB + 190010))
    (doomSampleNB_le' hcl (R := R + 2 * KF + 100) (A := 5) (fun acc q ha ↦ hz (segment ++ acc) q
      (by simp; omega)) _ _ (by simp)) (fun lanesPt ↦ ?_) (by omega) (by omega)
  have := lenTest_le lanesPt 5
  refine iteD_le' _ _
    (C₁ := N + 3 + Cs + M * (R + 2 * KF + 100 + 10) + 15 * (3 * N + 4) + (13 * PB + 190000))
    (fun hl ↦ ?_) (by omega)
  refine bindB_le walk_readScalar (readB_le (fun c ↦ doomedB_le hcl (R := R + 2 * KF + 100) fun q ↦
    (andC_steps_le _ _).trans ?_) (le_refl _))
    (fun committed ↦ midKB_le hcl hqk hP hA hP32 hr inst segment lanesPt output hi hs hl committed)
    (by omega) (by omega)
  have := (claimTrueC_steps_le (statesAtC_steps_le (P + 4) (hqk q) 0) hP
    (firstClaim inst segment lanesPt output c) (L := L) (by simp [firstClaim]; omega)).trans
      hA.claim0
  have := andC_steps_le (openTrueC (P + 4) (qk q) inst segment lanesPt c) (r q)
  have := (openTrueC_steps_le (P + 4) (hqk q) (show P + 4 ≤ H by omega) (inst := inst)
    (segment := segment) (lanesPt := lanesPt) hiL (by omega) (by omega) c).trans hA.openT
  have := hr q
  omega

end Reduction

/-- **The Keccak reduction's column claims on a candidate within `keccakRelPrice`.** -/
theorem keccakColC_steps_le (layout : Verifier.Layout) (hμ : layout.stackLog ≤ 30)
    (claims : List ColumnClaim) (hcl : claims.length ≤ 550) (q : Column layout.stackLog) :
    (do
      let cl' ← Counted.filter (fun c ↦ priced 26 (decide (c.column ∉ keccakOutputColumns))) claims
      columnClaimsHoldC layout cl' q : Counted Bool).steps ≤ keccakRelPrice := by
  have h1 := filter_steps_le
    (fun c : ColumnClaim ↦ priced 26 (decide (c.column ∉ keccakOutputColumns))) 26 claims
    fun _ _ ↦ le_refl _
  have h2 := columnClaimsHoldC_steps_le layout hμ
    (Counted.filter (fun c ↦ priced 26 (decide (c.column ∉ keccakOutputColumns))) claims).val
    ((length_filter_val_le _ _).trans hcl) q
  have h3 : claims.length * (26 + 1) ≤ 550 * (26 + 1) := Nat.mul_le_mul_right _ hcl
  simp only [bind_steps]
  unfold keccakRelPrice keccakColPrice
  omega

theorem qkC_steps_le (layout : Verifier.Layout) (q : Column layout.stackLog) (n : ℕ) :
    (qkC layout q n).steps ≤ 169 := by
  simp only [qkC, bind_steps, priced_steps]; omega

theorem kAlive_leanIsa : KAlive 169 26 30 36 keccakFamPrice := by
  refine ⟨⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num,
    by norm_num⟩ <;> unfold keccakFamPrice <;> omega

/-- **The Keccak phase**, within `D + 20·S + 200000`. -/
theorem keccakPhaseKB_le (prog : LeanIsaProgram) (s : Sizes)
    {cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog))} {Cs M : ℕ}
    (hcs : HistCandsWithin N Lw Cs M cs) (hμ : (verifierLayout prog s).stackLog ≤ 30)
    (claims : List ColumnClaim) (hcl : claims.length ≤ 550)
    (hpt : ∀ c ∈ claims, c.point.length ≤ 36) :
    Within N Lw (N + 9 + Cs + M * (keccakRelPrice + 2 * keccakFamPrice + 100 + 10) +
      20 * (3 * N + 4) + 200000) (Steps.keccakPhaseKB prog s cs claims) := by
  have hh : s.τ 5 + 6 ≤ 30 := by
    have := kappa_le_μ prog s (c := keccakCol) not_isVirtual_keccakCol
    rw [← stackLog_verifierLayout] at this
    exact this.trans hμ
  unfold Steps.keccakPhaseKB
  refine iteD_le 1 True (C₁ := N + 7 + Cs + M * (keccakRelPrice + 2 * keccakFamPrice + 100 + 10) +
    20 * (3 * N + 4) + 199990) ?_ (by omega)
  have hlanes : (lanesOf claims).length ≤ 550 := (List.length_filter_le _ _).trans hcl
  have hhd : ((lanesOf claims).headD default).point.length ≤ 36 :=
    CV.headD_point_le fun c hc ↦ hpt c (List.mem_of_mem_filter hc)
  have hLP : 30 * claims.length + 30 + (lanesOf claims).length *
      (((lanesOf claims).headD default).point.length + 30) + 60 ≤ 2 ^ 39 := by
    have : (lanesOf claims).length * (((lanesOf claims).headD default).point.length + 30) ≤
      550 * 66 := Nat.mul_le_mul hlanes (by omega)
    omega
  refine bindB_le (walk_require _ hLP)
    (C₂ := N + 7 + Cs + M * (keccakRelPrice + 2 * keccakFamPrice + 100 + 10) +
    19 * (3 * N + 4) + 199990) (noneB_le (le_refl 1)) (fun _ ↦ ?_) (by omega) (by omega)
  have := lenTest_le ((lanesOf claims).headD default).point (s.τ 5 - 4 + 4)
  have := lenTest_le ((lanesOf claims).map (·.value)) 25
  refine iteD_le' _ _ (C₁ := N + 5 + Cs + M * (keccakRelPrice + 2 * keccakFamPrice + 100 + 10) +
    19 * (3 * N + 4) + 199940) (fun hi ↦ ?_) (by omega)
  refine iteD_le' _ _ (C₁ := N + 3 + Cs + M * (keccakRelPrice + 2 * keccakFamPrice + 100 + 10) +
    19 * (3 * N + 4) + 199900) (fun ho ↦ ?_) (by omega)
  have hg := gkrKB_le hcs (R := keccakRelPrice) (r := fun q ↦ (do
      let cl' ← Counted.filter (fun c ↦ priced 26 (decide (c.column ∉ keccakOutputColumns))) claims
      columnClaimsHoldC (verifierLayout prog s) cl' q : Counted Bool))
    (fun q n ↦ qkC_steps_le (verifierLayout prog s) q n) (P := s.τ 5 - 4) (by omega)
    kAlive_leanIsa (by omega)
    (fun q ↦ (keccakColC_steps_le (verifierLayout prog s) hμ claims hcl q).trans (by omega))
    ((lanesOf claims).headD default).point ((lanesOf claims).map (·.value)) hi
  exact bindB_le (walk_verifyKeccakC _ (by omega) (by omega)) hg (fun _ ↦ noneB_le (le_refl 1))
    (by omega) (by omega)

/-- **Ring switching's coefficients**: `64`. -/
theorem ringSwitchD_length {sv : List E} {l : List Ev} {y : E × List E}
    (h : (ringSwitchD sv).after l = some (.ret y)) : y.2.length = 64 := by
  have hr := returns_of_after _ _ h
  unfold ringSwitchD at hr
  obtain ⟨ch, -, hr⟩ := VerifierProgram.returns_bind hr
  rw [VerifierProgram.returns_ret hr]
  simp only [ringCoefficients, List.length_map, List.length_range, kBits]

section Ring

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  {cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog))} {Cs M : ℕ}
  (hcs : HistCandsWithin N Lw Cs M cs) (hμ : (verifierLayout prog s).stackLog ≤ 30)

include hcs hμ

theorem ringB_le (cl : List ColumnClaim) (hcl : cl.length ≤ 550) (pt sv : List E) :
    Within N Lw (N + 3 + Cs + M * (keccakRelPrice + 10) + 2 * (3 * N + 4) + 110)
      (Steps.ringB prog s cs cl pt sv) := by
  have hh : s.τ 5 + 6 ≤ 30 := by
    have := kappa_le_μ prog s (c := keccakCol) not_isVirtual_keccakCol
    rw [← stackLog_verifierLayout] at this
    exact this.trans hμ
  have := lenTest_le pt (s.τ 5 + 6)
  have := lenTest_le sv 64
  refine iteD_le' _ _ (fun hc ↦ bindB_le (walk_sampleChallenges _) (doomSampleNB_le hcs
    (R := keccakRelPrice)
    (fun acc q ↦ (ringAliveC_steps_le (verifierLayout prog s) hμ cl hcl hh (by omega) sv acc
      q).trans (by unfold keccakRelPrice; omega)) _ _)
    (fun _ ↦ noneB_le (le_refl 1)) (le_refl _) (by omega)) (by omega)

theorem ringPartB_le
    {dS : List ColumnClaim → E × List E × List E → List Ev → List Ev → Counted Bool}
    {CS : ℕ} (hS : ∀ cl y, cl.length ≤ 550 → y.2.2.length ≤ 64 → Within N Lw CS (dS cl y))
    (hCS : 2 * N + 117 + Cs + M * (keccakRelPrice + 10) + 2 * (3 * N + 4) ≤ CS)
    (cl : List ColumnClaim) (hcl : cl.length ≤ 550) (pt sv : List E) (hsv : sv.length ≤ 64) :
    Within N Lw (CS + (3 * N + 4)) (Steps.ringPartB prog s ρ cs dS cl pt sv) :=
  bindB_le_ret (walk_ringSwitchDC hsv)
    (frameB_le (stackShapeB_le _ _) (ringB_le prog s hcs hμ cl hcl pt sv) (le_refl _))
    (fun y _ _ hy ↦ hS cl _ hcl (by
      rw [show (CV.ringSwitchDC sv).erase = Steps.ringSwitchD sv from Erases.eq] at hy
      rw [ringSwitchD_length hy])) (by omega) (le_refl _)

/-- **The Keccak phase and ring switching**, followed by `dS`. -/
theorem keccakPartB_le
    {dS : List ColumnClaim → E × List E × List E → List Ev → List Ev → Counted Bool}
    {CS : ℕ} (hS : ∀ cl y, cl.length ≤ 550 → y.2.2.length ≤ 64 → Within N Lw CS (dS cl y))
    (hCS : 2 * N + 200600 + Cs + M * (keccakRelPrice + 2 * keccakFamPrice + 100 + 10) +
      21 * (3 * N + 4) ≤ CS)
    (cl : List ColumnClaim) (hcl : cl.length ≤ 548) (hpt : ∀ c ∈ cl, c.point.length ≤ 36) :
    Within N Lw (CS + 3 * (3 * N + 4) + 560) (Steps.keccakPartB prog s ρ cs dS cl) := by
  unfold Steps.keccakPartB
  exact bindB_le_ret (walk_keccakPhaseClaimsC _ hcl hpt) (C₂ := CS + 2 * (3 * N + 4) + 560)
    (frameB_le (stackShapeB_le _ _) (keccakPhaseKB_le prog s hcs hμ cl (by omega) hpt) (le_refl _))
    (fun r l₁ hl₁ ha ↦ iteD_le' _ _ (C₁ := CS + (3 * N + 4)) (fun hr ↦ ringPartB_le prog s ρ hcs
      hμ hS (by
      have : M * (keccakRelPrice + 10) ≤ M * (keccakRelPrice + 2 * keccakFamPrice + 100 + 10) :=
        Nat.mul_le_mul_left _ (by omega)
      omega) _ hr _ _ (by
        have := ((CV.pays_keccakPhaseClaimsC _ hcl hpt).ret_of_after hl₁ ha).2.2.2; omega))
      (by have := lenTest_le r.1 550; omega))
    (by omega) (by omega)

end Ring

end
end Recursion.Steps
