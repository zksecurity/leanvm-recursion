/-
  Recursion.Count.Rel.KeccakFam

  The counted Keccak reduction computes the executable families and alive predicates.
-/

module

public import RecursionStatement.Count.Rel.KeccakFam
public import Recursion.Count.Rel.KeccakZero

/-!
# The Keccak reduction, counted: values

On a reader of a column (`(Q n).val = col n`) and a counted bit oracle of the states `T'`
(`(T m x j).val = T' m x j`), each counted definition of
`RecursionStatement/Count/Rel/KeccakFam.lean` computes the function of the same name
(`statesAtC_val`, `afterRoundC_val`, the families' `…C_val`, `claimTrueC_val`, `openTrueC_val`,
`colTrueC_val`, `zeroOnC_val`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front
open Recursion.Doom Recursion.Counted

@[expose] public section

theorem qkC_val (layout : Verifier.Layout) (q : Column layout.stackLog) (n : ℕ) :
    (qkC layout q n).val = qkOf layout q n := rfl

section States

variable (h : ℕ) {Q : ℕ → Counted K} {col : ℕ → K} (hQ : ∀ n, (Q n).val = col n)

include hQ

theorem inStateC_val (m x : ℕ) : (inStateC h Q m x).val = inState h col m x := by
  simp only [inStateC, ofFn_val, bind_val, step_val, hQ, inState]

theorem segStateC_val (m e x : ℕ) : (segStateC h Q m e x).val = segState h col m e x := by
  simp only [segStateC, bind_val, priced_val, inStateC_val h hQ, segState]

theorem statesAtC_val (d m x j : ℕ) : (statesAtC h Q d m x j).val = statesAt h col d m x j := by
  simp only [statesAtC, bind_val, step_val, segStateC_val h hQ, statesAt]

end States

section Rounds

variable {f : ℕ → Counted Bool} {f' : ℕ → Bool} (hf : ∀ p, (f p).val = f' p)

include hf

theorem colBC_val (x z : ℕ) : (colBC f x z).val = colB f' x z := by
  simp only [colBC, bind_val, priced_val, hf, colB]

theorem thetaBC_val (p : ℕ) : (thetaBC f p).val = thetaB f' p := by
  simp only [thetaBC, bind_val, priced_val, hf, colBC_val hf, thetaB]

theorem LbC_val (j : ℕ) : (LbC f j).val = Lb f' j := by
  simp only [LbC, bind_val, thetaBC_val hf, Lb]

theorem roundBC_val (rc : UInt64) (j : ℕ) : (roundBC rc f j).val = roundB rc f' j := by
  simp only [roundBC, bind_val, priced_val, LbC_val hf, roundB, chiB]

end Rounds

section Bits

variable {T : BitsC} {T' : States} (hT : ∀ m x j, (T m x j).val = T' m x j)

include hT

theorem afterRoundC_val (stp m x j : ℕ) : (afterRoundC T stp m x j).val = afterRound T' stp m x j :=
  roundBC_val (fun p ↦ hT m x p) _ j

theorem stAtC_val (P z i j : ℕ) : (stAtC T P z i j).val = stAt T' P z i j := by
  simp only [stAtC, bind_val, hT, stAt]

end Bits

theorem kappaAtC_val (s : E) : (kappaAtC s).val = kappaAtB s := by
  simp only [kappaAtC, sumRange_val, embEvalC, priced_val, kappaAtB]

section Fam

variable {T : BitsC} {T' : States} (hT : ∀ m x j, (T m x j).val = T' m x j) (P : ℕ) (s : E)

include hT

theorem shat0C_val (z j : ℕ) : (shat0C T P s z j).val = shat0B T' P s z j := by
  simp only [shat0C, sumRange_val, bind_val, embEvalC, priced_val,
    LbC_val (stAtC_val hT P z _), shat0B]

theorem shatC_val (j : ℕ) (c : List E) : (shatC T P s j c).val = shatB T' P s j c := by
  simp only [shatC, sumRange_val, bind_val, keqAtC, priced_val, shat0C_val hT, shatB]

theorem gtC_val (w c : List E) : (gtC T P s w c).val = gtB T' P s w c := by
  simp only [gtC, bind_val, kappaAtC_val, sumRange_val, getD_val, priced_val, shatC_val hT, gtB]

theorem fpC_val (w r acc : List E) : (fpC T P s w r acc).val = fpB T' P s w r acc := by
  simp only [fpC, bind_val, drop_val, sumRange_val, keqAtC, priced_val, gtC_val hT, fpB]

theorem tkC_val (c : List E) (k : ℕ) (p : List E) : (tkC T P s c k p).val = tkB T' P s c k p := by
  simp only [tkC, sumRange_val, bind_val, keqAtC, priced_val, shatC_val hT, tkB]

omit hT in
theorem wtC_val (w p : List E) : (wtC w p).val = wtB w p := by
  simp only [wtC, sumRange_val, bind_val, keqAtC, priced_val, getD_val, wtB]

theorem phiC_val (w c p : List E) : (phiC T P s w c p).val = phiB T' P s w c p := by
  simp only [phiC, bind_val, wtC_val, kappaAtC_val, tkC_val hT, priced_val, phiB]

theorem fxC_val (w c : List E) (scale : E) (acc : List E) :
    (fxC T P s w c scale acc).val = fxB T' P s w c scale acc := by
  simp only [fxC, bind_val, sumRange_val, priced_val, phiC_val hT, fxB]

theorem gEvalC_val (point w : List E) : (gEvalC T P s point w).val = gEvalB T' P point w s := by
  simp only [gEvalC, bind_val, kappaAtC_val, sumRange_val, keqAtC, priced_val, getD_val,
    shat0C_val hT, gEvalB]

omit s in
theorem claimSumC_val (point mu w : List E) :
    (claimSumC T P point mu w).val = claimSum T' P point mu w := by
  simp only [claimSumC, sumRange_val, bind_val, keqAtC, priced_val, getD_val, stAtC_val hT,
    claimSum]

omit s in
theorem claimTrueC_val (c : KeccakClaim) : (claimTrueC T P c).val = claimTrueB T' P c := by
  simp only [claimTrueC, bind_val, step_val, claimSumC_val hT, claimTrueB]

end Fam

theorem cubeSumC_val {φ : List E → Counted E} {φ' : List E → E} (hφ : ∀ pt, (φ pt).val = φ' pt)
    (n : ℕ) (acc : List E) : (cubeSumC φ n acc).val = cubeSumB φ' n acc := by
  simp only [cubeSumC, sumRange_val, bind_val, priced_val, hφ, cubeSumB]

section Col

variable (h : ℕ) {Q : ℕ → Counted K} {col : ℕ → K} (hQ : ∀ n, (Q n).val = col n)

theorem stepMleC_val (pt : List E) {F : ℕ → Counted K} {f : ℕ → K} (hF : ∀ x, (F x).val = f x) :
    (stepMleC h pt F).val = stepMle h pt f := by
  simp only [stepMleC, sumRange_val, bind_val, keqAtC, priced_val, hF, stepMle]

theorem woC_val (segment lanesPt pt : List E) :
    (woC (eqKernel segment) (firstWeights lanesPt) pt).val = woB segment lanesPt pt := by
  simp only [woC, sumRange_val, bind_val, keqAtC, slotWC, priced_val, woB]

include hQ

theorem qoC_val (inst pt : List E) : (qoC h Q inst pt).val = qoB h col inst pt := by
  simp only [qoC, sumRange_val, bind_val, keqAtC, priced_val, stepMleC_val h inst (fun x ↦ hQ _),
    qoB]

theorem foC_val (inst segment lanesPt acc : List E) :
    (foC h Q inst segment lanesPt acc).val = foB h col inst segment lanesPt acc := by
  simp only [foC, bind_val, eqKernelC, firstWeightsC, priced_val]
  exact cubeSumC_val (fun pt ↦ by simp only [bind_val, woC_val, qoC_val h hQ, priced_val]) 6 acc

omit hQ in
theorem muTC_val (mu pt : List E) : (muTC mu pt).val = muTB mu pt := by
  simp only [muTC, sumRange_val, bind_val, keqAtC, priced_val, getD_val, muTB]

variable (P : ℕ)

theorem phiIC_val (claim : KeccakClaim) (i : ℕ) : (phiIC Q P claim i).val = phiIB P col claim i := by
  simp only [phiIC, sumRange_val, bind_val, keqAtC, priced_val, getD_val,
    stAtC_val (statesAtC_val (P + 4) hQ 12), phiIB]

theorem phiTC_val (claim : KeccakClaim) (pt : List E) :
    (phiTC Q P claim pt).val = phiTB P col claim pt := by
  simp only [phiTC, sumRange_val, bind_val, keqAtC, priced_val, phiIC_val hQ P, phiTB]

theorem flC_val (claim : KeccakClaim) (acc : List E) : (flC Q P claim acc).val = flB P col claim acc :=
  cubeSumC_val (fun pt ↦ by simp only [bind_val, muTC_val, phiTC_val hQ P, priced_val]) 4 acc

theorem sliceMleC_val (a : List E) (o z : ℕ) : (sliceMleC Q P a o z).val = sliceMleB P col a o z := by
  simp only [sliceMleC, sumRange_val, bind_val, keqAtC, priced_val, hQ, sliceMleB]

omit hQ in
theorem wsC_val (claim : KeccakClaim) (z : ℕ) (pt : List E) :
    (wsC (eqKernel (claim.point.drop P)) claim z pt).val = wsB P claim z pt := by
  simp only [wsC, sumRange_val, bind_val, keqAtC, slotWC, priced_val, wsB]

theorem qsC_val (a : List E) (z : ℕ) (pt : List E) : (qsC Q P a z pt).val = qsB P col a z pt := by
  simp only [qsC, sumRange_val, bind_val, keqAtC, priced_val, sliceMleC_val hQ P, qsB]

theorem fsC_val (claim : KeccakClaim) (low acc : List E) :
    (fsC Q P claim low acc).val = fsB P col claim low acc := by
  simp only [fsC, bind_val, eqKernelC, priced_val]
  exact cubeSumC_val (fun pt ↦ by
    simp only [bind_val, muTC_val, sumRange_val, wsC_val P, qsC_val hQ P, priced_val]) 6 acc

omit P

theorem midMleC_val (inst : List E) (l : ℕ) : (midMleC h Q inst l).val = midMle h col inst l :=
  stepMleC_val h inst fun _ ↦ hQ _

theorem openTrueC_val (inst segment lanesPt : List E) (committed : E) :
    (openTrueC h Q inst segment lanesPt committed).val =
      decide (OpenTrue h col inst segment lanesPt committed) := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
  simp only [openTrueC, bind_val, keqAtC, priced_val, sumRange_val, midMleC_val h hQ, step_val,
    decide_eq_true_iff, OpenTrue]

theorem colTrueC_val (c : ColumnClaim) : (colTrueC h Q c).val = decide (colTrue h col c) := by
  unfold colTrueC colTrue
  rw [bind_val, priced_val]
  by_cases h1 : c.column = qkeccak <;> by_cases h2 : c.point.length = h + 6
  · simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, bind_val, sumRange_val, keqAtC,
      priced_val, hQ, step_val, true_and]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem laneOutC_val (m l x : ℕ) : (laneOutC h Q m l x).val = laneWord (segState h col m 12 x) l := by
  simp only [laneOutC, bind_val, priced_val, segStateC_val h hQ]

theorem startDeltaC_val (inst output : List E) (u : ℕ) :
    (startDeltaC h Q inst output u).val = startDelta h col inst output u := by
  unfold startDeltaC startDelta
  rw [bind_val]
  split
  · split
    · simp only [bind_val, priced_val, stepMleC_val h inst (fun x ↦ laneOutC_val h hQ 0 _ x),
        midMleC_val h hQ]
    · simp only [bind_val, priced_val, getD_val, stepMleC_val h inst
        (fun x ↦ laneOutC_val h hQ 1 _ x)]
  · rfl

end Col

theorem foldTC_val {δ : ℕ → Counted E} {δ' : ℕ → E} (hδ : ∀ x, (δ x).val = δ' x) (acc : List E)
    (v : ℕ) : (foldTC δ acc v).val = foldT δ' acc v := by
  simp only [foldTC, sumRange_val, bind_val, keqAtC, priced_val, hδ, foldT]

theorem zeroOnC_val {δ : ℕ → Counted E} {δ' : ℕ → E} (hδ : ∀ x, (δ x).val = δ' x) (acc : List E)
    (n : ℕ) : (zeroOnC δ acc n).val = decide (ZeroOn δ' acc n) := by
  refine Bool.eq_iff_iff.mpr (Iff.trans ?_ decide_eq_true_iff.symm)
  simp only [zeroOnC, bind_val, range_val, all_val, List.all_eq_true, List.mem_range, step_val,
    decide_eq_true_iff, foldTC_val hδ, ZeroOn]

end
end Recursion.Steps
