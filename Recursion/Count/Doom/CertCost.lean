/-
  Recursion.Count.Doom.CertCost

  The counted doom within its constant on good histories.
-/

module

public import Recursion.Count.Doom.Cert
public import Recursion.Count.Doom.WhirCost
public import Recursion.Doom.Commit
public import Recursion.Count.Rel.BusLeanIsa

/-!
# The doom's steps

The announced sizes of a run are good (leanVM's `good_of_readSizes`): the verifier's layout at
sizes whose stack is admissible. At such sizes the stack's candidates are within
`stackCandPrice Lw + 1` steps and at most `2^12` (`stackCands_le`), so each phase is within its
constant (`restB_le`, `realB_le`), and **`leanVmDoom_le`**: on a good history of at most `N` events
whose committed words have rows of at most `Lw` words, the counted doom is within
`(N + 1)·doomK N + doomConst prog N Lw`.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom
open Recursion.Counted

@[expose] public section

variable {N Lw : ℕ}

/-- The candidates' price at an admissible shape, and their number. -/
def candP (Lw : ℕ) : ℕ := stackCandPrice Lw + 1

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- **The tail and the stacked opening**: the constant of what follows the public input. -/
def keccakConst (N Lw : ℕ) : ℕ :=
  7 * N + 2 * candP Lw + 2 ^ 12 * (holdPrice + 2) + 2 ^ 30 + 10 * 2 ^ 12 + 471000 +
    24 * (3 * N + 4) + 3 * whirListPrice N Lw whirWPrice + glueSumPrice + tailClaimPrice +
    (2 ^ 12 * (pubCandPrice 548 + 1) + (165 ^ 2 + 2 * 165 + 1) + 600) +
    2 ^ 12 * (keccakRelPrice + 2 * keccakFamPrice + 100 + 10)

theorem stackClaimsD_fits (layout : Layout) {cl : List ColumnClaim} (hcl : cl.length ≤ 550)
    (t : E) (r : List E) {cf : List E} (hcf : cf.length ≤ 64) :
    BcFits (stackClaimsD layout cl t r cf) := by
  refine ⟨by simp only [stackClaimsD, List.length_cons, List.length_map]; omega, fun d hd ↦ ?_⟩
  simp only [stackClaimsD, List.mem_cons, List.mem_map] at hd
  rcases hd with rfl | ⟨c, -, rfl⟩
  · exact hcf
  · trivial

theorem whirTail_le {s : Sizes} {ρ : ℕ} (hadm : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (cl : List ColumnClaim) (hcl : cl.length ≤ 550) (y : E × List E × List E)
    (hy : y.2.2.length ≤ 64) (ρ' : E) :
    Within N Lw (2 * N + 133860 + whirInv N Lw (candP Lw) (2 ^ 12) + 17 * (3 * N + 4))
      (Steps.whirTail prog s ρ cl y ρ') := fun h₀ l hl ↦ by
  have hbc := stackClaimsD_fits (verifierLayout prog s) hcl y.1 y.2.1 hy
  have := whirB_le (N := N) (Lw := Lw) (verifierLayout prog s).stackLog hbc ρ' hadm
    (batchedTC (stackClaimsD (verifierLayout prog s) cl y.1 y.2.1 y.2.2) ρ').val h₀ l hl
  have hb : (batchedTC (stackClaimsD (verifierLayout prog s) cl y.1 y.2.1 y.2.2) ρ').steps ≤
      1655 := by
    simp only [batchedTC, priced_steps]; have := hbc.1; omega
  simp only [Steps.whirTail, Steps.stackClaims, bind_steps, priced_steps, priced_val]
  simp only [whirInv, candP] at *
  omega

theorem keccakTail_le {s : Sizes} {ρ : ℕ}
    (hadm : Whir.Admissible (verifierLayout prog s).stackLog ρ) (cl : List ColumnClaim)
    (hcl : cl.length ≤ 548) (hpt : ∀ c ∈ cl, c.point.length ≤ 36) :
    Within N Lw (keccakConst N Lw) (Steps.keccakPartB prog s ρ
      (Steps.firstCandsWith (Steps.stackCands prog s ρ)) (fun cl y h₀ l ↦ do
        let claims ← Steps.stackClaims prog s cl y
        Steps.stackedWithB (verifierLayout prog s).stackLog ρ claims (Steps.stackCands prog s ρ)
          (Steps.whirTail prog s ρ cl y) h₀ l) cl) := by
  have hc := stackCands_le (Lw := Lw) prog hadm
  refine (keccakPartB_le prog s ρ (firstCandsWith_le (N := N) hc) hadm.2.1
    (CS := 7 * N + 2 * candP Lw + 2 ^ 12 * (holdPrice + 2) + 2 ^ 30 + 470000 +
      21 * (3 * N + 4) + 3 * whirListPrice N Lw whirWPrice + glueSumPrice + tailClaimPrice +
      2 ^ 12 * (keccakRelPrice + 2 * keccakFamPrice + 100 + 10))
    (fun cl y hcl hy h₀ l hl ↦ ?_)
    (by simp only [candP]; omega) cl hcl hpt).mono (by unfold keccakConst; omega)
  have hbc := stackClaimsD_fits (verifierLayout prog s) hcl y.1 y.2.1 hy
  have := stackedWithB_le (N := N) (verifierLayout prog s).stackLog hbc hadm.2.1 (R := ρ) hc
    (fun ρ' ↦ whirTail_le prog hadm cl hcl y hy ρ') (by simp only [whirInv, candP]; omega) h₀ l hl
  simp only [Steps.stackClaims, bind_steps, priced_steps, priced_val]
  simp only [whirInv, candP] at *
  omega

/-- **The constant of `restSpec`'s doom** at admissible sizes. -/
def restConst (N Lw : ℕ) : ℕ :=
  keccakConst N Lw + 2 * N + candP Lw + 10 * 2 ^ 12 + 3200 + 5 * (3 * N + 4) +
    2 ^ 12 * (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax + 1 + 1) +
    (2 ^ 12 * (pubCandPrice 548 + 1) + 2 * outLanesPrice + (165 ^ 2 + 2 * 165 + 1) + 3000) +
    2 ^ 12 * busRelPrice

theorem restB_le {s : Sizes} {ρ : ℕ} (hadm : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : List ColumnClaim → List Ev → List Ev → Counted Bool}
    (hK : ∀ cl : List ColumnClaim, cl.length ≤ 548 → (∀ c ∈ cl, c.point.length ≤ 36) →
      Within N Lw (keccakConst N Lw) (dK cl)) :
    Within N Lw (restConst N Lw) (Steps.restB prog input (Steps.stackCands prog) s ρ dK) := by
  have hlay := verifierLayout_shape hlb
  have hc := stackCands_le (Lw := Lw) prog hadm
  have hcs : HistCandsWithin N Lw (N + candP Lw + 2) (2 ^ 12)
      (Steps.firstCandsWith (Steps.stackCands prog s ρ)) := firstCandsWith_le hc
  have hμ : leanIsaμ prog s ≤ 30 := by rw [← stackLog_verifierLayout]; exact hadm.2.1
  have hCK : pubPostConst (N := N) (N + candP Lw + 2) (2 ^ 12) ≤ keccakConst N Lw := by
    unfold pubPostConst keccakConst; omega
  have h2 : ∀ cl, (∀ c ∈ cl, c.point.length ≤ 36) →
    Within N Lw (keccakConst N Lw + 2 * N + candP Lw + 10 * 2 ^ 12 + 3200 +
      4 * (3 * N + 4) + (2 ^ 12 * (pubCandPrice 548 + 1) + 2 * outLanesPrice +
        (165 ^ 2 + 2 * 165 + 1) + 3000)) (Steps.iteD (lenTest cl 545) (cl.length ≤ 545)
          (Steps.restPubB prog s ρ (Steps.firstCandsWith (Steps.stackCands prog s ρ)) input cl
            dK)) := fun cl hpts ↦
    iteD_le' _ _ (fun hcl ↦ restPubB_le prog s ρ hcs hμ hlay input cl hcl hpts hK hCK)
      (by have := lenTest_le cl 545; unfold restPubConst; omega)
  have h1 := frameB_le (N := N) (stackShapeB_le (verifierLayout prog s).stackLog ρ)
    (busTableB_le prog s (some (keccakRegion prog s)) (candsMapped_le hc fun q _ ↦ toI prog s q)
      input (busRels_leanIsa (some (keccakRegion prog s)) hμ hlb (fun r hr ↦ by
        simp only [Option.mem_def, Option.some.injEq] at hr
        subst hr
        exact (height_le_μ prog s (opIdx 5)).trans hμ) input)
      ((foldl_max_le hlb.heights_le (Nat.zero_le 30)).trans (by norm_num)) hlay) (le_refl _)
  have hMB : (leanIsaWith prog s (some (keccakRegion prog s))).μBus ≤ 36 :=
    EndToEnd.Sound.μBus_le prog s hlb
  unfold Steps.restB
  have hpay := Pays.bind0 (D₁ := 0) (D₂ := 0) (CV.pays_verifyBusBalanceC hlay) fun _ hb ↦
    CV.pays_tablePhaseClaimsC hlay hb
  refine bindB_le_ret (walk_busTable hlay) h1
    (fun cl l₁ hl₁ ha ↦ h2 cl (hpay.ret_of_after hl₁ ha).2) ?_
    (by unfold restConst; omega)
  have hcP : candP Lw = stackCandPrice Lw + 1 := rfl
  unfold restConst keccakConst
  omega

theorem realB_le {s : Sizes} {ρ : ℕ} (hadm : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : List ColumnClaim → List Ev → List Ev → Counted Bool}
    (hK : ∀ cl : List ColumnClaim, cl.length ≤ 548 → (∀ c ∈ cl, c.point.length ≤ 36) →
      Within N Lw (keccakConst N Lw) (dK cl)) :
    Within N Lw (restConst N Lw + (3 * N + 4))
      (Steps.realB prog input (Steps.stackCands prog) s ρ dK) := by
  have hc := stackCands_le (Lw := Lw) prog hadm
  have h1 := commitB_le (N := N) (Cand := candP Lw) (M := 2 ^ 12) prog input
    (cands := Steps.stackCands prog) (verifierLayout prog s, ρ) (fun s' hs ↦ by
      rw [sizesOf_verifierLayout] at hs
      cases hs
      exact hc) fun s' hs ↦ by
      rw [sizesOf_verifierLayout] at hs
      cases hs
      rw [← stackLog_verifierLayout]
      exact hadm.2.1
  unfold Steps.realB
  refine bindB_le (walk_commitStackC _ _) h1 (fun _ ↦ restB_le prog input hadm hlb hK) ?_
    (le_refl _)
  have hcP : candP Lw = stackCandPrice Lw + 1 := rfl
  unfold restConst keccakConst
  omega

/-- **The doom's constant**: the program's bytecode, and the phases at admissible sizes. -/
def doomConstC (prog : LeanIsaProgram) (N Lw : ℕ) : ℕ :=
  bytecodePrice prog + restConst N Lw + 1 + 3 * (3 * N + 4)

theorem leanVmB_le :
    Within N Lw (doomConstC prog N Lw) (Steps.leanVmB prog input (Steps.stackCands prog)
      (fun s ρ ↦ Steps.keccakPartB prog s ρ (Steps.firstCandsWith (Steps.stackCands prog s ρ))
        fun cl y h₀ l ↦ do
          let claims ← Steps.stackClaims prog s cl y
          Steps.stackedWithB (verifierLayout prog s).stackLog ρ claims (Steps.stackCands prog s ρ)
            (Steps.whirTail prog s ρ cl y) h₀ l)) := by
  intro h₀ l hl
  simp only [Steps.leanVmB, bind_steps, tick]
  refine le_trans (Nat.add_le_add_left ((bindB_le
    (walk_verifyExecutionClaimsC (bytecodeWords_le prog) _)
    (C := restConst N Lw + 1 + 3 * (3 * N + 4))
    (C₁ := restConst N Lw + 1 + 2 * (3 * N + 4)) (C₂ := 1) ?_ (fun _ ↦ noneB_le (le_refl 1))
    (by omega) (by omega)) h₀ l hl) _) ?_
  · refine bindB_le_ret (walk_readAnnouncedSizesC (bytecodeWords_le prog))
      (C₂ := restConst N Lw + 1 + (3 * N + 4)) (falseB_le (le_refl 1))
      (fun a l₁ _ ha h₁ l₁' hl' ↦ ?_) (by omega) (by omega)
    rw [CV.erase_readAnnouncedSizesC] at ha
    obtain ⟨s, hs⟩ := good_of_readSizes prog ha
    simp only [bind_steps]
    rw [sizesOf_good hs]
    dsimp only
    have hadm : Whir.Admissible (verifierLayout prog s).stackLog a.2 := by
      rw [← hs.1]; exact hs.2.2.1
    have hlb : LayoutBounds (verifierLayout prog s) := by rw [← hs.1]; exact hs.2.2.2
    have := realB_le prog input (N := N) (Lw := Lw) hadm hlb
      (fun cl hcl hpt ↦ keccakTail_le prog hadm cl hcl hpt) h₁ l₁' hl'
    refine le_trans (Nat.add_le_add_left this 1) ?_
    clear this hs hadm ha hlb
    omega
  · unfold doomConstC
    omega

/-- **The counted doom**, on a good history: at most `(N + 1)·doomK N + doomConstC prog N Lw`. -/
theorem leanVmDoom_le {h : List Ev} (hg : GoodHist N Lw h) :
    (Steps.leanVmDoom prog input h).steps ≤ (N + 1) * doomK N + doomConstC prog N Lw := by
  have := leanVmB_le (N := N) (Lw := Lw) prog input [] h (by simpa using hg)
  have hl := hg.len
  have : (h.length + 1) * doomK N ≤ (N + 1) * doomK N := Nat.mul_le_mul_right _ (by omega)
  simp only [Steps.leanVmDoom, Steps.leanVmWith, Steps.doomFrom]
  omega

end
end Recursion.Steps
