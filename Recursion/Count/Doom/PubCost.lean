/-
  Recursion.Count.Doom.PubCost

  The counted stack's candidates, the stack's root and the public input within their constants.
-/

module

public import Recursion.Count.Doom.Pub
public import Recursion.Count.Doom.BusCost
public import Recursion.Count.Rel.LeanIsaCost
public import LeanVM.Protocol.Extraction.Sound

/-!
# The stack's root and the public input's steps

* **`candList_le`**: at an admissible shape, for a word of rows of at most `Lw` words, the
  stack's candidates are at most `2^12` (leanVM's `decodeStacks_length_le`) within
  `stackCandPrice Lw`: the decoder at `decodePrice 30 Lw`, and each decoded stack's listed
  agreement, at most `2^28` columns.
* The commitment's doom, the stack's shape, and the public input's phases within their constants,
  over candidates of a history within `Cs` steps and at most `M` (`HistCandsWithin`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom
open Recursion.Counted

@[expose] public section

variable {N Lw : ℕ}

theorem foldl_max_le {l : List ℕ} {B : ℕ} (hl : ∀ x ∈ l, x ≤ B) :
    ∀ {a : ℕ}, a ≤ B → l.foldl max a ≤ B := by
  induction l with
  | nil => intro a ha; exact ha
  | cons x l ih =>
    intro a ha
    exact ih (fun y hy ↦ hl y (by simp [hy])) (max_le ha (hl x (by simp)))

theorem rowMax_le {W : Word} (hW : ∀ v, (W v).length ≤ Lw) (n : ℕ) : rowMax W n ≤ Lw := by
  unfold rowMax
  exact foldl_max_le (fun x hx ↦ by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact hW v) (Nat.zero_le _)

theorem pmDecoderBudget_mono {μ : ℕ} (h : μ ≤ 30) :
    LeanVM.Cost.Bounds.PMLane.pmDecoderBudget μ ≤ LeanVM.Cost.Bounds.PMLane.pmDecoderBudget 30 := by
  unfold LeanVM.Cost.Bounds.PMLane.pmDecoderBudget
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) _

theorem decodePrice_mono {μ Lw' : ℕ} (h : μ ≤ 30) (hL : Lw' ≤ Lw) :
    decodePrice μ Lw' ≤ decodePrice 30 Lw := by
  unfold decodePrice
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (pmDecoderBudget_mono h)

theorem card_agreement_le {μ : ℕ} (R : ℕ) (W : ℕ → List K) (q : Vector K (2 ^ μ)) :
    (Extraction.agreement R W q).card ≤ 2 ^ (μ - Whir.initialFold + R) := by
  unfold Extraction.agreement
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- **The stack's candidates**, at an admissible shape. -/
theorem candList_le {μ R : ℕ} (h : Whir.Admissible μ R) {W : Word}
    (hW : ∀ v, (W v).length ≤ Lw) :
    (Steps.candList μ R W).steps ≤ stackCandPrice Lw ∧ (Steps.candList μ R W).val.length ≤ 2 ^
        12 := by
  have hμ := h.2.1
  have hR := h.2.2.2
  unfold Whir.maxLogStack at hμ
  have hlen := LeanVM.Protocol.EndToEnd.Sound.decodeStacks_length_le h W
  have hcol : 2 ^ (μ - Whir.initialFold + R) ≤ 2 ^ 28 :=
    Nat.pow_le_pow_right (by norm_num) (by unfold Whir.initialFold; omega)
  have hd := decodePrice_mono (Lw := Lw) (Lw' := rowMax W (2 ^ (μ - laneBits + R))) hμ
    (rowMax_le hW _)
  have hf := filter_steps_le (fun q ↦ do
    let A ← Steps.listedAgreement R W q
    priced (A.card + 2) (decide (Extraction.johnsonThreshold μ R ≤ A.card)))
    (agreementPrice 24 28 Lw + 2 * 2 ^ 28 + 4) (Extraction.decodeStacks μ R W) fun q _ ↦ by
      simp only [bind_steps, Steps.listedAgreement, priced_steps, bind_val, priced_val,
        agreementC_val]
      have h0 := agreementC_steps_le (κ := 24) (c := 28) R
        (by unfold Whir.initialFold; omega) (by unfold Whir.initialFold; omega) hW q
      have h1 := card_agreement_le R W q
      have h2 := Finset.card_filter_le (Extraction.agreement R W q)
        (fun v ↦ (W v).length = 2 ^ laneBits)
      omega
  have hl := length_filter_val_le (fun q ↦ do
    let A ← Steps.listedAgreement R W q
    priced (A.card + 2) (decide (Extraction.johnsonThreshold μ R ≤ A.card)))
    (Extraction.decodeStacks μ R W)
  have hm := Nat.mul_le_mul_right (agreementPrice 24 28 Lw + 2 * 2 ^ 28 + 4 + 1) hlen
  unfold Steps.candList stackCandPrice
  simp only [bind_steps, priced_steps, priced_val, bind_val, List.length_map]
  omega

/-- **The stack's candidates, as a source**, at an admissible shape. -/
theorem stackCands_le (prog : LeanIsaProgram) {s : Sizes} {ρ : ℕ}
    (h : Whir.Admissible (verifierLayout prog s).stackLog ρ) :
    CandsWithin Lw (stackCandPrice Lw + 1) (2 ^ 12) (Steps.stackCands prog s ρ) := fun W hW ↦ by
  have := candList_le h hW
  simp only [Steps.stackCands, bind_steps, bind_val, tick]
  omega

/-- **Candidates of a history within `Cs` steps, at most `M` of them**, on good histories. -/
def HistCandsWithin (N Lw Cs M : ℕ) {β : Type} (cs : List Ev → Counted (List β)) : Prop :=
  ∀ h, GoodHist N Lw h → (cs h).steps ≤ Cs ∧ (cs h).val.length ≤ M

/-- **The candidates of the history's first commitment.** -/
theorem firstCandsWith_le {C : Type} {cl : Word → Counted (List C)} {Cand M : ℕ}
    (hcl : CandsWithin Lw Cand M cl) :
    HistCandsWithin N Lw (N + Cand + 2) M (Steps.firstCandsWith cl) := fun h hg ↦ by
  have hN := hg.len
  simp only [Steps.firstCandsWith, bind_steps, bind_val, Steps.firstWord, priced_steps, priced_val]
  split
  · rename_i W hW
    have := hcl W (firstWord_rows hg hW)
    omega
  · simp only [step_steps, step_val, List.length_nil]
    omega

/-- The candidates mapped to the instance's columns. -/
theorem candsMapped_le {β γ : Type} {cl : Word → Counted (List β)} {Cand M : ℕ}
    (hcl : CandsWithin Lw Cand M cl) (f : β → γ) :
    CandsWithin Lw (Cand + M + 1) M (fun W ↦ do
      let qs ← cl W
      priced (qs.length + 1) (qs.map f)) := fun W hW ↦ by
  have := hcl W hW
  simp only [bind_steps, priced_steps, bind_val, priced_val, List.length_map]
  omega

/-! ## The stack's root -/

theorem stackShapeB_le (μ R : ℕ) : PredWithin N Lw (N + 3) (Steps.stackShapeB μ R) :=
  fun h hg ↦ by have := hg.len; simp only [Steps.stackShapeB, priced_steps]; omega

theorem commitDoomB_le (prog : LeanIsaProgram) (input : PublicInput) {cands : CandSource prog}
    {Cand M : ℕ} (a : Verifier.Layout × ℕ)
    (hc : ∀ s, sizesOf a.1 = some s → CandsWithin Lw Cand M (cands s a.2))
    (hμ : ∀ s, sizesOf a.1 = some s → leanIsaμ prog s ≤ 30) :
    PredWithin N Lw
      (2 * N + Cand + M * (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax + 1 + 1) + 8)
      (Steps.commitDoomB prog input cands a) :=
  fun h hg ↦ by
    have hN := hg.len
    simp only [Steps.commitDoomB, bind_steps, tick]
    split
    · rename_i s hs
      simp only [bind_steps, Steps.firstWord, priced_steps, priced_val]
      have := andThen_steps_le 1 (LeanVM.Protocol.EndToEnd.Front.firstWord h).isSome (do
        let qs ← Steps.firstCandsWith (cands s a.2) h
        Counted.all qs fun q ↦ Steps.notC (m3HoldsLeanIsaC prog s input (toI prog s q)))
      have hf := firstCandsWith_le (N := N) (hc s hs) h hg
      have := all_steps_le (fun q ↦ Steps.notC (m3HoldsLeanIsaC prog s input (toI prog s q)))
        (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax + 1)
        (Steps.firstCandsWith (cands s a.2) h).val fun q _ ↦ by
          have := m3HoldsLeanIsaC_steps_le (hμ s hs) input (toI prog s q)
          have := notC_steps_le (m3HoldsLeanIsaC prog s input (toI prog s q))
          omega
      have : (Steps.firstCandsWith (cands s a.2) h).val.length *
          (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax + 1 + 1) ≤
          M * (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax + 1 + 1) :=
        Nat.mul_le_mul_right _ hf.2
      simp only [bind_steps] at *
      omega
    · simp only [step_steps]; omega

theorem commitB_le (prog : LeanIsaProgram) (input : PublicInput) {cands : CandSource prog}
    {Cand M : ℕ} (a : Verifier.Layout × ℕ)
    (hc : ∀ s, sizesOf a.1 = some s → CandsWithin Lw Cand M (cands s a.2))
    (hμ : ∀ s, sizesOf a.1 = some s → leanIsaμ prog s ≤ 30) :
    Within N Lw (3 * N + Cand + M * (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax + 1 + 1) +
      15 + 2 * (3 * N + 4)) (Steps.commitB prog input cands a) := by
  unfold Steps.commitB
  refine bindB_le (walk_liftOption _)
    (C₂ := 3 * N + Cand + M * (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax +
    1 + 1) + 15 + (3 * N + 4)) (noneB_le (le_refl 1)) (fun config ↦ ?_) (by omega) (by omega)
  cases config with
  | nil => exact noneB_le (by omega)
  | cons _ _ =>
    refine oneB_le (P := 3 * N + Cand + M * (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax +
      1 + 1) + 12) (fun h hg ↦ ?_) (by omega)
    have := commitDoomB_le (N := N) prog input a hc hμ h hg
    have := stackShapeB_le (N := N) a.1.stackLog a.2 h hg
    have := andC_steps_le (Steps.commitDoomB prog input cands a h)
      (Steps.stackShapeB a.1.stackLog a.2 h)
    unfold Steps.commitPostB
    omega

/-! ## The public input -/

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  {cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog))} {Cs M : ℕ}
  (hcs : HistCandsWithin N Lw Cs M cs) (hμ : leanIsaμ prog s ≤ 30)

include hcs hμ

theorem pubPreB_le (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 548) (input : PublicInput)
    (p : List E) :
    PredWithin N Lw (Cs + (165 ^ 2 + 2 * 165 + 1) + (M * (pubCandPrice 548 + 1) + 1))
      (Steps.pubPreB prog s cs cl input p) := fun h hg ↦ by
  have hc := hcs h hg
  have := all_steps_le (fun q ↦ Steps.notC (Steps.andC (Steps.andC
    (claimsHoldC prog s (stackOrder prog s) cl q) (pubLinesC prog s (stackOrder prog s) input q))
    (auxLeanIsaC prog s (stackOrder prog s) p q))) (pubCandPrice 548) (cs h).val fun q _ ↦ by
      have h1 := claimsHoldC_steps_le hμ cl q
      have h2 := pubLinesC_steps_le hμ input q
      have h3 := auxLeanIsaC_steps_le hμ p q
      have := notC_steps_le (Steps.andC (Steps.andC
        (claimsHoldC prog s (stackOrder prog s) cl q)
        (pubLinesC prog s (stackOrder prog s) input q))
        (auxLeanIsaC prog s (stackOrder prog s) p q))
      have := andC_steps_le (Steps.andC (claimsHoldC prog s (stackOrder prog s) cl q)
        (pubLinesC prog s (stackOrder prog s) input q)) (auxLeanIsaC prog s (stackOrder prog s) p q)
      have := andC_steps_le (claimsHoldC prog s (stackOrder prog s) cl q)
        (pubLinesC prog s (stackOrder prog s) input q)
      have h4 : cl.length * (wirePrice + 1) ≤ 548 * (wirePrice + 1) := Nat.mul_le_mul_right _ hcl
      unfold pubCandPrice
      omega
  have : (cs h).val.length * (pubCandPrice 548 + 1) ≤ M * (pubCandPrice 548 + 1) :=
    Nat.mul_le_mul_right _ hc.2
  simp only [Steps.pubPreB, bind_steps, stackOrderC, priced_steps, priced_val,
    leanIsa_columns_length]
  omega

theorem pubPostB_le (cl pc : List Verifier.ColumnClaim) (hcl : cl.length + pc.length ≤ 548)
    (p : List E) :
    PredWithin N Lw (Cs + (165 ^ 2 + 2 * 165 + 1) + 549 + (M * (pubCandPrice 548 + 1) + 1))
      (Steps.pubPostB prog s cs cl pc p) := fun h hg ↦ by
  have hc := hcs h hg
  have := all_steps_le (fun q ↦ Steps.notC (Steps.andC
    (claimsHoldC prog s (stackOrder prog s) (cl ++ pc) q)
    (auxLeanIsaC prog s (stackOrder prog s) p q))) (pubCandPrice 548) (cs h).val fun q _ ↦ by
      have h1 := claimsHoldC_steps_le hμ (cl ++ pc) q
      have h3 := auxLeanIsaC_steps_le hμ p q
      have := notC_steps_le (Steps.andC (claimsHoldC prog s (stackOrder prog s) (cl ++ pc) q)
        (auxLeanIsaC prog s (stackOrder prog s) p q))
      have := andC_steps_le (claimsHoldC prog s (stackOrder prog s) (cl ++ pc) q)
        (auxLeanIsaC prog s (stackOrder prog s) p q)
      have h4 : (cl ++ pc).length * (wirePrice + 1) ≤ 548 * (wirePrice + 1) :=
        Nat.mul_le_mul_right _ (by rw [List.length_append]; exact hcl)
      unfold pubCandPrice
      omega
  have : (cs h).val.length * (pubCandPrice 548 + 1) ≤ M * (pubCandPrice 548 + 1) :=
    Nat.mul_le_mul_right _ hc.2
  simp only [Steps.pubPostB, bind_steps, stackOrderC, priced_steps, priced_val,
    leanIsa_columns_length, append_steps, append_val]
  omega

omit hcs in
theorem outLanesB_steps_le (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 545) (p : List E) :
    (Steps.outLanesB s cl p).steps ≤ outLanesPrice := by
  have h5 : s.τ 5 ≤ 30 := (height_le_μ prog s (opIdx 5)).trans hμ
  have hall := all_steps_le (fun l : Fin 25 ↦ Counted.any cl fun c ↦
    priced (s.τ 5 + 3) (decide (c.column = 113 + l.val) &&
      decide (c.point = (Counted.take (s.τ 5) p).val))) (545 * (33 + 1) + 1) (List.finRange 25)
    fun l _ ↦ (any_steps_le _ (33) cl fun c _ ↦ by simp only [priced_steps]; omega).trans
      (by have : cl.length * (33 + 1) ≤ 545 * (33 + 1) := Nat.mul_le_mul_right _ hcl; omega)
  rw [List.length_finRange] at hall
  simp only [Steps.outLanesB, bind_steps, take_steps]
  unfold outLanesPrice
  omega

/-- **The public-input phase's constant after the claims' check**: the challenge's claims tested
on the candidates. -/
def pubPostConst (Cs M : ℕ) : ℕ :=
  N + (Cs + (165 ^ 2 + 2 * 165 + 1) + 549 + (M * (pubCandPrice 548 + 1) + 1)) + 1 + 2 * (3 * N + 4)

theorem pubPartB_le (hlay : CV.LayoutShape (verifierLayout prog s)) (input : PublicInput)
    (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 545)
    (hcpt : ∀ c ∈ cl, c.point.length ≤ 36) (p : List E)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ cl : List Verifier.ColumnClaim, cl.length ≤ 548 →
      (∀ c ∈ cl, c.point.length ≤ 36) → Within N Lw CK (dK cl))
    (hCK : pubPostConst (N := N) Cs M ≤ CK) :
    Within N Lw (outLanesPrice + CK + 552 + 4 * (3 * N + 4))
      (Steps.pubPartB prog s ρ cs input cl p dK) := by
  unfold Steps.pubPartB
  refine iteB_le (B := outLanesPrice) (C₁ := CK + 551 + 3 * (3 * N + 4))
    (outLanesB_steps_le prog s hμ cl hcl p) ?_ (by omega)
  refine bindB_le_ret (walk_publicInputPhaseC hlay _)
    (C₁ := pubPostConst (N := N) Cs M + 1 + (3 * N + 4)) (C₂ := CK + 553) ?_
    (fun pc l₁ hl₁ ha ↦ iteD_le' _ _ (C₁ := CK + 547) (fun hpc h₀ l hl ↦ ?_)
      (by have := lenTest_le pc 3; omega)) (by omega) (by omega)
  · refine frameB_le (stackShapeB_le _ _) (C₁ := pubPostConst (N := N) Cs M)
      (bindB_le walk_sampleChallenge (sampleB_le (fun r ↦ pubPostB_le prog s hcs hμ _ _ (by
          simp only [LeanVM.Protocol.EndToEnd.Front.pubClaims, List.map_cons, List.map_nil,
            List.zipWith_cons_cons, List.zipWith_nil_left, List.length_cons, List.length_nil]
          omega) p) (le_refl _))
        (fun _ ↦ noneB_le (le_refl 1)) (by unfold pubPostConst; omega)
        (by unfold pubPostConst; omega)) (by unfold pubPostConst; omega)
  · simp only [Counted.append, bind_steps, priced_steps, priced_val]
    have hppt := ((CV.pays_publicInputPhaseC hlay _).ret_of_after hl₁ ha).2
    have := hK (cl ++ pc) (by rw [List.length_append]; omega) (fun c hc ↦ by
      rcases List.mem_append.mp hc with hc | hc
      · exact hcpt c hc
      · exact hppt c hc) h₀ l hl
    omega

/-- **The steps of `restPubB` past its continuation's constant.** -/
def restPubConst (Cs M : ℕ) : ℕ :=
  545 * 2 + 1 + 1 + 1 + (30 * 31 + 30 + 60) + outLanesPrice +
    (Cs + (165 ^ 2 + 2 * 165 + 1) + (M * (pubCandPrice 548 + 1) + 1)) + (N + 3) + 3 +
    outLanesPrice + 552

theorem restPubB_le (hlay : CV.LayoutShape (verifierLayout prog s)) (input : PublicInput)
    (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 545)
    (hcpt : ∀ c ∈ cl, c.point.length ≤ 36)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ cl : List Verifier.ColumnClaim, cl.length ≤ 548 →
      (∀ c ∈ cl, c.point.length ≤ 36) → Within N Lw CK (dK cl))
    (hCK : pubPostConst (N := N) Cs M ≤ CK) :
    Within N Lw (CK + restPubConst (N := N) Cs M + 4 * (3 * N + 4))
      (Steps.restPubB prog s ρ cs input cl dK) := by
  intro h₀ l hl
  have hpre := hl.prefix
  have h5 : s.τ 5 ≤ 30 := (height_le_μ prog s (opIdx 5)).trans hμ
  have hpt : (Steps.pubPointOf cl).steps ≤ 545 * 2 + 1 + 1 := by
    have := find?_steps_le (fun c : Verifier.ColumnClaim ↦ step (decide (c.column = 113))) 1 cl
      fun _ _ ↦ le_refl _
    have : cl.length * (1 + 1) ≤ 545 * 2 := Nat.mul_le_mul hcl (le_refl _)
    simp only [Steps.pubPointOf, bind_steps, step_steps]
    omega
  simp only [Steps.restPubB, bind_steps]
  split
  · rename_i p₀ _
    simp only [bind_steps, priced_steps, priced_val]
    generalize ((vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5)) = p
    have h0 := outLanesB_steps_le prog s hμ cl hcl p
    have h1 := pubPreB_le prog s hcs hμ cl (by omega) input p h₀ hpre
    have h2 := stackShapeB_le (N := N) (Lw := Lw) (verifierLayout prog s).stackLog ρ h₀ hpre
    have h3 := pubPartB_le prog s ρ hcs hμ hlay input cl hcl hcpt p hK hCK h₀ l hl
    have := andC_steps_le (Steps.andC (Steps.andC (Steps.outLanesB s cl p)
        (Steps.pubPreB prog s cs cl input p h₀))
      (Steps.stackShapeB (verifierLayout prog s).stackLog ρ h₀))
      (Steps.pubPartB prog s ρ cs input cl p dK h₀ l)
    have := andC_steps_le (Steps.andC (Steps.outLanesB s cl p)
        (Steps.pubPreB prog s cs cl input p h₀))
      (Steps.stackShapeB (verifierLayout prog s).stackLog ρ h₀)
    have := andC_steps_le (Steps.outLanesB s cl p) (Steps.pubPreB prog s cs cl input p h₀)
    unfold restPubConst
    omega
  · simp only [step_steps]
    unfold restPubConst
    omega

end
end Recursion.Steps