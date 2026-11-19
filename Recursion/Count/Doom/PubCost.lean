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
    (2 * 2 ^ 28 + 4) (Extraction.decodeStacks μ R W) fun q _ ↦ by
      simp only [bind_steps, Steps.listedAgreement, step_steps, priced_steps, bind_val, step_val,
        priced_val]
      have h1 := card_agreement_le R W q
      have h2 := Finset.card_filter_le (Extraction.agreement R W q)
        (fun v ↦ (W v).length = 2 ^ laneBits)
      omega
  have hl := length_filter_val_le (fun q ↦ do
    let A ← Steps.listedAgreement R W q
    priced (A.card + 2) (decide (Extraction.johnsonThreshold μ R ≤ A.card)))
    (Extraction.decodeStacks μ R W)
  have hm := Nat.mul_le_mul_right (2 * 2 ^ 28 + 4 + 1) hlen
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
  have hN := hg.1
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
  fun h hg ↦ by have := hg.1; simp only [Steps.stackShapeB, priced_steps]; omega

theorem commitDoomB_le (prog : LeanIsaProgram) (input : PublicInput) {cands : CandSource prog}
    {Cand M : ℕ} (a : Verifier.Layout × ℕ)
    (hc : ∀ s, sizesOf a.1 = some s → CandsWithin Lw Cand M (cands s a.2))
    (hμ : ∀ s, sizesOf a.1 = some s → leanIsaμ prog s ≤ 30) :
    PredWithin N Lw
      (2 * N + Cand + M * (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax + 1 + 1) + 8)
      (Steps.commitDoomB prog input cands a) :=
  fun h hg ↦ by
    have hN := hg.1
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
  refine bindB_le (C₂ := 3 * N + Cand + M * (m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax +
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
  (hcs : HistCandsWithin N Lw Cs M cs)

include hcs

theorem pubPreB_le (cl : List Verifier.ColumnClaim) (input : PublicInput) (p : List E) :
    PredWithin N Lw (Cs + 10 * M + 1) (Steps.pubPreB prog s cs cl input p) := fun h hg ↦ by
  have hc := hcs h hg
  have := all_steps_le (fun q ↦ Steps.notC (Steps.andC (Steps.andC (Steps.claimsHoldB prog s cl q)
    (step (decide ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q)))))
    (step (auxB prog s p q)))) 9 (cs h).val fun q _ ↦ by
      have := notC_steps_le (Steps.andC (Steps.andC (Steps.claimsHoldB prog s cl q)
        (step (decide ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q)))))
        (step (auxB prog s p q)))
      have := andC_steps_le (Steps.andC (Steps.claimsHoldB prog s cl q)
        (step (decide ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q)))))
        (step (auxB prog s p q))
      have := andC_steps_le (Steps.claimsHoldB prog s cl q)
        (step (decide ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q))))
      simp only [Steps.claimsHoldB, step_steps] at *
      omega
  have : (cs h).val.length * (9 + 1) ≤ M * 10 := Nat.mul_le_mul_right _ hc.2
  simp only [Steps.pubPreB, bind_steps]
  omega

theorem pubPostB_le (cl pc : List Verifier.ColumnClaim) (p : List E) :
    PredWithin N Lw (Cs + 8 * M + 2) (Steps.pubPostB prog s cs cl pc p) := fun h hg ↦ by
  have hc := hcs h hg
  have := all_steps_le (fun q ↦ Steps.notC (Steps.andC (Steps.claimsHoldB prog s (cl ++ pc) q)
    (step (auxB prog s p q)))) 7 (cs h).val fun q _ ↦ by
      have := notC_steps_le (Steps.andC (Steps.claimsHoldB prog s (cl ++ pc) q)
        (step (auxB prog s p q)))
      have := andC_steps_le (Steps.claimsHoldB prog s (cl ++ pc) q) (step (auxB prog s p q))
      simp only [Steps.claimsHoldB, step_steps] at *
      omega
  have : (cs h).val.length * (7 + 1) ≤ M * 8 := Nat.mul_le_mul_right _ hc.2
  simp only [Steps.pubPostB, bind_steps, step_steps, step_val]
  omega

theorem pubPartB_le (input : PublicInput) (cl : List Verifier.ColumnClaim) (p : List E)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ cl, Within N Lw CK (dK cl)) (hCK : N + Cs + 8 * M + 4 + 2 * (3 * N + 4) ≤ CK) :
    Within N Lw (CK + 4 * (3 * N + 4)) (Steps.pubPartB prog s ρ cs input cl p dK) := by
  unfold Steps.pubPartB
  refine iteB_le (B := 1) (C₁ := CK + 3 * (3 * N + 4)) (by simp [Steps.outLanesB]) ?_ (by omega)
  refine bindB_le (C₁ := 2 * N + Cs + 8 * M + 8 + 2 * (3 * N + 4)) (C₂ := CK + 3) ?_
    (fun pc ↦ iteD_le 1 _ (C₁ := CK + 1) (fun h₀ l hl ↦ ?_) (by omega)) (by omega) (by omega)
  · refine frameB_le (stackShapeB_le _ _) (C₁ := N + Cs + 8 * M + 4 + 2 * (3 * N + 4))
      (bindB_le (sampleB_le (fun r ↦ pubPostB_le prog s hcs _ _ p) (le_refl _))
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega)
  · simp only [bind_steps, step_steps, step_val]
    have := hK (cl ++ pc) h₀ l hl
    omega

theorem restPubB_le (input : PublicInput) (cl : List Verifier.ColumnClaim)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ cl, Within N Lw CK (dK cl)) (hCK : N + Cs + 8 * M + 4 + 2 * (3 * N + 4) ≤ CK) :
    Within N Lw (CK + Cs + 10 * M + N + 12 + 4 * (3 * N + 4))
      (Steps.restPubB prog s ρ cs input cl dK) := by
  intro h₀ l hl
  have hpre := hl.prefix
  simp only [Steps.restPubB, bind_steps, Steps.pubPointOf, step_steps, step_val]
  split
  · rename_i p₀ _
    simp only [bind_steps, step_steps, step_val]
    generalize ((vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5)) = p
    have h1 := pubPreB_le prog s hcs cl input p h₀ hpre
    have h2 := stackShapeB_le (N := N) (Lw := Lw) (verifierLayout prog s).stackLog ρ h₀ hpre
    have h3 := pubPartB_le prog s ρ hcs input cl p hK hCK h₀ l hl
    have := andC_steps_le (Steps.andC (Steps.andC (Steps.outLanesB s cl p)
        (Steps.pubPreB prog s cs cl input p h₀))
      (Steps.stackShapeB (verifierLayout prog s).stackLog ρ h₀))
      (Steps.pubPartB prog s ρ cs input cl p dK h₀ l)
    have := andC_steps_le (Steps.andC (Steps.outLanesB s cl p)
        (Steps.pubPreB prog s cs cl input p h₀))
      (Steps.stackShapeB (verifierLayout prog s).stackLog ρ h₀)
    have := andC_steps_le (Steps.outLanesB s cl p) (Steps.pubPreB prog s cs cl input p h₀)
    simp only [Steps.outLanesB, step_steps] at *
    omega
  · simp only [step_steps]; exact le_bound_succ (by omega)

end
end Recursion.Steps
