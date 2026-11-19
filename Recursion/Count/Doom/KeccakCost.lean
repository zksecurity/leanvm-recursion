/-
  Recursion.Count.Doom.KeccakCost

  The counted Keccak reduction and ring switching within their constants.
-/

module

public import Recursion.Count.Doom.Keccak
public import Recursion.Count.Doom.PubCost

/-!
# The Keccak reduction's steps

Over candidates of a history within `Cs` steps and at most `M` (`HistCandsWithin`), and alive
predicates of at most `8` steps per candidate (the reduction's carried predicate of at most `6`,
and one test), `doomedB` is within `Cs + 10M + 1`, and each definition of
`RecursionStatement/Count/Doom/Keccak.lean` within `D + j·S`, `D = N + 3 + Cs + 10M`,
`S = 3N + 4`; a recursion through a sequence that reads an event keeps its constant.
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
    Consumes (verifyKeccakLayer logSteps step claim) :=
  consumes_of_ne_ret fun _ h ↦ by cases h

theorem andThen_le {x : Counted Bool} {n : ℕ} (hx : x.steps ≤ n) (b : Bool) :
    (Steps.andThen 1 b x).steps ≤ n + 2 := by
  have := andThen_steps_le 1 b x; omega

section Generic

variable {β : Type} {cl : List Ev → Counted (List β)} {Cs M : ℕ}
  (hcl : HistCandsWithin N Lw Cs M cl)

include hcl

theorem doomedB_le {a : β → Counted Bool} (ha : ∀ q, (a q).steps ≤ 8) :
    PredWithin N Lw (Cs + 10 * M + 1) (Steps.doomedB cl a) := fun h hg ↦ by
  have hc := hcl h hg
  have := all_steps_le (fun q ↦ do
    let b ← a q
    step (!b)) 9 (cl h).val fun q _ ↦ by
      simp only [bind_steps, step_steps]
      have := ha q
      omega
  have : (cl h).val.length * (9 + 1) ≤ M * 10 := Nat.mul_le_mul_right _ hc.2
  simp only [Steps.doomedB, bind_steps]
  omega

theorem doomReadNB_le {a : β → Counted Bool} (ha : ∀ q, (a q).steps ≤ 8) :
    ∀ n, Within N Lw (N + 3 + Cs + 10 * M + 2 * (3 * N + 4)) (Steps.doomReadNB cl a n)
  | 0 => bindB_le_consumes consumes_readScalar (readB_le (fun _ ↦ doomedB_le hcl ha) (le_refl _))
      (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by unfold doomK; omega)
  | n + 1 => bindB_le_consumes consumes_readScalar
      (readB_le (fun _ ↦ doomedB_le hcl ha) (le_refl _))
      (fun _ ↦ bindB_le (C := N + 3 + Cs + 10 * M + 3 * (3 * N + 4)) (doomReadNB_le ha n)
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by unfold doomK; omega)

theorem kReadNB_le {a : β → Counted Bool} (ha : ∀ q, (a q).steps ≤ 8) :
    ∀ n, Within N Lw (N + 3 + Cs + 10 * M + 2 * (3 * N + 4)) (Steps.kReadNB cl a n)
  | 0 => noneB_le (by omega)
  | n + 1 => doomReadNB_le hcl ha n

theorem roundKB_le {a : β → Counted Bool} (ha : ∀ q, (a q).steps ≤ 8) (count : ℕ)
    (eq : Option E) :
    Within N Lw (N + 3 + Cs + 10 * M + 3 * (3 * N + 4)) (Steps.roundKB cl a count eq) := by
  cases eq with
  | none =>
    exact bindB_le_consumes consumes_readScalar (readB_le (fun _ ↦ doomedB_le hcl ha) (le_refl _))
      (fun _ ↦ bindB_le (C := N + 3 + Cs + 10 * M + 3 * (3 * N + 4)) (kReadNB_le hcl ha _)
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by unfold doomK; omega)
  | some _ =>
    exact bindB_le (doomReadNB_le hcl ha _) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)

theorem doomSampleB_le {a : E → β → Counted Bool} (ha : ∀ c q, (a c q).steps ≤ 8) :
    Within N Lw (N + 3 + Cs + 10 * M) (Steps.doomSampleB cl a) :=
  sampleB_le (fun c ↦ doomedB_le hcl (ha c)) (by omega)

theorem doomSampleNB_le {a : List E → β → Counted Bool} (ha : ∀ acc q, (a acc q).steps ≤ 8) :
    ∀ n acc, Within N Lw (N + 3 + Cs + 10 * M + (3 * N + 4)) (Steps.doomSampleNB cl a n acc)
  | 0, _ => noneB_le (by omega)
  | n + 1, acc => bindB_le_consumes consumes_sampleChallenge
      (doomSampleB_le hcl fun c ↦ ha (acc ++ [c]))
      (fun c ↦ bindB_le (C := N + 3 + Cs + 10 * M + 2 * (3 * N + 4))
        (doomSampleNB_le ha n (acc ++ [c])) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega))
      (by omega) (by unfold doomK; omega)

variable (f : β → List E → E) {r : β → Counted Bool} (hr : ∀ q, (r q).steps ≤ 6)

include hr

theorem sumcheckKB_le (count : ℕ) : ∀ n acc claim,
    Within N Lw (N + 3 + Cs + 10 * M + 5 * (3 * N + 4)) (Steps.sumcheckKB cl f r count n acc claim)
  | 0, _, _ => noneB_le (by omega)
  | n + 1, acc, claim => by
    unfold Steps.sumcheckKB
    refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 3 * (3 * N + 4) + 2)
      (roundKB_le hcl (fun q ↦ andThen_le (hr q) _) count none) (fun msg ↦ ?_) (by omega) (by omega)
    refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 3 * (3 * N + 4)) ?_ (by omega)
    exact bindB_le_consumes consumes_sampleChallenge
      (doomSampleB_le hcl fun c q ↦ andThen_le (hr q) _)
      (fun c ↦ bindB_le (C := N + 3 + Cs + 10 * M + 6 * (3 * N + 4))
        (sumcheckKB_le count n (acc ++ [c]) (polyEval msg c)) (fun _ ↦ noneB_le (le_refl 1))
        (by omega) (by omega)) (by omega) (by unfold doomK; omega)

theorem packKB_le : ∀ rs acc value scale,
    Within N Lw (N + 3 + Cs + 10 * M + 5 * (3 * N + 4)) (Steps.packKB cl f r rs acc value scale)
  | [], _, _, _ => noneB_le (by omega)
  | rk :: rs, acc, value, scale => by
    unfold Steps.packKB
    refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 3 * (3 * N + 4) + 2)
      (roundKB_le hcl (fun q ↦ andThen_le (hr q) _) 3 (some rk)) (fun msg ↦ ?_) (by omega)
      (by omega)
    refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 3 * (3 * N + 4)) ?_ (by omega)
    exact bindB_le_consumes consumes_sampleChallenge
      (doomSampleB_le hcl fun c q ↦ andThen_le (hr q) _)
      (fun c ↦ bindB_le (C := N + 3 + Cs + 10 * M + 6 * (3 * N + 4))
        (packKB_le rs (acc ++ [c]) ((1 + rk + c) * polyEval msg c) (scale * (1 + rk + c)))
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by unfold doomK; omega)

end Generic

section Reduction

variable {β : Type} {cl : List Ev → Counted (List β)} {Cs M : ℕ}
  (hcl : HistCandsWithin N Lw Cs M cl) {r : β → Counted Bool} (hr : ∀ q, (r q).steps ≤ 6)

include hcl hr

theorem tailKB_le (tq : β → States) (P : ℕ) (claim : KeccakClaim) (s : E) (res : E × E × List E)
    (res2 : List E × E) :
    Within N Lw (N + 3 + Cs + 10 * M + 3 * (3 * N + 4)) (Steps.tailKB cl r tq P claim s res
        res2) := by
  unfold Steps.tailKB
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 2 * (3 * N + 4))
    (doomReadNB_le hcl (fun q ↦ andThen_le (hr q) _) _) (fun t ↦ ?_) (by omega) (by omega)
  exact bindB_le (C₂ := N + 3 + Cs + 10 * M + (3 * N + 4)) (noneB_le (le_refl 1))
    (fun _ ↦ bindB_le (doomSampleB_le hcl fun b q ↦ andThen_le (hr q) _)
      (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by omega)

theorem layerKB_le (tq : β → States) (stp P : ℕ) (claim : KeccakClaim) :
    Within N Lw (N + 3 + Cs + 10 * M + 11 * (3 * N + 4)) (Steps.layerKB cl r tq stp P claim) := by
  unfold Steps.layerKB
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 10 * (3 * N + 4))
    (doomReadNB_le hcl (fun q ↦ andThen_le (hr q) _) _) (fun product ↦ ?_) (by omega) (by omega)
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 9 * (3 * N + 4)) (noneB_le (le_refl 1))
    (fun _ ↦ ?_) (by omega) (by omega)
  refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 8 * (3 * N + 4) + 2) ?_ (by omega)
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 7 * (3 * N + 4) + 2)
    (doomSampleB_le hcl fun s q ↦ andThen_le (hr q) _) (fun s ↦ ?_) (by omega) (by omega)
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 6 * (3 * N + 4) + 2)
    (packKB_le hcl _ hr _ _ _ _) (fun res ↦ ?_) (by omega) (by omega)
  refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 6 * (3 * N + 4)) ?_ (by omega)
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 3 * (3 * N + 4) + 2)
    (sumcheckKB_le hcl _ hr _ _ _ _) (fun res2 ↦ ?_) (by omega) (by omega)
  exact iteD_le 1 _ (tailKB_le hcl hr _ _ _ _ _ _) (by omega)

variable (qk : β → ℕ → K) (P : ℕ)

omit hr in
theorem layersKB_le (hr : ∀ q, (r q).steps ≤ 6) : ∀ n d claim,
    Within N Lw (N + 3 + Cs + 10 * M + 12 * (3 * N + 4)) (Steps.layersKB cl r qk P n d claim)
  | 0, _, _ => noneB_le (by omega)
  | n + 1, d, claim => by
    unfold Steps.layersKB
    exact bindB_le_consumes (consumes_verifyKeccakLayer _ _ _)
      (layerKB_le hcl hr _ _ _ _) (fun c ↦ iteD_le 1 _ (layersKB_le hr n (d + 1) c) (le_refl _))
      (by omega) (by unfold doomK; omega)

theorem inputKB_le (claim : KeccakClaim) :
    Within N Lw (N + 3 + Cs + 10 * M + 9 * (3 * N + 4)) (Steps.inputKB cl r qk P claim) := by
  unfold Steps.inputKB
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 7 * (3 * N + 4) + 2)
    (sumcheckKB_le hcl _ hr _ _ _ _) (fun y ↦ ?_) (by omega) (by omega)
  refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 7 * (3 * N + 4)) ?_ (by omega)
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 3 * (3 * N + 4) + 2)
    (bindB_le (sumcheckKB_le hcl _ hr _ _ _ _) (fun _ ↦ noneB_le (le_refl 1)) (le_refl _)
      (by omega)) (fun x ↦ ?_) (by omega) (by omega)
  exact iteD_le 1 _ (bindB_le (doomReadNB_le hcl (fun q ↦ andThen_le (hr q) _) _)
    (fun _ ↦ noneB_le (le_refl 1)) (le_refl _) (by omega)) (by omega)

omit hr in
theorem midKB_le (hr : ∀ q, (r q).steps ≤ 4) (inst segment lanesPt output : List E)
    (committed : E) :
    Within N Lw (N + 3 + Cs + 10 * M + 14 * (3 * N + 4))
      (Steps.midKB cl r qk P inst segment lanesPt output committed) := by
  have hr1 : ∀ c (q : β), (Steps.andThen 1 c (r q)).steps ≤ 6 := fun c q ↦ by
    have := andThen_steps_le 1 c (r q); have := hr q; omega
  unfold Steps.midKB
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 12 * (3 * N + 4) + 4)
    (layersKB_le hcl qk P (fun q ↦ hr1 _ q) _ _ _) (fun claim ↦ ?_) (by omega) (by omega)
  refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 12 * (3 * N + 4) + 2) ?_ (by omega)
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 11 * (3 * N + 4) + 2)
    (bindB_le (sumcheckKB_le hcl _ (fun q ↦ hr1 _ q) _ _ _ _) (fun _ ↦ noneB_le (le_refl 1))
      (le_refl _) (by omega)) (fun x ↦ ?_) (by omega) (by omega)
  refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 11 * (3 * N + 4)) ?_ (by omega)
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 10 * (3 * N + 4))
    (readB_le (fun _ ↦ doomedB_le hcl fun q ↦ andThen_le (hr1 _ q) _) (le_refl _))
    (fun word ↦ ?_) (by omega) (by omega)
  exact bindB_le (noneB_le (le_refl 1)) (fun _ ↦ inputKB_le hcl (fun q ↦ hr1 _ q) qk P claim)
    (by omega) (by omega)

omit hr in
theorem gkrKB_le (hr : ∀ q, (r q).steps ≤ 4) (inst output : List E) :
    Within N Lw (N + 3 + Cs + 10 * M + 18 * (3 * N + 4)) (Steps.gkrKB cl r qk P inst output) := by
  have hr1 : ∀ c (q : β), (Steps.andThen 1 c (r q)).steps ≤ 6 := fun c q ↦ by
    have := andThen_steps_le 1 c (r q); have := hr q; omega
  unfold Steps.gkrKB
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 16 * (3 * N + 4) + 4)
    (doomSampleNB_le hcl (fun acc q ↦ (andThen_le (hr q) _).trans (by omega)) _ _)
    (fun segment ↦ ?_) (by omega)
    (by omega)
  refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 16 * (3 * N + 4) + 2) ?_ (by omega)
  refine bindB_le (C₂ := N + 3 + Cs + 10 * M + 15 * (3 * N + 4) + 2)
    (doomSampleNB_le hcl (fun acc q ↦ (andThen_le (hr q) _).trans (by omega)) _ _)
    (fun lanesPt ↦ ?_) (by omega)
    (by omega)
  refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 15 * (3 * N + 4)) ?_ (by omega)
  exact bindB_le (readB_le (fun _ ↦ doomedB_le hcl fun q ↦ andThen_le (hr1 _ q) _)
    (le_refl _)) (fun committed ↦ midKB_le hcl qk P hr _ _ _ _ _) (by omega) (by omega)

end Reduction

/-- **The Keccak phase**, within `D + 6 + 20·S`. -/
theorem keccakPhaseKB_le (prog : LeanIsaProgram) (s : Sizes)
    {cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog))} {Cs M : ℕ}
    (hcs : HistCandsWithin N Lw Cs M cs) (claims : List ColumnClaim) :
    Within N Lw (N + 9 + Cs + 10 * M + 20 * (3 * N + 4)) (Steps.keccakPhaseKB prog s cs
        claims) := by
  have hg := gkrKB_le hcs (r := fun q ↦ step (decide (ColumnClaimsHold (verifierLayout prog s)
    (claims.filter fun c ↦ c.column ∉ keccakOutputColumns) q))) (qkOf (verifierLayout prog s))
    (s.τ 5 - 4) (fun q ↦ by rw [step_steps]; omega) ((lanesOf claims).headD default).point
    ((lanesOf claims).map (·.value))
  unfold Steps.keccakPhaseKB
  refine iteD_le 1 True (C₁ := N + 7 + Cs + 10 * M + 20 * (3 * N + 4)) ?_ (by omega)
  refine bindB_le (C₂ := N + 7 + Cs + 10 * M + 19 * (3 * N + 4)) (noneB_le (le_refl 1))
    (fun _ ↦ ?_) (by omega) (by omega)
  refine iteD_le 1 _ (C₁ := N + 5 + Cs + 10 * M + 19 * (3 * N + 4)) ?_ (by omega)
  refine iteD_le 1 _ (C₁ := N + 3 + Cs + 10 * M + 19 * (3 * N + 4)) ?_ (by omega)
  exact bindB_le hg (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)

section Ring

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
  {cs : List Ev → Counted (List (Column (verifierLayout prog s).stackLog))} {Cs M : ℕ}
  (hcs : HistCandsWithin N Lw Cs M cs)

include hcs

theorem ringB_le (cl : List ColumnClaim) (pt sv : List E) :
    Within N Lw (N + 3 + Cs + 10 * M + 2 * (3 * N + 4) + 2) (Steps.ringB prog s cs cl pt sv) :=
  iteD_le 1 _ (bindB_le (doomSampleNB_le hcs (fun _ _ ↦ by simp) _ _)
    (fun _ ↦ noneB_le (le_refl 1)) (le_refl _) (by omega)) (by omega)

theorem ringPartB_le {dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Counted Bool}
    {CS : ℕ} (hS : ∀ cl y, Within N Lw CS (dS cl y))
    (hCS : 2 * N + 9 + Cs + 10 * M + 2 * (3 * N + 4) ≤ CS) (cl : List ColumnClaim) (pt sv : List
        E) :
    Within N Lw (CS + (3 * N + 4)) (Steps.ringPartB prog s ρ cs dS cl pt sv) :=
  bindB_le (frameB_le (stackShapeB_le _ _) (ringB_le prog s hcs cl pt sv) (le_refl _))
    (fun y ↦ hS cl y) (by omega) (le_refl _)

/-- **The Keccak phase and ring switching**, followed by `dS`. -/
theorem keccakPartB_le
    {dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Counted Bool}
    {CS : ℕ} (hS : ∀ cl y, Within N Lw CS (dS cl y))
    (hCS : 2 * N + 13 + Cs + 10 * M + 21 * (3 * N + 4) ≤ CS) (cl : List ColumnClaim) :
    Within N Lw (CS + 3 * (3 * N + 4)) (Steps.keccakPartB prog s ρ cs dS cl) := by
  unfold Steps.keccakPartB
  exact bindB_le (C₂ := CS + 2 * (3 * N + 4))
    (frameB_le (stackShapeB_le _ _) (keccakPhaseKB_le prog s hcs cl) (le_refl _))
    (fun r ↦ iteD_le 1 _ (ringPartB_le prog s ρ hcs hS (by omega) _ _ _) (by omega))
    (by omega) (by omega)

end Ring

end
end Recursion.Steps
