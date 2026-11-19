/-
  Recursion.Density.FrontDecides

  The computed doom with a constant source of candidates and the tail `true` decides the doom of
  leanVM's specification at that candidate family.
-/

module

public import RecursionStatement.Doom
public import Recursion.Doom.Cert
public import Recursion.Doom.Ring
public import Recursion.Doom.Whir
public import Recursion.Density.FrontSpec

/-!
# The specification at a candidate family, decided

At the source `fun s ρ _ ↦ Cl s ρ` (the same list for every word) and the tail `true`, the computed
doom `leanVmWith` decides `frontSpec prog input Cl hCl` on every run from the empty history
(`decides_frontSpecWith`). The proof follows `Recursion/Doom/Cert.lean`, phase by phase: the list's
family `famOf` is what the source lists at a history (`listsC_famOf`), the stacked opening is the
batching challenge (`whirPreWithB_const_iff`) followed by doom (`decides_forever`), and the stack's
root creates `FrontCommitPost` (`commitFrontB_iff`).
-/

namespace Recursion.Density

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom

@[expose] public section

/-! ## Sources and leaves -/

/-- **A constant source lists the list's family** at the history's first word. -/
theorem listsC_famOf {β : Type} (L : List β) : ListsC (firstCandsWith fun _ ↦ L) (famOf L) := by
  intro h q
  simp only [firstCandsWith, famOf, Set.mem_ofPred_eq]
  rcases firstWord h with _ | W <;> simp

/-- **Doomed forever, decided** by `true`. -/
theorem decides_forever {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {εmax L : ENNReal} {Dom : List Ev → Prop} :
    Decides Dom (fun _ _ ↦ true) p (Spec.forever (p := p) (Pre := Pre) (εmax := εmax) (L := L)).D :=
  fun _ _ _ _ _ ↦ iff_of_true rfl trivial

/-- **The batching challenge's postcondition, decided** on partly shaped words, at a constant
source. -/
theorem whirPreWithB_const_iff {μ R : ℕ} (hw : Whir.Admissible μ R) (L : List (Column μ))
    (w : List E → E) (t : E) {cs : List (ℕ × ℕ × Word)} (hs : ∀ x ∈ cs, PartShaped x.2.1 x.2.2) :
    whirPreWithB μ w R t (fun _ ↦ L) cs = true ↔
      ShapeOK 0 (code₀ μ R) laneBits cs ∧ ∀ q ∈ {q | q ∈ L}, ¬ StackClaim.Holds μ (w, t) q := by
  obtain ⟨level, rest, hc⟩ := Sound.exists_ladder hw
  obtain ⟨-, -, hκ, hR, -⟩ := Whir.Params.deployed_spec_hyps hw hc
  have hwd : (2 ^ laneBits : ℕ) = wdOf 0 laneBits := by simp [wdOf]
  unfold whirPreWithB
  rw [Bool.and_eq_true, show μ - laneBits + R = (code₀ μ R).κ + (code₀ μ R).R by
    rw [code₀, hκ, hR], hwd, shapeOKB_iff hs]
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Set.mem_ofPred_eq]

/-! ## The phases -/

section Phases

variable {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ} {Dom : List Ev → Prop}

variable (prog s ρ) in
/-- The computed doom from the Keccak reduction on, at the list `L` and with the tail `true`. -/
abbrev keccakFrontB (L : List (Column (verifierLayout prog s).stackLog)) :
    List ColumnClaim → List Ev → List Ev → Bool :=
  keccakPartB deployedSegments prog s ρ (firstCandsWith fun _ ↦ L) fun cl y ↦
    stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y) (fun _ ↦ L)
      fun _ _ _ ↦ true

variable (L : List (Column (verifierLayout prog s).stackLog))
  (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
  (hL : {q | q ∈ L}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

include hw in
/-- **`stackedFront`, decided**, from partly shaped histories. -/
theorem decides_stackedFront (cl : List ColumnClaim) (y : E × (List E → E))
    (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom (stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y)
        (fun _ ↦ L) fun _ _ _ ↦ true)
      (verifyStackedOpening (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y))
      (stackedFront (ρ := ρ) L hL cl y).D := by
  unfold stackedFront stackedWithB
  exact decides_congr (decides_mono (decides_bind (decides_sampleE fun h₀ ρ' hd ↦ by
    rw [commits_sample]
    exact whirPreWithB_const_iff hw L _ _ (hD h₀ hd)) fun _ ↦ decides_forever))

/-- **`ringFront`, decided**, from partly shaped histories. -/
theorem decides_ringFront (hD : ∀ h, Dom h → ShapedHist h) (cl : List ColumnClaim)
    (pt sv : List E) :
    Decides Dom (ringPartB prog s ρ (firstCandsWith fun _ ↦ L) (fun cl y ↦
        stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y) (fun _ ↦ L)
          fun _ _ _ ↦ true) cl pt sv)
      ((ringSwitch pt sv).bind fun y ↦ verifyStackedOpening (verifierLayout prog s).stackLog ρ
        (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
          cl.map (·.stackClaim (verifierLayout prog s))))
      (ringFront L hw hL cl pt sv).D := by
  unfold ringFront ringPartB
  exact decides_bind' (decides_frame (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd))
    (decides_retInv (decides_ring (listsC_famOf L) _ _ cl pt sv))) fun y ↦
    decides_stackedFront L hw hL cl y fun _ hd ↦ RetDom.shapedHist hD hd

/-- **`keccakFront`, decided**, from partly shaped histories. -/
theorem decides_keccakFront (hD : ∀ h, Dom h → ShapedHist h)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List ColumnClaim) (hcl : cl.length ≤ 549) :
    Decides Dom (keccakFrontB prog s ρ L cl) (keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      (keccakFront L hw hL hlb cl hcl).D := by
  unfold keccakFront keccakFrontB keccakPartB
  refine decides_bind' (decides_frame (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd))
    (decides_retInv (decides_keccakPhase (listsC_famOf L) _ _ _ _ cl))) fun r ↦ ?_
  exact decides_dite (fun _ ↦ decides_mono (decides_ringFront L hw hL
    (fun _ hd ↦ RetDom.shapedHist hD hd) _ _ _)) fun _ ↦ decides_mono decides_dead

open Classical in
/-- **`pubFrontAt`, decided**, from partly shaped histories. -/
theorem decides_pubFrontAt (hD : ∀ h, Dom h → ShapedHist h) (input : PublicInput)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List ColumnClaim)
    (hcl : cl.length ≤ 545) (pt : Vector E (leanIsaInstance prog s).τmax) :
    Decides Dom (pubPartB deployedSegments prog s ρ (firstCandsWith fun _ ↦ L) input cl
        (pt.toList.take (s.τ 5))
        (keccakFrontB prog s ρ L))
      (pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (pubFrontAt L hw hL input hlb cl hcl pt).D := by
  unfold pubFrontAt pubPartB
  refine decides_dite_of (outLanesB_iff cl pt.toList) (fun _ ↦ ?_)
    fun _ ↦ decides_mono decides_dead
  refine decides_mono (decides_bind' (decides_mono (decides_frame
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_retInv
      (decides_pubPhase (listsC_famOf L) input cl pt _ _ rfl _ _)))) fun pc ↦ ?_)
  exact decides_dite (fun _ ↦ decides_mono (decides_keccakFront L hw hL
    (fun _ hd ↦ RetDom.shapedHist hD hd) hlb _ _)) fun _ ↦ decides_mono decides_dead

open Classical in
/-- **The public input after the table sumcheck at a list** (`Spec.exPre` over `pubFrontAt`),
decided at the point read off the claims, on claims with one point on column `113`. -/
theorem decides_exPreFront (hD : ∀ h, Dom h → ShapedHist h) (input : PublicInput)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List ColumnClaim)
    (hcl : cl.length ≤ 545) (h1 : OnePoint113 cl) :
    Decides Dom (restPubB deployedSegments prog s ρ (firstCandsWith fun _ ↦ L) input cl
        (keccakFrontB prog s ρ L))
      (pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (Spec.exPre fun pt ↦ pubFrontAt L hw hL input hlb cl hcl pt).D := by
  intro h₀ l hd hl hne
  have hpre : ∀ pt : Vector E (leanIsaInstance prog s).τmax,
      pubGuardB deployedSegments prog s ρ (firstCandsWith fun _ ↦ L) input cl
          (pt.toList.take (s.τ 5)) h₀ = true ↔
      ((OutLanesAt s cl pt.toList ∧ PubPre prog s (verifierLayout prog s) (famOf L)
          (toI prog s) (WireHolds prog s) cl input pt h₀) ∧
        StackShape (verifierLayout prog s).stackLog ρ h₀) := fun pt ↦ by
    simp only [pubGuardB, Bool.and_eq_true, outLanesB_iff, pubPreB_iff (listsC_famOf L),
      stackShapeB_iff hw (hD h₀ hd)]
  unfold Spec.exPre
  dsimp only
  split
  · next hex =>
    have hpt := hex.choose_spec
    have hp := pubPointOf_eq h1 hpt.1.1
    simp only [restPubB, hp, vecOf_take_take]
    rw [Bool.and_eq_true]
    have hd' := decides_pubFrontAt L hw hL hD input hlb cl hcl hex.choose h₀ l hd hl hne
    exact ⟨fun h ↦ hd'.1 h.2, fun h ↦ ⟨(hpre _).2 hpt, hd'.2 h⟩⟩
  · next hex =>
    simp only [iff_false, Bool.not_eq_true]
    unfold restPubB
    rcases pubPointOf cl with _ | p₀
    · rfl
    · show (_ && _) = false
      rw [Bool.and_eq_false_iff]
      exact .inl (Bool.eq_false_iff.2 fun h ↦ hex ⟨vecOf _ p₀, (hpre _).1 h⟩)

/-- **The oracles of a list are listed** by the list read on the instance. -/
theorem listsCands_oraclesOf :
    ListsCands (fun _ ↦ L.map fun q _ ↦ toI prog s q) (fun _ ↦ oraclesOf prog s L) := by
  intro _ o
  simp only [oraclesOf, List.mem_map, Set.mem_image, Set.mem_ofPred_eq]

end Phases

section Rest

variable {prog : LeanIsaProgram} {input : PublicInput}
  (Cl : (s : Sizes) → ℕ → List (Column (verifierLayout prog s).stackLog))
  {s : Sizes} {ρ : ℕ} {Dom : List Ev → Prop}
  (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
  (hL : {q | q ∈ Cl s ρ}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

/-- **`restFront`, decided**, from partly shaped histories. -/
theorem decides_restFront (hD : ∀ h, Dom h → ShapedHist h)
    (hlb : LayoutBounds (verifierLayout prog s)) :
    Decides Dom (restB deployedSegments prog input (fun s ρ _ ↦ Cl s ρ) s ρ
        (keccakFrontB prog s ρ (Cl s ρ)))
      ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (restFront (Cl s ρ) hw hL input hlb).D := by
  unfold restFront restB
  refine decides_congr (decides_bind' (decides_mono (decides_frame
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_retInv
      (decides_busTable prog s (listsCands_oraclesOf (Cl s ρ)) input _ _ _ _ _ _ _ _ _))))
    fun cl ↦ ?_)
  refine decides_dite (fun hcl ↦ decides_mono ?_) fun _ ↦ decides_mono decides_dead
  intro h₀ l hd
  exact decides_exPreFront (Cl s ρ) hw hL (fun _ hd' ↦ RetDom.shapedHist hD hd') input hlb cl hcl
    (onePoint113_of_retDom hd) h₀ l hd

include hw in
/-- **`FrontCommitPost`, decided** on partly shaped words, at sizes `s` with an admissible
stack. -/
theorem commitFrontB_iff {h : List Ev} (hs : ShapedHist h) :
    commitPostB deployedSegments prog input (fun s ρ _ ↦ Cl s ρ) (verifierLayout prog s, ρ) h =
        true ↔
      FrontCommitPost prog input s ρ (Cl s ρ) () h := by
  simp only [commitPostB, commitDoomB, sizesOf_verifierLayout, Bool.and_eq_true, FrontCommitPost,
    stackShapeB_iff hw hs]
  refine and_congr_left' ?_
  rcases hW : firstWord h with _ | W
  · simp [HDoom, hW]
  · simp only [firstCandsWith, hW, Option.isSome_some, true_and, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, HDoom, Option.some.injEq, exists_eq_left',
      RelDoom, oraclesOf, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro hq _ ⟨q, hq', rfl⟩ hin
      exact hq q hq' hin
    · intro hR q hq hin
      exact hR _ ⟨q, hq, rfl⟩ hin

include hw in
/-- **The stack's root at a list, decided**, from partly shaped histories. -/
theorem decides_commitFront {εmax T : ENNReal} (hT : T ≤ εmax)
    (hD : ∀ h₀, Dom h₀ → ShapedHist h₀) :
    Decides Dom
      (commitB deployedSegments prog input (fun s ρ _ ↦ Cl s ρ) (verifierLayout prog s, ρ))
      (commitStack (verifierLayout prog s).stackLog ρ)
      (commitSpec (FrontCommitPost prog input s ρ (Cl s ρ))
        (verifierLayout prog s).stackLog ρ hT).D := by
  refine decides_bind ?_ fun config ↦ ?_
  · cases Whir.ladder (verifierLayout prog s).stackLog ρ with
    | none => exact decides_fail
    | some c => exact decides_ret
  cases config with
  | nil => exact decides_fail
  | cons level rest =>
    refine decides_commitP fun h₀ word h0 hword ↦ ?_
    refine commitFrontB_iff Cl hw ?_
    obtain ⟨h₁, l, h1, hl, -, rfl⟩ := h0
    refine (shapedHist_of_reach hl (hD h₁ h1)) |> fun H ↦ shapedHist_append.2 ⟨H, fun c hc ↦ ?_⟩
    simp only [commits, List.mem_singleton] at hc
    subst hc
    exact hword

/-- **`realFront`, decided**, from partly shaped histories. -/
theorem decides_realFront (hD : ∀ h, Dom h → ShapedHist h)
    (hlb : LayoutBounds (verifierLayout prog s)) :
    Decides Dom (realB deployedSegments prog input (fun s ρ _ ↦ Cl s ρ) s ρ
        (keccakFrontB prog s ρ (Cl s ρ)))
      (veBody (publicInputDigest input) (verifierLayout prog s) ρ)
      (realFront (Cl s ρ) hw hL input hlb).D := by
  unfold realFront realB
  exact decides_bind' (decides_commitFront Cl hw _ hD) fun _ ↦
    decides_restFront Cl hw hL (fun _ hd ↦ RetDom.shapedHist hD hd) hlb

end Rest

/-! ## The whole program -/

section Whole

variable (prog : LeanIsaProgram) (input : PublicInput)
  (Cl : (s : Sizes) → ℕ → List (Column (verifierLayout prog s).stackLog))
  (hCl : ∀ s ρ, Whir.Admissible (verifierLayout prog s).stackLog ρ →
    {q | q ∈ Cl s ρ}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

/-- **`bodyFront`, decided** on the announced values, at the sizes read off the layout. -/
theorem decides_bodyFront {Dom : List Ev → Prop} (hD : ∀ h, Dom h → ShapedHist h)
    (a : Verifier.Layout × ℕ) :
    Decides (RetDom Dom (readAnnouncedSizes (bytecodeWords prog)) a)
      (match sizesOf a.1 with
        | some s => realB deployedSegments prog input (fun s ρ _ ↦ Cl s ρ) s a.2
            (keccakFrontB prog s a.2 (Cl s a.2))
        | none => fun _ _ ↦ false)
      (veBody (publicInputDigest input) a.1 a.2) (bodyFront prog input Cl hCl a).D := by
  intro h₀ l hd hl hne
  obtain ⟨_, l₀, _, _, ha, _⟩ := id hd
  have hex := good_of_readSizes prog ha
  unfold bodyFront
  split
  · next hex' =>
    rw [sizesOf_good hex'.choose_spec, Spec.congr_D]
    exact decides_realFront Cl _ _ (fun _ hd' ↦ RetDom.shapedHist hD hd') _ h₀ l hd
      (by rw [hex'.choose_spec.1] at hl; exact hl) hne
  · next hn => exact absurd hex hn

/-- **`frontSpec`, decided** by the computed doom's sequence, from the empty history. -/
theorem decides_frontSpec :
    Decides (fun h ↦ h = []) (leanVmB deployedSegments prog input (fun s ρ _ ↦ Cl s ρ)
        fun s ρ ↦ keccakFrontB prog s ρ (Cl s ρ))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (frontSpec prog input Cl hCl).D := by
  have hD : ∀ h : List Ev, h = [] → ShapedHist h := by
    rintro h rfl c hc
    simp [commits] at hc
  unfold frontSpec leanVmB
  refine decides_congr (decides_bind' ?_ fun _ ↦ decides_ret)
  unfold veFront readSizesSpec
  refine decides_bind' decides_dead fun a ↦ ?_
  obtain ⟨layout, ρ⟩ := a
  show Decides _ _ (veBody (publicInputDigest input) layout ρ) _
  exact decides_bodyFront prog input Cl hCl hD (layout, ρ)

/-- **The computed doom at the constant source `Cl` and the tail `true` decides `frontSpec`**,
from the empty history. -/
theorem decides_frontSpecWith :
    Decides (· = []) (fun _ l ↦ leanVmWith deployedSegments prog input (fun s ρ _ ↦ Cl s ρ)
        (fun _ _ _ _ _ _ _ ↦ true) l)
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (frontSpec prog input Cl hCl).D := by
  rintro h₀ l rfl hl hne
  exact decides_frontSpec prog input Cl hCl [] l rfl hl hne

end Whole

end
end Recursion.Density
