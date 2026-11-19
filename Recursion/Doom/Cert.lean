/-
  Recursion.Doom.Cert

  The executable doom of leanVM's certificate decides it on every run, for a decided
  continuation from the Keccak reduction on.
-/

module

public import RecursionStatement.Doom.Cert
public import Recursion.Doom.Pub
public import Recursion.Doom.Table

/-!
# The certificate's doom

`decides_restSpec`, `decides_realSpec`, `decides_bodySpec` (on announced values, at the sizes
`sizesOf` reads off the layout: the value `bodySpec` chooses, `sizesOf_good`), `decides_leanVmSpec`,
and **`doomFrom_iff`**: on every reachable history of the verifier, `doomFrom deployedSegments
cands dK` is leanVM's doom `(leanVmCert prog input).D`, given a source `cands` listing the
candidates (`ListsStacks`) and `dK` deciding the Keccak reduction and what follows it
(`KeccakDecides`).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- `dK s ρ` decides the Keccak reduction, ring switching and the opening (`keccakPart`) after
any claims, from partly shaped histories, at admissible sizes. -/
def KeccakDecides (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) : Prop :=
  ∀ (s : Sizes) (ρ : ℕ) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 549) {Dom : List Ev → Prop}, (∀ h, Dom h → ShapedHist h) →
      Decides Dom (dK s ρ cl) (keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
        (keccakPart (prog := prog) (s := s) (ρ := ρ) hw hlb cl hcl).D

variable {prog input} {cands : CandSource prog}

/-- **A listing source, read on the instance, lists `candsOf`.** -/
theorem listsCands_candsOf (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) :
    ListsCands (fun W ↦ (cands s ρ W).map fun q _ ↦ toI prog s q) (candsOf prog s ρ thrOf) := by
  have e := stackLog_verifierLayout prog s
  intro W o
  simp only [candsOf, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨toI prog s q, (mem_candidates_castColumn e ρ W q).2 ((hc s ρ hw W q).1 hq), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨castColumn e.symm q, (hc s ρ hw W _).2 ?_, by rw [toI, castColumn_cast_symm]⟩
    rw [← mem_candidates_castColumn e, castColumn_cast_symm]
    exact hq

theorem onePoint113_of_retDom {Dom : List Ev → Prop} {layout : Verifier.Layout}
    {cl : List Verifier.ColumnClaim} {h : List Ev}
    (hd : RetDom Dom ((verifyBusBalance computedBytecodeValue layout).bind (tablePhaseClaims layout))
      cl h) : OnePoint113 cl := by
  obtain ⟨_, l, _, _, ha, _⟩ := hd
  exact retOK_busTable_point layout l cl ha

/-- **`restSpec`, decided**, from partly shaped histories. -/
theorem decides_restSpec (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ} {Dom : List Ev → Prop}
    (hD : ∀ h, Dom h → ShapedHist h) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides prog dK) :
    Decides Dom (restB deployedSegments prog input cands s ρ (dK s ρ))
      ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (restSpec input hw hlb).D := by
  unfold restSpec restB
  refine decides_congr (decides_bind' (decides_mono (decides_frame
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_retInv
      (decides_busTable prog s (listsCands_candsOf hc hw) input _ _ _ _ _ _ _ _ _))))
    fun cl ↦ ?_)
  refine decides_dite (fun hcl ↦ decides_mono ?_) fun _ ↦ decides_mono decides_dead
  intro h₀ l hd
  exact decides_exPrePub (fun _ hd' ↦ RetDom.shapedHist hD hd') (listsC_firstCandsWith hc hw) input
    hw hlb cl hcl
    (onePoint113_of_retDom hd) (hK s ρ hw hlb) h₀ l hd

/-- **`realSpec`, decided**, from partly shaped histories. -/
theorem decides_realSpec (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ} {Dom : List Ev → Prop}
    (hD : ∀ h, Dom h → ShapedHist h) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides prog dK) :
    Decides Dom (realB deployedSegments prog input cands s ρ (dK s ρ))
      (veBody (publicInputDigest input) (verifierLayout prog s) ρ)
      (realSpec input hw hlb).D := by
  unfold realSpec realB
  exact decides_bind' (decides_commitSpec prog input hc hw _ hD) fun _ ↦
    decides_restSpec hc (fun _ hd ↦ RetDom.shapedHist hD hd) hw hlb hK

/-- **`bodySpec`, decided** on the announced values: at the sizes read off the layout, the value
`bodySpec` chooses. -/
theorem decides_bodySpec (hc : ListsStacks prog cands) {Dom : List Ev → Prop}
    (hD : ∀ h, Dom h → ShapedHist h)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides prog dK) (a : Verifier.Layout × ℕ) :
    Decides (RetDom Dom (readAnnouncedSizes (bytecodeWords prog)) a)
      (match sizesOf a.1 with
        | some s => realB deployedSegments prog input cands s a.2 (dK s a.2)
        | none => fun _ _ ↦ false)
      (veBody (publicInputDigest input) a.1 a.2) (bodySpec prog input a).D := by
  intro h₀ l hd hl hne
  obtain ⟨_, l₀, _, _, ha, _⟩ := id hd
  have hex := good_of_readSizes prog ha
  unfold bodySpec
  split
  · next hex' =>
    rw [sizesOf_good hex'.choose_spec, Spec.congr_D]
    exact decides_realSpec hc (fun _ hd' ↦ RetDom.shapedHist hD hd') _ _ hK h₀ l hd
      (by rw [hex'.choose_spec.1] at hl; exact hl) hne
  · next hn => exact absurd hex hn

/-- **`leanVmSpec`, decided**, from the empty history. -/
theorem decides_leanVmSpec (hc : ListsStacks prog cands)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides prog dK) :
    Decides (fun h ↦ h = []) (leanVmB deployedSegments prog input cands dK)
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (leanVmSpec prog input).D := by
  have hD : ∀ h : List Ev, h = [] → ShapedHist h := by
    rintro h rfl c hc
    simp [commits] at hc
  unfold leanVmSpec leanVmB
  refine decides_congr (decides_bind' ?_ fun _ ↦ decides_mono decides_ret)
  unfold veSpec readSizesSpec
  refine decides_bind' decides_dead fun a ↦ ?_
  obtain ⟨layout, ρ⟩ := a
  show Decides _ _ (veBody (publicInputDigest input) layout ρ) _
  exact decides_bodySpec (input := input) hc hD hK (layout, ρ)

/-! ## The empty history -/

theorem bindD_nil {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {Q : β → List Ev → Prop}
    {εmax Lp Lf T : ENNReal} (S : Spec p Pre Post εmax Lp Lf)
    (F : ∀ a, Spec (f a) (Post a) Q εmax Lf T) (h₀ : List Ev) :
    (S.bind F).D h₀ [] ↔ S.D h₀ [] := by
  rw [Spec.bind_D]
  rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
  · exact Spec.bindD_none hs
  · rw [Spec.bindD_some hs]
    obtain ⟨he, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
    exact ⟨fun h ↦ h.1 rfl, fun h ↦ ⟨fun _ ↦ h, (F a).start_D _ (S.post .nil ha h)⟩⟩

theorem bindB_nil {α : Type} (p : VerifierProgram α) (dS : List Ev → List Ev → Bool)
    (dF : α → List Ev → List Ev → Bool) (h₀ : List Ev) : bindB p dS dF h₀ [] = dS h₀ [] := by
  unfold bindB
  rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
  · rfl
  · obtain ⟨he, -⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
    rfl

theorem leanVmCert_D_nil : ¬ (leanVmCert prog input).D [] := by
  show ¬ (leanVmSpec prog input).D [] []
  unfold leanVmSpec
  rw [Spec.congr_D]
  intro h
  have h1 := (bindD_nil (veSpec prog input) _ []).1 h
  unfold veSpec at h1
  have h2 := (bindD_nil _ _ []).1 h1
  unfold readSizesSpec at h2
  exact h2

theorem doomFrom_nil {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool} :
    doomFrom deployedSegments prog input cands dK [] = false := by
  rw [doomFrom, leanVmB, bindB_nil, bindB_nil]

/-- **The certificate's doom, decided on every run.** -/
theorem doomFrom_iff (hc : ListsStacks prog cands)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides prog dK) {h : List Ev}
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable h) :
    doomFrom deployedSegments prog input cands dK h = true ↔ (leanVmCert prog input).D h := by
  by_cases hne : h = []
  · subst hne
    rw [doomFrom_nil]
    exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h leanVmCert_D_nil⟩
  · exact decides_leanVmSpec hc hK [] h rfl (VerifierProgram.reach_nil_iff.2 hr) hne

end
end Recursion.Doom
