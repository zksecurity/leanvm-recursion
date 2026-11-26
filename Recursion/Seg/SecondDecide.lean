/-
  Recursion.Seg.SecondDecide

  The doom for two digests at two segment functions decides `leanVmSpec₂ σ`, and its groups are
  sparse.
-/

module

public import Recursion.Seg.SecondSpec
public import Recursion.Seg.SecondReads
public import Recursion.Seg.Sparse

/-!
# The doom for two digests at two segment functions, decided

The executable doom for two digests at segment functions `σ` (`doomAt₂ σ`) decides the doom of the
group specification `leanVmSpec₂ σ` on every reachable history (`doomAt₂_iff`), part by part, as
`doomAt σ` decides `leanVmSpec σ` (`Recursion/Seg/Decide.lean`): the stack's root on the candidates
that hold the second digest (`commitPostB₂_iff`, `decides_commitSpec₂`), the bus phase and the
table sumcheck on them (`decides_busTable`), the public input for two digests
(`decides_pubPhase₂`, `decides_pubPartAt₂`, `decides_exPrePub₂`), the Keccak reduction from at
most `551` claims (`decides_keccakPart₂`), and the assembly (`decides_leanVmSpec₂`).

`doomAt₂_sparse`: at a doomed reachable boundary the potential of `leanVmSpec₂ σ`, which bounds the
group's escape, is at most `2^-128` after the discount of the proof of work (`SegmentDoomSparse₂`).
`leanVmDoomDecides₂`: at Keccak's segments the doom is `leanVmCert₂`'s (`LeanVmDoomDecides₂`).
`leanVmSplitTest₂`: the doom for two digests at the two halves of the split experiment as a group
test, reading at most `2^37` half queries per group.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom hiding decides_ab decides_ab4 decides_gkr busAtB_iff decides_busTail4
  decides_busThen4 tableRelB_iff decides_tableSumcheck decides_tablePhase decides_busTable
  commitDoomB_iff commitPostB_iff decides_commitSpec claimsHoldB_iff auxB_iff pubPreB_iff
  pubPostB_iff decides_pubPhase decides_pubPartAt decides_exPrePub decides_gkrK decides_keccakPhase
  decides_keccakPart decides_restSpec decides_realSpec decides_bodySpec decides_leanVmSpec
  doomFrom_iff doomFrom_nil auxAt_take
open LeanVM.Protocol.Compile.Rom Recursion.Split
open scoped ENNReal

@[expose] public section

variable (σ : Segments) {Dom : List Ev → Prop}

/-! ## The public input for two digests -/

section Pub

variable {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ}
  {cs : List Ev → List (Column (verifierLayout prog s).stackLog)}
  {C : List Ev → Set (Column (verifierLayout prog s).stackLog)}

/-- **`pubPhaseSpec₂ σ`, decided.** -/
theorem decides_pubPhase₂ (hcs : ListsC cs C) (input : SecondDigest.PublicInput₂)
    (cl : List Verifier.ColumnClaim) (pt : Vector E (leanIsaInstance prog s).τmax)
    (hstable : CandsStable (verifierLayout prog s) C) {L₀ : ℕ}
    (hcard : ∀ h, (C h).ncard ≤ L₀) {εmax T : ENNReal} :
    Decides Dom (SecondDigest.pubPhaseB₂ σ prog s cs input cl (pt.toList.take (s.τ 5)))
      (SecondDigest.publicInputPhase₂ (verifierLayout prog s) (publicInputDigest input.first)
        (publicInputDigest input.second))
      (pubPhaseSpec₂ σ prog s C cl input.first input.second pt hstable hcard (εmax := εmax)
        (T := T)).D := by
  unfold pubPhaseSpec₂ SecondDigest.pubPhaseB₂
  exact decides_congr (decides_bind' decides_require fun _ ↦
    decides_bind' (decides_sampleE fun h₀ r _ ↦ pubPostB_iff σ hcs _ _ pt _) fun _ ↦ decides_ret)

/-- **`keccakPart σ` from at most `551` claims, decided** by the doom for two digests. -/
theorem decides_keccakPart₂ (hD : ∀ h, Dom h → ShapedHist h) (hcs : ListsC cs (Cs prog s ρ))
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dS : Sizes → ℕ → List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool}
    (hS : StackedDecides prog dS) (cl : List ColumnClaim) (hcl : cl.length ≤ 551) :
    Decides Dom (SecondDigest.keccakPartB₂ σ prog s ρ cs (dS s ρ) cl)
      (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      (keccakPart σ prog hw hlb 551 le_rfl cl hcl).D := by
  unfold keccakPart SecondDigest.keccakPartB₂
  refine decides_gbind (decides_gframe (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd))
    (decides_gretInv (decides_keccakPhase σ hcs _ _ _ _ cl))) fun r ↦ ?_
  exact decides_gdite (fun _ ↦ decides_toGroup (decides_mono (decides_ringPart
    (fun _ hd ↦ RetDom.shapedHist hD hd) hcs hw hS _ _ _)))
    fun _ ↦ decides_toGroup (decides_mono decides_dead)

open Classical in
/-- **`pubPartAt₂ σ`, decided.** -/
theorem decides_pubPartAt₂ (hD : ∀ h, Dom h → ShapedHist h) (hcs : ListsC cs (Cs prog s ρ))
    (input : SecondDigest.PublicInput₂) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (pt : Vector E (leanIsaInstance prog s).τmax)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ (cl' : List Verifier.ColumnClaim) (hcl' : cl'.length ≤ 551) {Dom' : List Ev → Prop},
      (∀ h, Dom' h → ShapedHist h) →
        Decides Dom' (dK cl') (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl')
          (keccakPart σ prog hw hlb 551 le_rfl cl' hcl').D) :
    Decides Dom (SecondDigest.pubPartB₂ σ prog s ρ cs input cl (pt.toList.take (s.τ 5)) dK)
      (SecondDigest.pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (pubPartAt₂ σ prog input hw hlb cl hcl pt).D := by
  unfold pubPartAt₂ SecondDigest.pubPartB₂
  refine decides_gdite_of (outLanesB_iff cl pt.toList) (fun _ ↦ ?_)
    fun _ ↦ decides_toGroup (decides_mono decides_dead)
  refine decides_gmono (decides_gbind (decides_gmono (decides_gframe
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_gretInv (decides_toGroup
      (decides_pubPhase₂ σ hcs input cl pt _ _))))) fun pc ↦ ?_)
  exact decides_gdite (fun _ ↦ decides_gmono (hK _ _ fun _ hd ↦ RetDom.shapedHist hD hd))
    fun _ ↦ decides_toGroup (decides_mono decides_dead)

variable {csPre : List Ev → List (Column (verifierLayout prog s).stackLog)}

open Classical in
/-- **The public input for two digests after the table sumcheck at `σ`** (`GroupSpec.exPre` over
`pubPartAt₂ σ`), decided at the point read off the claims. -/
theorem decides_exPrePub₂ (hD : ∀ h, Dom h → ShapedHist h) (input : SecondDigest.PublicInput₂)
    (hpre : ListsC csPre (SecondDigest.HoldingSecond prog s (Cs prog s ρ) input.second))
    (hcs : ListsC cs (Cs prog s ρ)) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (h1 : OnePoint113 cl)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ (cl' : List Verifier.ColumnClaim) (hcl' : cl'.length ≤ 551) {Dom' : List Ev → Prop},
      (∀ h, Dom' h → ShapedHist h) →
        Decides Dom' (dK cl') (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl')
          (keccakPart σ prog hw hlb 551 le_rfl cl' hcl').D) :
    Decides Dom (SecondDigest.restPubB₂ σ prog s ρ cs input csPre cl dK)
      (SecondDigest.pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (GroupSpec.exPre fun pt ↦ pubPartAt₂ σ prog input hw hlb cl hcl pt).D := by
  intro h₀ l hd hl hne
  have hguard : ∀ pt : Vector E (leanIsaInstance prog s).τmax,
      pubGuardB σ prog s ρ csPre input.first cl (pt.toList.take (s.τ 5)) h₀ = true ↔
      ((OutLanesAt s cl pt.toList ∧
          PubPre₂ σ prog s (Cs prog s ρ) cl input.first input.second pt h₀) ∧
        StackShape (verifierLayout prog s).stackLog ρ h₀) := fun pt ↦ by
    simp only [pubGuardB, Bool.and_eq_true, outLanesB_iff, pubPreB_iff σ hpre,
      stackShapeB_iff hw (hD h₀ hd)]
  unfold GroupSpec.exPre
  dsimp only
  split
  · next hex =>
    have hpt := hex.choose_spec
    have hp := pubPointOf_eq h1 hpt.1.1
    simp only [SecondDigest.restPubB₂, hp, vecOf_take_take]
    rw [Bool.and_eq_true]
    have hd' := decides_pubPartAt₂ σ hD hcs input hw hlb cl hcl hex.choose hK h₀ l hd hl hne
    exact ⟨fun h ↦ hd'.1 h.2, fun h ↦ ⟨(hguard _).2 hpt, hd'.2 h⟩⟩
  · next hex =>
    simp only [iff_false, Bool.not_eq_true]
    unfold SecondDigest.restPubB₂
    rcases pubPointOf cl with _ | p₀
    · rfl
    · show (_ && _) = false
      rw [Bool.and_eq_false_iff]
      exact .inl (Bool.eq_false_iff.2 fun h ↦ hex ⟨vecOf _ p₀, (hguard _).1 h⟩)

end Pub

/-! ## The stack's root -/

section Commit

variable (prog : LeanIsaProgram) (input : SecondDigest.PublicInput₂) {cands : CandSource prog}

/-- **`CommitPost₂ σ`, decided**, from a listing source. -/
theorem commitPostB₂_iff (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) {h : List Ev} (hs : ShapedHist h) :
    commitPostB σ prog input.first (SecondDigest.holdingSource prog input.second cands)
        (verifierLayout prog s, ρ) h = true ↔
      CommitPost₂ σ prog input (verifierLayout prog s, ρ) () h := by
  have e := stackLog_verifierLayout prog s
  simp only [commitPostB, commitDoomB, sizesOf_verifierLayout, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Option.isSome_iff_exists, CommitPost₂,
    stackShapeB_iff hw hs, SecondDigest.firstCandsWith_holding, List.mem_filter,
    decide_eq_true_eq]
  refine and_congr_left' ?_
  constructor
  · rintro ⟨⟨W, hW⟩, hq⟩
    refine ⟨s, W, rfl, hW, fun q hq' hsec ↦ ?_⟩
    have H := hq (castColumn e.symm q) ⟨by
      simp only [firstCandsWith, hW]
      rw [hc s ρ hw W, ← mem_candidates_castColumn e, castColumn_cast_symm]
      exact hq', by simp only [toI, castColumn_cast_symm]; exact hsec⟩
    simp only [toI, castColumn_cast_symm] at H
    exact H
  · rintro ⟨s', W, hs', hW, hq⟩
    obtain rfl := verifierLayout_injective prog hs'
    refine ⟨⟨W, hW⟩, fun q ⟨hq', hsec⟩ ↦ hq _ ?_ hsec⟩
    simp only [firstCandsWith, hW] at hq'
    exact (mem_candidates_castColumn e ρ W q).2 ((hc s ρ hw W q).1 hq')

/-- **The stack's root for two digests at `σ`, decided**, from partly shaped histories. -/
theorem decides_commitSpec₂ (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) {εmax T : ENNReal} (hT : T ≤ εmax)
    (hD : ∀ h₀, Dom h₀ → ShapedHist h₀) :
    Decides Dom (commitB σ prog input.first (SecondDigest.holdingSource prog input.second cands)
        (verifierLayout prog s, ρ))
      (commitStack (verifierLayout prog s).stackLog ρ)
      (commitSpec (CommitPost₂ σ prog input (verifierLayout prog s, ρ))
        (verifierLayout prog s).stackLog ρ hT).D := by
  refine decides_bind ?_ fun config ↦ ?_
  · cases Whir.ladder (verifierLayout prog s).stackLog ρ with
    | none => exact decides_fail
    | some c => exact decides_ret
  cases config with
  | nil => exact decides_fail
  | cons level rest =>
    refine decides_commitP fun h₀ word h0 hword ↦ ?_
    refine commitPostB₂_iff σ prog input hc hw ?_
    obtain ⟨h₁, l, h1, hl, -, rfl⟩ := h0
    refine (shapedHist_of_reach hl (hD h₁ h1)) |> fun H ↦ shapedHist_append.2 ⟨H, fun c hc ↦ ?_⟩
    simp only [commits, List.mem_singleton] at hc
    subst hc
    exact hword

end Commit

/-! ## The whole verifier -/

section Cert

variable (prog : LeanIsaProgram) (input : SecondDigest.PublicInput₂)

/-- `dK s ρ` decides the Keccak reduction at `σ` and what follows it from at most `551` claims,
from partly shaped histories, at admissible sizes. -/
def KeccakDecides₂ (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) :
    Prop :=
  ∀ (s : Sizes) (ρ : ℕ) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 551) {Dom : List Ev → Prop}, (∀ h, Dom h → ShapedHist h) →
      Decides Dom (dK s ρ cl) (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
        (keccakPart σ prog hw hlb 551 le_rfl cl hcl).D

variable {prog input} {cands : CandSource prog}

/-- **`restSpec₂ σ`, decided.** -/
theorem decides_restSpec₂ (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hD : ∀ h, Dom h → ShapedHist h) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides₂ σ prog dK) :
    Decides Dom (SecondDigest.restB₂ σ prog input cands s ρ (dK s ρ))
      ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        SecondDigest.pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (restSpec₂ σ prog input hw hlb).D := by
  unfold restSpec₂ SecondDigest.restB₂
  refine decides_gcongr (decides_gbind (decides_gmono (decides_gframe
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_gretInv (decides_toGroup
      (decides_busTable σ prog s (SecondDigest.listsCands_candsOf₂ input hc hw) input.first _ _ _
        _ _ _ _ _ _)))))
    fun cl ↦ ?_)
  refine decides_gdite (fun hcl ↦ decides_gmono ?_) fun _ ↦
    decides_toGroup (decides_mono decides_dead)
  intro h₀ l hd
  exact decides_exPrePub₂ σ (fun _ hd' ↦ RetDom.shapedHist hD hd') input
    (SecondDigest.listsC_holding hc hw) (listsC_firstCandsWith hc hw) hw hlb cl hcl
    (onePoint113_of_retDom hd) (hK s ρ hw hlb) h₀ l hd

/-- **`realSpec₂ σ`, decided.** -/
theorem decides_realSpec₂ (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hD : ∀ h, Dom h → ShapedHist h) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides₂ σ prog dK) :
    Decides Dom (SecondDigest.realB₂ σ prog input cands s ρ (dK s ρ))
      (SecondDigest.veBody₂ (publicInputDigest input.first) (publicInputDigest input.second)
        (verifierLayout prog s) ρ)
      (realSpec₂ σ prog input hw hlb).D := by
  unfold realSpec₂ SecondDigest.realB₂
  exact decides_gbind (decides_toGroup (decides_commitSpec₂ σ prog input hc hw _ hD)) fun _ ↦
    decides_restSpec₂ σ hc (fun _ hd ↦ RetDom.shapedHist hD hd) hw hlb hK

/-- **`bodySpec₂ σ`, decided** on the announced values. -/
theorem decides_bodySpec₂ (hc : ListsStacks prog cands) (hD : ∀ h, Dom h → ShapedHist h)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides₂ σ prog dK) (a : Verifier.Layout × ℕ) :
    Decides (RetDom Dom (readAnnouncedSizes (bytecodeWords prog)) a)
      (match sizesOf a.1 with
        | some s => SecondDigest.realB₂ σ prog input cands s a.2 (dK s a.2)
        | none => fun _ _ ↦ false)
      (SecondDigest.veBody₂ (publicInputDigest input.first) (publicInputDigest input.second) a.1
        a.2) (bodySpec₂ σ prog input a).D := by
  intro h₀ l hd hl hne
  obtain ⟨_, l₀, _, _, ha, _⟩ := id hd
  have hex := good_of_readSizes prog ha
  unfold bodySpec₂
  split
  · next hex' =>
    rw [sizesOf_good hex'.choose_spec, GroupSpec.congr_D]
    exact decides_realSpec₂ σ hc (fun _ hd' ↦ RetDom.shapedHist hD hd') _ _ hK h₀ l hd
      (by rw [hex'.choose_spec.1] at hl; exact hl) hne
  · next hn => exact absurd hex hn

/-- **`leanVmSpec₂ σ`, decided** from the empty history. -/
theorem decides_leanVmSpec₂ (hc : ListsStacks prog cands)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides₂ σ prog dK) :
    Decides (fun h ↦ h = []) (SecondDigest.leanVmB₂ σ prog input cands dK)
      (SecondDigest.leanVmVerifierProgram₂ (bytecodeWords prog) (publicInputDigest input.first)
        (publicInputDigest input.second))
      (leanVmSpec₂ σ prog input).D := by
  have hD : ∀ h : List Ev, h = [] → ShapedHist h := by
    rintro h rfl c hc
    simp [commits] at hc
  unfold leanVmSpec₂ SecondDigest.leanVmB₂
  refine decides_gcongr (decides_gbind ?_ fun _ ↦ decides_toGroup (decides_mono decides_ret))
  unfold veSpec₂ readSizesSpec
  refine decides_gbind (decides_toGroup decides_dead) fun a ↦ ?_
  obtain ⟨layout, ρ⟩ := a
  show Decides _ _ (SecondDigest.veBody₂ (publicInputDigest input.first)
    (publicInputDigest input.second) layout ρ) _
  exact decides_bodySpec₂ σ (input := input) hc hD hK (layout, ρ)

theorem leanVmSpec₂_D_nil : ¬ (leanVmSpec₂ σ prog input).D [] [] := by
  unfold leanVmSpec₂
  rw [GroupSpec.congr_D]
  intro h
  have h1 := (gbindD_nil (veSpec₂ σ prog input) _ []).1 h
  unfold veSpec₂ at h1
  have h2 := (gbindD_nil _ _ []).1 h1
  unfold readSizesSpec at h2
  exact h2

/-- **The executable doom for two digests at `σ` decides the doom of `leanVmSpec₂ σ`** on every
reachable history. -/
theorem doomAt₂_iff {h : List Ev} (hr : (SecondDigest.programOf₂ prog input).Reachable h) :
    SecondDigest.doomAt₂ σ prog input h = true ↔ (leanVmSpec₂ σ prog input).D [] h := by
  by_cases hne : h = []
  · subst hne
    rw [SecondDigest.doomAt₂, SecondDigest.leanVmWith₂, SecondDigest.leanVmB₂_nil]
    exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h (leanVmSpec₂_D_nil σ)⟩
  · exact decides_leanVmSpec₂ σ (listsStacks_stackCands prog)
      (fun _ _ hw hlb cl hcl _ hD ↦ decides_keccakPart₂ σ hD
        (listsC_firstCandsWith (listsStacks_stackCands prog) hw) hw hlb
        (stackedDecides (listsStacks_stackCands prog)) cl hcl) [] h rfl
      (VerifierProgram.reach_nil_iff.2 hr) hne

end Cert

/-! ## The groups -/

section Sparse

variable (prog : LeanIsaProgram) (input : SecondDigest.PublicInput₂)

/-- **The escape of a group of the doom for two digests at `σ` is at most the potential** of
`leanVmSpec₂ σ`. -/
theorem doomAt₂_esc_le {h : List Ev} {p : VerifierProgram Bool}
    (hr : (SecondDigest.programOf₂ prog input).Reachable h)
    (ha : (SecondDigest.programOf₂ prog input).after h = some p) :
    esc (fun h ↦ SecondDigest.doomAt₂ σ prog input h = true) h p ≤
      (leanVmSpec₂ σ prog input).V [] h := by
  have hle := Density.esc_le_esc (P := SecondDigest.programOf₂ prog input) (h := h)
    (D := fun h ↦ SecondDigest.doomAt₂ σ prog input h = true)
    (D' := (leanVmSpec₂ σ prog input).D [])
    (fun l hl _ hD ↦ (doomAt₂_iff σ hl).2 hD) p [] (by simpa using hr) (by simpa using ha)
    (fun _ he ↦ by simp at he)
  simp only [List.append_nil] at hle
  exact hle.trans (GroupSpec.esc_le_V _ p hr ha)

/-- **The groups of the doom for two digests at two segment functions are sparse.** -/
theorem doomAt₂_sparse : SegmentDoomSparse₂ := by
  intro σ prog input h p hr hb ha hD
  have hne : h ≠ [] := by
    rintro rfl
    exact absurd hD (by
      rw [SecondDigest.doomAt₂, SecondDigest.leanVmWith₂, SecondDigest.leanVmB₂_nil]
      exact Bool.false_ne_true)
  rw [min_eq_left (SecondDigest.grindBits_le_of_reachable₂ _ _ _ hr)]
  calc (2⁻¹ : ℝ≥0∞) ^ grindBits h * esc (fun h ↦ SecondDigest.doomAt₂ σ prog input h = true) h p
      ≤ (2⁻¹ : ℝ≥0∞) ^ grindBits h * (leanVmSpec₂ σ prog input).V [] h := by
        gcongr
        exact doomAt₂_esc_le σ prog input hr ha
    _ ≤ 2⁻¹ ^ 128 :=
        (leanVmSpec₂ σ prog input).bound (VerifierProgram.reach_nil_iff.2 hr) hne
          ((endsMove_iff_boundary hne).2 hb) ((doomAt₂_iff σ hr).1 hD)

/-- **At Keccak's segments the doom for two digests is the certificate's.** -/
theorem leanVmDoomDecides₂ : LeanVmDoomDecides₂ :=
  fun prog _ _ hr ↦ SecondDigest.leanVmWith₂_iff (listsStacks_stackCands prog) hr

/-- **Along the group from `h`, the doom for two digests at the two halves reads the pair only
at the half queries of `h`.** -/
theorem splitDoom₂_reads {h : List Ev} (T T' : PermutationPair)
    (hT : ∀ q ∈ splitKeys prog h, T.ans q = T'.ans q) {h' : List Ev} (hp : h <+: h')
    (hn : NoBnd h h') : (splitDoom₂ prog input T h' ↔ splitDoom₂ prog input T' h') := by
  unfold splitDoom₂
  rw [doomAt₂_readsKeys prog input (pairSegments T) (pairSegments T') h h' hp hn fun k hk ↦ by
    rw [← ans_segmentQuery, ← ans_segmentQuery]
    exact hT _ (Finset.mem_image_of_mem _ hk)]

/-- **The doom for two digests at the two halves as a group test** of the split experiment: at
most `2^37` half queries per group, escapes at most `2^-128`. -/
def leanVmSplitTest₂ :
    ∀ input, GroupTest (SecondDigest.programOf₂ prog input) (2 ^ 37) ((2 : ℝ≥0∞)⁻¹ ^ 128) :=
  fun input ↦ {
    D := splitDoom₂ prog input
    keys := splitKeys prog
    card_keys := fun h _ _ ↦ splitKeys_card_le prog h
    reads := fun _ _ _ T T' hT _ hp hn ↦ splitDoom₂_reads prog input T T' hT hp hn
    sparse := fun T _ _ hr hb ha hD ↦ doomAt₂_sparse (pairSegments T) prog input hr hb ha hD }

/-- **At a pair whose halves are Keccak's segments, the doom for two digests at the two halves is
the certificate's** on reachable histories. -/
theorem splitDoom₂_iff {T : PermutationPair} (hT : pairSegments T = deployedSegments) {h : List Ev}
    (hr : (SecondDigest.programOf₂ prog input).Reachable h) :
    splitDoom₂ prog input T h ↔ (SecondDigest.leanVmCert₂ prog input).D h := by
  unfold splitDoom₂
  rw [hT]
  exact leanVmDoomDecides₂ prog input h hr

end Sparse

end
end Recursion.Seg
