/-
  Recursion.SecondDigest.Doom

  The executable doom of the verifier with a second public digest, with a source of candidates
  and a tail, and that it decides the doom of its certificate on every run.
-/

module

public import Recursion.SecondDigest.Facts
public import Recursion.Doom

/-!
# The doom of the verifier with a second public digest, computed

`leanVmWith₂ prog input cands tail` computes the doom of `leanVmSpec₂` as `Doom.leanVmWith` does
leanVM's (`RecursionStatement/Doom/`), at Keccak's segments, from a source of candidates `cands`
and the doom `tail` after the stacked opening's batching challenge. It differs from leanVM's in
the phases `leanVmSpec₂` changes:

* up to the public input it reads the candidates of `cands` that hold the second digest
  (`holdingSource`): the stack's root (`commitB` at that source, `CommitPost₂`), the bus phase and
  the table sumcheck (`candsOf₂`) and the public input's precondition (`PubPre₂`);
* the public input is the phase for two digests (`pubPhaseB₂`, `pubPartB₂`, `restPubB₂`): the
  layout check, the challenge, and `PubPost` with the six claims on all candidates of `cands`;
* the Keccak reduction starts from at most `551` claims and returns at most `552`
  (`keccakPartB₂`).

The phases after the public input are leanVM's (`ringPartB`, `stackedWithB`).

**`leanVmWith₂_iff`**: at a source listing the candidates and the WHIR opening as the tail, on every
reachable history of the verifier, the computed doom is `leanVmCert₂`'s.
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom

@[expose] public section

/-! ## The computed doom -/

section Defs

variable (σ : Segments) (prog : LeanIsaProgram)

noncomputable instance instDecidableStackHoldsSecondDigest (s : Sizes) (second : PublicInput)
    (q : Column (leanIsaInstance prog s).μ) : Decidable (StackHoldsSecondDigest prog s second q) := by
  unfold StackHoldsSecondDigest
  infer_instance

/-- **The candidates of a source that hold the second digest.** -/
noncomputable def holdingSource (second : PublicInput) (cands : CandSource prog) : CandSource prog :=
  fun s ρ W ↦ (cands s ρ W).filter fun q ↦
    decide (StackHoldsSecondDigest prog s second (toI prog s q))

variable (s : Sizes) (ρ : ℕ) (cs : List Ev → List (Column (verifierLayout prog s).stackLog))
  (input : PublicInput₂)

/-- **`pubPhaseSpec₂`'s doom** at `σ`, at a point with low coordinates `p`: the layout check, the
challenge, and `PubPost` with the six claims. -/
noncomputable def pubPhaseB₂ (cl : List Verifier.ColumnClaim) (p : List E) : List Ev → List Ev → Bool :=
  bindB (VerifierProgram.require (MemoryHasFourWords (verifierLayout prog s))) noneB fun _ ↦
    bindB VerifierProgram.sampleChallenge
      (sampleB fun r h ↦ pubPostB σ prog s cs cl
        (pubClaims₂ prog s input.first input.second r) p h) fun _ ↦ noneB

/-- **`pubPartAt₂`'s doom** at `σ`, at a point with low coordinates `p`, followed by the doom
`dK` of the Keccak reduction from the claims. -/
noncomputable def pubPartB₂ (cl : List Verifier.ColumnClaim) (p : List E)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  if outLanesB s cl p then
    bindB (publicInputPhase₂ (verifierLayout prog s) (publicInputDigest input.first)
        (publicInputDigest input.second))
      (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (pubPhaseB₂ σ prog s cs input cl p))
      fun pc ↦ if pc.length ≤ 6 then dK (cl ++ pc) else fun _ _ ↦ false
  else fun _ _ ↦ false

/-- **The doom after the table sumcheck** at `σ`, at the point read off the claims: the
public-input guard on the candidates `csPre` that hold the second digest, and the doom of the
public input for two digests and what follows it. -/
noncomputable def restPubB₂ (csPre : List Ev → List (Column (verifierLayout prog s).stackLog))
    (cl : List Verifier.ColumnClaim) (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) :
    List Ev → List Ev → Bool :=
  match pubPointOf cl with
  | some p₀ =>
    let p := (vecOf (leanIsaInstance prog s).τmax p₀).toList.take (s.τ 5)
    fun h₀ l ↦ pubGuardB σ prog s ρ csPre input.first cl p h₀ &&
      pubPartB₂ σ prog s ρ cs input cl p dK h₀ l
  | none => fun _ _ ↦ false

/-- **`keccakPart₂`'s doom** at `σ`: the Keccak phase with the stack's shape, then `ringPartB dS`
for at most `552` claims. -/
noncomputable def keccakPartB₂ (dS : List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool)
    (cl : List ColumnClaim) : List Ev → List Ev → Bool :=
  bindB (keccakPhaseClaims (verifierLayout prog s) cl)
    (frameB (stackShapeB (verifierLayout prog s).stackLog ρ) (keccakPhaseKB σ prog s cs cl)) fun r ↦
    if r.1.length ≤ 552 then ringPartB prog s ρ cs dS r.1 r.2.1 r.2.2 else fun _ _ ↦ false

end Defs

section Chain

variable (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput₂)

/-- **`restSpec₂`'s doom** at `σ`: the bus phase and the table sumcheck on the candidates that
hold the second digest with the stack's shape, then the public input, followed by `dK`. -/
noncomputable def restB₂ (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind
      (tablePhaseClaims (verifierLayout prog s)))
    (frameB (stackShapeB (verifierLayout prog s).stackLog ρ)
      (busTableB σ prog s (fun W ↦ (holdingSource prog input.second cands s ρ W).map
        fun q _ ↦ toI prog s q) input.first)) fun cl ↦
    if cl.length ≤ 545 then
      restPubB₂ σ prog s ρ (firstCandsWith (cands s ρ)) input
        (firstCandsWith (holdingSource prog input.second cands s ρ)) cl dK
    else fun _ _ ↦ false

/-- **`realSpec₂`'s doom** at `σ`: the stack's root on the candidates that hold the second
digest, then `restB₂`. -/
noncomputable def realB₂ (cands : CandSource prog) (s : Sizes) (ρ : ℕ)
    (dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool) : List Ev → List Ev → Bool :=
  bindB (commitStack (verifierLayout prog s).stackLog ρ)
    (commitB σ prog input.first (holdingSource prog input.second cands) (verifierLayout prog s, ρ))
    fun _ ↦ restB₂ σ prog input cands s ρ dK

/-- **`leanVmSpec₂`'s doom** at `σ`, for the doom `dK s ρ` of what follows the public input. -/
noncomputable def leanVmB₂ (cands : CandSource prog)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) :
    List Ev → List Ev → Bool :=
  bindB (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second))
    (bindB (readAnnouncedSizes (bytecodeWords prog)) (fun _ _ ↦ false) fun a ↦
      match sizesOf a.1 with
      | some s => realB₂ σ prog input cands s a.2 (dK s a.2)
      | none => fun _ _ ↦ false)
    fun _ ↦ noneB

/-- **The doom of the verifier with a second public digest, computed**, at Keccak's segments, with
the stack's candidates from the source `cands` and the doom `tail` after the stacked opening's
batching challenge. -/
noncomputable def leanVmWith₂ (cands : CandSource prog) (tail : DoomTail prog) (h : List Ev) : Bool :=
  leanVmB₂ deployedSegments prog input cands (fun s ρ ↦ keccakPartB₂ deployedSegments prog s ρ
    (firstCandsWith (cands s ρ)) fun cl y ↦ stackedWithB (verifierLayout prog s).stackLog ρ
      (stackClaims prog s cl y) (cands s ρ) (tail s ρ cl y)) [] h

end Chain

/-! ## The candidates that hold the second digest -/

section Lists

variable {prog : LeanIsaProgram} {second : PublicInput} {cands : CandSource prog}

theorem firstCandsWith_holding (s : Sizes) (ρ : ℕ) (h : List Ev) :
    firstCandsWith (holdingSource prog second cands s ρ) h =
      (firstCandsWith (cands s ρ) h).filter fun q ↦
        decide (StackHoldsSecondDigest prog s second (toI prog s q)) := by
  unfold firstCandsWith
  cases firstWord h <;> rfl

/-- **The source's candidates that hold the second digest list `HoldingSecond`.** -/
theorem listsC_holding (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) :
    ListsC (firstCandsWith (holdingSource prog second cands s ρ))
      (HoldingSecond prog s (Cs prog s ρ) second) := by
  intro h q
  rw [firstCandsWith_holding, List.mem_filter, listsC_firstCandsWith hc hw h q, decide_eq_true_iff]
  rfl

/-- **The source's candidates that hold the second digest, read on the instance, list
`candsOf₂`.** -/
theorem listsCands_candsOf₂ (input : PublicInput₂) {cands : CandSource prog}
    (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) :
    ListsCands (fun W ↦ (holdingSource prog input.second cands s ρ W).map fun q _ ↦ toI prog s q)
      (candsOf₂ prog input s ρ) := by
  have e := stackLog_verifierLayout prog s
  intro W o
  simp only [candsOf₂, holdingSource, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨hq, hs⟩, rfl⟩
    exact ⟨toI prog s q, ⟨(mem_candidates_castColumn e ρ W q).2 ((hc s ρ hw W q).1 hq), hs⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hs⟩, rfl⟩
    refine ⟨castColumn e.symm q, ⟨(hc s ρ hw W _).2 ?_, ?_⟩, by simp only [toI, castColumn_cast_symm]⟩
    · rw [← mem_candidates_castColumn e, castColumn_cast_symm]
      exact hq
    · simp only [toI, castColumn_cast_symm]
      exact hs

/-- **The commitment's doom for two digests, decided**, from a listing source. -/
theorem commitPostB₂_iff (input : PublicInput₂) (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) {h : List Ev} (hs : ShapedHist h) :
    commitPostB deployedSegments prog input.first (holdingSource prog input.second cands)
        (verifierLayout prog s, ρ) h = true ↔
      CommitPost₂ prog input (verifierLayout prog s, ρ) () h := by
  have e := stackLog_verifierLayout prog s
  simp only [commitPostB, commitDoomB, sizesOf_verifierLayout, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Option.isSome_iff_exists, CommitPost₂,
    stackShapeB_iff hw hs, firstCandsWith_holding, List.mem_filter, decide_eq_true_eq]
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

/-- **The stack's root for two digests, decided**, from partly shaped histories. -/
theorem decides_commitSpec₂ (input : PublicInput₂) (hc : ListsStacks prog cands) {s : Sizes}
    {ρ : ℕ} (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) {εmax T : ENNReal}
    (hT : T ≤ εmax) {Dom : List Ev → Prop} (hD : ∀ h₀, Dom h₀ → ShapedHist h₀) :
    Decides Dom (commitB deployedSegments prog input.first (holdingSource prog input.second cands)
        (verifierLayout prog s, ρ))
      (commitStack (verifierLayout prog s).stackLog ρ)
      (commitSpec (CommitPost₂ prog input (verifierLayout prog s, ρ))
        (verifierLayout prog s).stackLog ρ hT).D := by
  refine decides_bind ?_ fun config ↦ ?_
  · cases Whir.ladder (verifierLayout prog s).stackLog ρ with
    | none => exact decides_fail
    | some c => exact decides_ret
  cases config with
  | nil => exact decides_fail
  | cons level rest =>
    refine decides_commitP fun h₀ word h0 hword ↦ ?_
    refine commitPostB₂_iff input hc hw ?_
    obtain ⟨h₁, l, h1, hl, -, rfl⟩ := h0
    refine (shapedHist_of_reach hl (hD h₁ h1)) |> fun H ↦ shapedHist_append.2 ⟨H, fun c hc ↦ ?_⟩
    simp only [commits, List.mem_singleton] at hc
    subst hc
    exact hword

end Lists

/-! ## The doom, decided -/

section Decide

variable {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ}
  {cs : List Ev → List (Column (verifierLayout prog s).stackLog)}
  {C : List Ev → Set (Column (verifierLayout prog s).stackLog)}

/-- **`pubPhaseSpec₂`, decided**, over a list source holding the candidates `C`. -/
theorem decides_pubPhase₂ {Dom : List Ev → Prop} (hcs : ListsC cs C) (input : PublicInput₂)
    (cl : List Verifier.ColumnClaim) (pt : Vector E (leanIsaInstance prog s).τmax)
    (hstable : CandsStable (verifierLayout prog s) C) {L₀ : ℕ}
    (hcard : ∀ h, (C h).ncard ≤ L₀) {εmax T : ENNReal} :
    Decides Dom (pubPhaseB₂ deployedSegments prog s cs input cl (pt.toList.take (s.τ 5)))
      (publicInputPhase₂ (verifierLayout prog s) (publicInputDigest input.first)
        (publicInputDigest input.second))
      (pubPhaseSpec₂ prog s C cl input.first input.second pt hstable hcard (εmax := εmax)
        (T := T)).D := by
  unfold pubPhaseSpec₂ pubPhaseB₂
  exact decides_congr (decides_bind' decides_require fun _ ↦
    decides_bind' (decides_sampleE fun h₀ r _ ↦ pubPostB_iff hcs _ _ pt _) fun _ ↦ decides_ret)

/-- The public input for two digests, then the Keccak reduction. -/
abbrev pubProg₂ (input : PublicInput₂) (cl : List Verifier.ColumnClaim) : VerifierProgram Unit :=
  (publicInputPhase₂ (verifierLayout prog s) (publicInputDigest input.first)
    (publicInputDigest input.second)).bind fun pc ↦
    keccakProg (prog := prog) (s := s) (ρ := ρ) (cl ++ pc)

/-- **`keccakPart₂`, decided**, from partly shaped histories, over a list source holding `Cs`,
given a decided stacked opening. -/
theorem decides_keccakPart₂ {Dom : List Ev → Prop} (hD : ∀ h, Dom h → ShapedHist h)
    (hcs : ListsC cs (Cs prog s ρ)) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dS : Sizes → ℕ → List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool}
    (hS : StackedDecides prog dS) (cl : List ColumnClaim) (hcl : cl.length ≤ 551) :
    Decides Dom (keccakPartB₂ deployedSegments prog s ρ cs (dS s ρ) cl)
      (keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      (keccakPart₂ (prog := prog) (s := s) (ρ := ρ) hw hlb cl hcl).D := by
  unfold keccakPart₂ keccakPartB₂
  refine decides_bind' (decides_frame (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd))
    (decides_retInv (decides_keccakPhase hcs _ _ _ _ cl))) fun r ↦ ?_
  exact decides_dite (fun _ ↦ decides_mono (decides_ringPart (fun _ hd ↦ RetDom.shapedHist hD hd)
    hcs hw hS _ _ _)) fun _ ↦ decides_mono decides_dead

open Classical in
/-- **`pubPartAt₂`, decided**, from partly shaped histories, over a list source holding `Cs`,
given a decided Keccak reduction. -/
theorem decides_pubPartAt₂ {Dom : List Ev → Prop} (hD : ∀ h, Dom h → ShapedHist h)
    (hcs : ListsC cs (Cs prog s ρ)) (input : PublicInput₂)
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (pt : Vector E (leanIsaInstance prog s).τmax)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ (cl' : List Verifier.ColumnClaim) (hcl' : cl'.length ≤ 551) {Dom' : List Ev → Prop},
      (∀ h, Dom' h → ShapedHist h) →
        Decides Dom' (dK cl') (keccakProg (prog := prog) (s := s) (ρ := ρ) cl')
          (keccakPart₂ (prog := prog) (s := s) (ρ := ρ) hw hlb cl' hcl').D) :
    Decides Dom (pubPartB₂ deployedSegments prog s ρ cs input cl (pt.toList.take (s.τ 5)) dK)
      (pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (pubPartAt₂ input hw hlb cl hcl pt).D := by
  unfold pubPartAt₂ pubPartB₂
  refine decides_dite_of (outLanesB_iff cl pt.toList) (fun _ ↦ ?_)
    fun _ ↦ decides_mono decides_dead
  refine decides_mono (decides_bind' (decides_mono (decides_frame
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_retInv
      (decides_pubPhase₂ hcs input cl pt _ _)))) fun pc ↦ ?_)
  exact decides_dite (fun _ ↦ decides_mono (hK _ _ fun _ hd ↦ RetDom.shapedHist hD hd))
    fun _ ↦ decides_mono decides_dead

variable {csPre : List Ev → List (Column (verifierLayout prog s).stackLog)}

open Classical in
/-- **The public input for two digests after the table sumcheck** (`Spec.exPre` over
`pubPartAt₂`), decided at the point read off the claims, on claims with one point on column `113`,
over list sources holding the candidates that hold the second digest and `Cs`. -/
theorem decides_exPrePub₂ {Dom : List Ev → Prop} (hD : ∀ h, Dom h → ShapedHist h)
    (input : PublicInput₂)
    (hpre : ListsC csPre (HoldingSecond prog s (Cs prog s ρ) input.second))
    (hcs : ListsC cs (Cs prog s ρ))
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (h1 : OnePoint113 cl)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ (cl' : List Verifier.ColumnClaim) (hcl' : cl'.length ≤ 551) {Dom' : List Ev → Prop},
      (∀ h, Dom' h → ShapedHist h) →
        Decides Dom' (dK cl') (keccakProg (prog := prog) (s := s) (ρ := ρ) cl')
          (keccakPart₂ (prog := prog) (s := s) (ρ := ρ) hw hlb cl' hcl').D) :
    Decides Dom (restPubB₂ deployedSegments prog s ρ cs input csPre cl dK)
      (pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (Spec.exPre fun pt ↦ pubPartAt₂ input hw hlb cl hcl pt).D := by
  intro h₀ l hd hl hne
  have hguard : ∀ pt : Vector E (leanIsaInstance prog s).τmax,
      pubGuardB deployedSegments prog s ρ csPre input.first cl (pt.toList.take (s.τ 5)) h₀ =
          true ↔
      ((OutLanesAt s cl pt.toList ∧ PubPre₂ prog s (Cs prog s ρ) cl input.first input.second pt
          h₀) ∧ StackShape (verifierLayout prog s).stackLog ρ h₀) := fun pt ↦ by
    simp only [pubGuardB, Bool.and_eq_true, outLanesB_iff, pubPreB_iff hpre,
      stackShapeB_iff hw (hD h₀ hd)]
  unfold Spec.exPre
  dsimp only
  split
  · next hex =>
    have hpt := hex.choose_spec
    have hp := pubPointOf_eq h1 hpt.1.1
    simp only [restPubB₂, hp, vecOf_take_take]
    rw [Bool.and_eq_true]
    have hd' := decides_pubPartAt₂ hD hcs input hw hlb cl hcl hex.choose hK h₀ l hd hl hne
    exact ⟨fun h ↦ hd'.1 h.2, fun h ↦ ⟨(hguard _).2 hpt, hd'.2 h⟩⟩
  · next hex =>
    simp only [iff_false, Bool.not_eq_true]
    unfold restPubB₂
    rcases pubPointOf cl with _ | p₀
    · rfl
    · show (_ && _) = false
      rw [Bool.and_eq_false_iff]
      exact .inl (Bool.eq_false_iff.2 fun h ↦ hex ⟨vecOf _ p₀, (hguard _).1 h⟩)

end Decide

section Whole

variable {prog : LeanIsaProgram} {input : PublicInput₂} {cands : CandSource prog}

/-- `dK s ρ` decides the Keccak reduction, ring switching and the opening for two digests
(`keccakPart₂`) after any claims, from partly shaped histories, at admissible sizes. -/
def KeccakDecides₂ (prog : LeanIsaProgram)
    (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) : Prop :=
  ∀ (s : Sizes) (ρ : ℕ) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 551) {Dom : List Ev → Prop}, (∀ h, Dom h → ShapedHist h) →
      Decides Dom (dK s ρ cl) (keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
        (keccakPart₂ (prog := prog) (s := s) (ρ := ρ) hw hlb cl hcl).D

/-- **A decided stacked opening decides the Keccak reduction for two digests and what follows
it**, over a listing source. -/
theorem keccakDecides₂ (hc : ListsStacks prog cands)
    {dS : Sizes → ℕ → List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool}
    (hS : StackedDecides prog dS) :
    KeccakDecides₂ prog fun s ρ ↦
      keccakPartB₂ deployedSegments prog s ρ (firstCandsWith (cands s ρ)) (dS s ρ) :=
  fun _ _ hw hlb cl hcl _ hD ↦ decides_keccakPart₂ hD (listsC_firstCandsWith hc hw) hw hlb hS cl hcl

/-- **`restSpec₂`, decided**, from partly shaped histories. -/
theorem decides_restSpec₂ (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    {Dom : List Ev → Prop} (hD : ∀ h, Dom h → ShapedHist h)
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides₂ prog dK) :
    Decides Dom (restB₂ deployedSegments prog input cands s ρ (dK s ρ))
      ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (restSpec₂ input hw hlb).D := by
  unfold restSpec₂ restB₂
  refine decides_congr (decides_bind' (decides_mono (decides_frame
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_retInv
      (decides_busTable prog s (listsCands_candsOf₂ input hc hw) input.first _ _ _ _ _ _ _ _ _))))
    fun cl ↦ ?_)
  refine decides_dite (fun hcl ↦ decides_mono ?_) fun _ ↦ decides_mono decides_dead
  intro h₀ l hd
  exact decides_exPrePub₂ (fun _ hd' ↦ RetDom.shapedHist hD hd') input (listsC_holding hc hw)
    (listsC_firstCandsWith hc hw) hw hlb cl hcl (onePoint113_of_retDom hd) (hK s ρ hw hlb) h₀ l hd

/-- **`realSpec₂`, decided**, from partly shaped histories. -/
theorem decides_realSpec₂ (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    {Dom : List Ev → Prop} (hD : ∀ h, Dom h → ShapedHist h)
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides₂ prog dK) :
    Decides Dom (realB₂ deployedSegments prog input cands s ρ (dK s ρ))
      (veBody₂ (publicInputDigest input.first) (publicInputDigest input.second)
        (verifierLayout prog s) ρ)
      (realSpec₂ input hw hlb).D := by
  unfold realSpec₂ realB₂
  exact decides_bind' (decides_commitSpec₂ input hc hw _ hD) fun _ ↦
    decides_restSpec₂ hc (fun _ hd ↦ RetDom.shapedHist hD hd) hw hlb hK

/-- **`bodySpec₂`, decided** on the announced values, at the sizes read off the layout. -/
theorem decides_bodySpec₂ (hc : ListsStacks prog cands) {Dom : List Ev → Prop}
    (hD : ∀ h, Dom h → ShapedHist h)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides₂ prog dK) (a : Verifier.Layout × ℕ) :
    Decides (RetDom Dom (readAnnouncedSizes (bytecodeWords prog)) a)
      (match sizesOf a.1 with
        | some s => realB₂ deployedSegments prog input cands s a.2 (dK s a.2)
        | none => fun _ _ ↦ false)
      (veBody₂ (publicInputDigest input.first) (publicInputDigest input.second) a.1 a.2)
      (bodySpec₂ prog input a).D := by
  intro h₀ l hd hl hne
  obtain ⟨_, l₀, _, _, ha, _⟩ := id hd
  have hex := good_of_readSizes prog ha
  unfold bodySpec₂
  split
  · next hex' =>
    rw [sizesOf_good hex'.choose_spec, Spec.congr_D]
    exact decides_realSpec₂ hc (fun _ hd' ↦ RetDom.shapedHist hD hd') _ _ hK h₀ l hd
      (by rw [hex'.choose_spec.1] at hl; exact hl) hne
  · next hn => exact absurd hex hn

/-- **`leanVmSpec₂`, decided**, from the empty history. -/
theorem decides_leanVmSpec₂ (hc : ListsStacks prog cands)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides₂ prog dK) :
    Decides (fun h ↦ h = []) (leanVmB₂ deployedSegments prog input cands dK)
      (leanVmVerifierProgram₂ (bytecodeWords prog) (publicInputDigest input.first)
        (publicInputDigest input.second))
      (leanVmSpec₂ prog input).D := by
  have hD : ∀ h : List Ev, h = [] → ShapedHist h := by
    rintro h rfl c hc
    simp [commits] at hc
  unfold leanVmSpec₂ leanVmB₂
  refine decides_congr (decides_bind' ?_ fun _ ↦ decides_mono decides_ret)
  unfold veSpec₂ readSizesSpec
  refine decides_bind' decides_dead fun a ↦ ?_
  obtain ⟨layout, ρ⟩ := a
  show Decides _ _ (veBody₂ _ _ layout ρ) _
  exact decides_bodySpec₂ (input := input) hc hD hK (layout, ρ)

theorem leanVmB₂_nil {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool} :
    leanVmB₂ deployedSegments prog input cands dK [] [] = false := by
  rw [leanVmB₂, bindB_nil, bindB_nil]

/-- **The computed doom for two digests is the certificate's** on every reachable history, at a
listing source and the WHIR opening as the tail. -/
theorem leanVmWith₂_iff (hc : ListsStacks prog cands) {h : List Ev}
    (hr : (leanVmVerifierProgram₂ (bytecodeWords prog) (publicInputDigest input.first)
      (publicInputDigest input.second)).Reachable h) :
    leanVmWith₂ prog input cands (whirTail prog) h = true ↔ (leanVmCert₂ prog input).D h := by
  by_cases hne : h = []
  · subst hne
    rw [leanVmWith₂, leanVmB₂_nil]
    exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h (leanVmSpec₂_D_nil prog input)⟩
  · exact decides_leanVmSpec₂ hc (keccakDecides₂ hc (stackedDecides hc)) [] h rfl
      (VerifierProgram.reach_nil_iff.2 hr) hne

end Whole

end
end Recursion.SecondDigest
