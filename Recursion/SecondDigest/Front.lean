/-
  Recursion.SecondDigest.Front

  The group specification of the verifier with a second public digest at two segment functions,
  with the stack's candidates a family of lists and the stacked opening's WHIR part doomed
  forever, and its computed doom at a constant source.
-/

module

public import Recursion.Seg.SecondDecide
public import Recursion.Density.FrontDecides

/-!
# The verifier with a second public digest at a candidate family

`frontSpec₂ σ prog input Cl hCl` is the group specification `Seg.leanVmSpec₂ σ` of the verifier
with a second public digest at segment functions `σ` (`Recursion/Seg/SecondSpec.lean`) with the
candidates of the stack at sizes `s` and rate `ρ` the members of a list `Cl s ρ` of at most
`listMax` stacks: up to the public input on the members that hold the second digest
(`holdingList`, `FrontCommitPost₂`), from the public input on all members, and the stacked opening
cut after its batching challenge (`stackedFront`, `ringFront`). Its groups escape with probability
at most `2^-128` each, as `Seg.leanVmSpec₂ σ`'s.

`decides_frontSpecWith₂`: the computed doom `leanVmWith₂ σ` at the constant source `Cl` and the
tail `true` decides it on every run from the empty history.
-/

namespace Recursion.SecondDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom Recursion.Density
open scoped ENNReal NNReal

@[expose] public section

/-! ## The specification at a family -/

section Phases

variable (σ : Segments) {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ}

variable (prog s) in
/-- **The stacks of a list that hold the second digest.** -/
noncomputable def holdingList (second : PublicInput)
    (L : List (Column (verifierLayout prog s).stackLog)) :
    List (Column (verifierLayout prog s).stackLog) :=
  L.filter fun q ↦ decide (StackHoldsSecondDigest prog s second (toI prog s q))

/-- A list's stacks that hold the second digest are at most the list's. -/
theorem holdingList_ncard_le (second : PublicInput)
    {L : List (Column (verifierLayout prog s).stackLog)} {n : ℕ} (hL : {q | q ∈ L}.ncard ≤ n) :
    {q | q ∈ holdingList prog s second L}.ncard ≤ n :=
  (Set.ncard_le_ncard (fun _ hq ↦ List.mem_of_mem_filter hq) (List.finite_toSet L)).trans hL

/-- The family of a list's stacks that hold the second digest is `HoldingSecond` of the list's
family. -/
theorem listsC_holdingList (second : PublicInput)
    (L : List (Column (verifierLayout prog s).stackLog)) :
    ListsC (firstCandsWith fun _ ↦ holdingList prog s second L)
      (HoldingSecond prog s (famOf L) second) := by
  intro h q
  simp only [firstCandsWith, HoldingSecond, famOf, holdingList, Set.mem_ofPred_eq]
  rcases firstWord h with _ | W <;> simp

variable (prog) in
/-- **The doom the stack's root creates at a list, for two digests, at `σ`**: no oracle of the
list's stacks that hold the second digest satisfies the relation of the stack's root at `σ` for the
first digest, and the stack's is the only commitment. -/
def FrontCommitPost₂ (input : PublicInput₂) (s : Sizes) (ρ : ℕ)
    (L : List (Column (verifierLayout prog s).stackLog)) (_ : Unit) (h : List Ev) : Prop :=
  HDoom (fun _ ↦ oraclesOf prog s (holdingList prog s input.second L))
      (Seg.Read.commitSeam (Seg.colAt σ prog s) (Seg.aux σ (Seg.inst prog s))) input.first h ∧
    StackShape (verifierLayout prog s).stackLog ρ h

variable (L : List (Column (verifierLayout prog s).stackLog))
  (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
  (hL : {q | q ∈ L}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

open Classical in
/-- **The Keccak reduction at `σ`, ring switching and the stacked opening** at a family, for at
most `551` claims. -/
noncomputable def keccakFront₂ (hlb : LayoutBounds (verifierLayout prog s))
    (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 551) :
    GroupSpec (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      (fun h ↦ Seg.KeccakPre σ prog s (famOf L) cl h ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ _ ↦ True) εLean ((L₀ : ℝ≥0∞) * KeccakGkr.errE 6) 0 :=
  have he := phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
    (B_leanIsa_le prog s)
  (GroupSpec.frame (GroupSpec.retInv (Seg.keccakPhaseSpec σ prog s (famOf L) (famOf_stable L)
      (famOf_ncard_le hw hL)
      (T := (∑ _i ∈ Finset.range 6, (L₀ : ℝ≥0∞) * ((overE 1 : ℝ≥0) : ℝ≥0∞)) +
        eBatch 553 (code₀ (verifierLayout prog s).stackLog ρ))
      (openingError_le₂ 553 _ le_rfl (listMax_le hw)) he.2.2.2.2.2.2.2.2.2 cl)
      (fun r ↦ r.1.length ≤ cl.length + 1) (retOK_keccakPhase _ cl))
    _ (stackShape_keep (movesOK_keccakPhase _ cl) _ _)).bind' fun r ↦
    if hr : r.1.length ≤ 552 then
      ((ringFront L hw hL r.1 r.2.1 r.2.2).mono (fun _ hp ↦ ⟨hp.1.1, hp.2⟩) (fun _ _ h ↦ h)
        le_rfl (add_le_add le_rfl (eBatch_le_of_le _ (by omega))) le_rfl).toGroup
    else (Spec.dead.mono (fun _ hp ↦ hr (by have := hp.1.2; omega)) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl).toGroup

open Classical in
/-- **The public input for two digests at the table sumcheck's point `pt`, then the Keccak
reduction, ring switching and the opening**, at a family, at `σ`, after at most `545` claims. -/
noncomputable def pubFrontAt₂ (input : PublicInput₂) (hlb : LayoutBounds (verifierLayout prog s))
    (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ 545)
    (pt : Vector E (leanIsaInstance prog s).τmax) :
    GroupSpec (pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (fun h ↦ (OutLanesAt s cl pt.toList ∧
          Seg.PubPre₂ σ prog s (famOf L) cl input.first input.second pt h) ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ _ ↦ True) εLean ((L₀ : ℝ≥0∞) * ((overE 7 : ℝ≥0) : ℝ≥0∞)) 0 :=
  if hout : OutLanesAt s cl pt.toList then
    (((GroupSpec.frame (GroupSpec.retInv (Seg.pubPhaseSpec₂ σ prog s (famOf L) cl input.first
        input.second pt (famOf_stable L) (famOf_ncard_le hw hL)
        (T := (L₀ : ℝ≥0∞) * KeccakGkr.errE 6)).toGroup
        (fun pc ↦ pc.length ≤ 6) (retOK_publicInputPhase₂ _ _ _))
      _ (stackShape_keep (movesOK_publicInputPhase₂ _ _ _) _ _)).mono
      (Pre' := fun h ↦ (OutLanesAt s cl pt.toList ∧
          Seg.PubPre₂ σ prog s (famOf L) cl input.first input.second pt h) ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ hp ↦ ⟨hp.1.2, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pc ↦
      if hpc : pc.length ≤ 6 then
        (keccakFront₂ σ L hw hL hlb (cl ++ pc) (by rw [List.length_append]; omega)).mono
          (fun _ hp ↦ ⟨⟨pt, fun l ↦ (hout l).imp fun _ hv ↦ List.mem_append_left _ hv,
            hp.1.1⟩, hp.2⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else (Spec.dead.mono (fun _ hp ↦ hpc hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl
        le_rfl).toGroup).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (pubLead_le L₀) le_rfl
  else (Spec.dead.mono (fun _ hp ↦ hout hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toGroup

open Classical in
/-- **Everything after the stack's root** at a family, for two digests, at `σ`: the bus and the
table sumcheck on the list's stacks that hold the second digest, from the root's doom, then, at the
table sumcheck's point, the public input for two digests, the Keccak reduction, ring switching and
the opening. -/
noncomputable def restFront₂ (input : PublicInput₂) (hlb : LayoutBounds (verifierLayout prog s)) :
    GroupSpec ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (fun h ↦ FrontCommitPost₂ σ prog input s ρ L () h)
      (fun _ _ ↦ True) εLean (abError (leanIsaInstance prog s) L₀ + 0) 0 :=
  have he := phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
    (B_leanIsa_le prog s)
  have hb := oraclesOf_bound (holdingList prog s input.second L) hw
    (holdingList_ncard_le input.second hL)
  GroupSpec.congr (VerifierProgram.bind_assoc _ _ _) <|
    ((GroupSpec.frame (GroupSpec.retInv (Seg.busTableSpec σ prog s input.first
        (fun _ ↦ oraclesOf prog s (holdingList prog s input.second L)) (fun _ ↦ hb.1)
        (fun _ ↦ hb.2) he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1
        he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 (he.2.2.2.2.2.2.2.1 _)).toGroup
        (fun cl ↦ cl.length ≤ 545) (retOK_busTable _))
      _ (stackShape_keep (movesOK_busTable _) _ _)).mono
      (fun _ hp ↦ ⟨hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.length ≤ 545 then
        (GroupSpec.exPre fun pt ↦ pubFrontAt₂ σ L hw hL input hlb cl hcl pt).mono
          (fun h hp ↦ by
            obtain ⟨pt, hout, hpre⟩ := Seg.tablePost_pubPre σ prog s input.first
              (fun _ ↦ oraclesOf prog s (holdingList prog s input.second L))
              (HoldingSecond prog s (famOf L) input.second)
              (fun _ q ⟨⟨_, _, hq⟩, hsec⟩ _ _ ↦ ⟨q, List.mem_filter.2 ⟨hq, decide_eq_true hsec⟩,
                rfl⟩) cl h hp.1.1
            exact ⟨pt, ⟨hout, hpre⟩, hp.2⟩) (fun _ _ h ↦ h)
          le_rfl le_rfl le_rfl
      else (Spec.dead.mono (fun _ hp ↦ hcl hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toGroup

/-- **`verify_execution` with a second public digest after the announced sizes** at a family, at
`σ`, at good sizes: the stack's root, then `restFront₂`. -/
noncomputable def realFront₂ (input : PublicInput₂) (hlb : LayoutBounds (verifierLayout prog s)) :
    GroupSpec (veBody₂ (publicInputDigest input.first) (publicInputDigest input.second)
        (verifierLayout prog s) ρ) (fun _ ↦ False) (fun _ _ ↦ True) εLean 0 0 :=
  (commitSpec (FrontCommitPost₂ σ prog input s ρ L)
      (verifierLayout prog s).stackLog ρ
      (phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
        (B_leanIsa_le prog s)).1).toGroup.bind' fun _ ↦
    restFront₂ σ L hw hL input hlb

end Phases

section Whole

variable (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput₂)
  (Cl : (s : Sizes) → ℕ → List (Column (verifierLayout prog s).stackLog))
  (hCl : ∀ s ρ, Whir.Admissible (verifierLayout prog s).stackLog ρ →
    {q | q ∈ Cl s ρ}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

open Classical in
/-- `verify_execution` with a second public digest after the announced value `a` at the family
`Cl`, at `σ`: `realFront₂` at good sizes, dead otherwise. -/
noncomputable def bodyFront₂ (a : Verifier.Layout × ℕ) :
    GroupSpec (veBody₂ (publicInputDigest input.first) (publicInputDigest input.second) a.1 a.2)
      (fun _ ↦ False) (fun _ _ ↦ True) εLean 0 0 :=
  if h : ∃ s, Good prog a s then
    (realFront₂ σ (prog := prog) (s := h.choose) (ρ := a.2) (Cl h.choose a.2)
      (admissible_of_good prog h.choose_spec) (hCl _ _ (admissible_of_good prog h.choose_spec))
      input (layoutBounds_of_good prog h.choose_spec)).congr (by rw [h.choose_spec.1])
  else Spec.dead.toGroup

/-- **`verify_execution` with a second public digest at the family `Cl`, at `σ`.** -/
noncomputable def veFront₂ :
    GroupSpec (verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
        (publicInputDigest input.first) (publicInputDigest input.second)) (fun _ ↦ False)
      (fun _ _ ↦ True) εLean 0 0 :=
  (readSizesSpec (bytecodeWords prog) (fun _ _ ↦ False)).toGroup.bind'
    (bodyFront₂ σ prog input Cl hCl)

/-- **The group specification of the verifier with a second public digest at the candidate family
`Cl`, at `σ`**: from no doom, the candidates of the stack at sizes `s` and rate `ρ` the members of
`Cl s ρ`, doomed forever after the stacked opening's batching challenge, every group's escape at
most `2^-128` (discounted by its proof of work), lead `0`; irreducible, so that elaboration does
not reduce the transport. -/
@[irreducible] noncomputable def frontSpec₂ :
    GroupSpec (leanVmVerifierProgram₂ (bytecodeWords prog) (publicInputDigest input.first)
        (publicInputDigest input.second)) (fun _ ↦ False) (fun _ _ ↦ True) εLean 0 0 :=
  ((veFront₂ σ prog input Cl hCl).bind' fun _ ↦
    (Spec.ret (Post := fun _ _ ↦ True) true).toGroup).congr (leanVmProgram₂_eq _ _ _).symm

end Whole

/-! ## The specification at a family, decided -/

section DecidePhases

variable (σ : Segments) {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ} {Dom : List Ev → Prop}

variable (prog s ρ) in
/-- The computed doom for two digests at `σ` from the Keccak reduction on, at the list `L` and
with the tail `true`. -/
noncomputable abbrev keccakFrontB₂ (L : List (Column (verifierLayout prog s).stackLog)) :
    List ColumnClaim → List Ev → List Ev → Bool :=
  keccakPartB₂ σ prog s ρ (firstCandsWith fun _ ↦ L) fun cl y ↦
    stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y) (fun _ ↦ L)
      fun _ _ _ ↦ true

variable (L : List (Column (verifierLayout prog s).stackLog))
  (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
  (hL : {q | q ∈ L}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

/-- **`keccakFront₂ σ`, decided**, from partly shaped histories. -/
theorem decides_keccakFront₂ (hD : ∀ h, Dom h → ShapedHist h)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List ColumnClaim) (hcl : cl.length ≤ 551) :
    Decides Dom (keccakFrontB₂ σ prog s ρ L cl) (keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      (keccakFront₂ σ L hw hL hlb cl hcl).D := by
  unfold keccakFront₂ keccakFrontB₂ keccakPartB₂
  refine decides_gbind (decides_gframe (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd))
    (decides_gretInv (Seg.decides_keccakPhase σ (listsC_famOf L) _ _ _ _ cl))) fun r ↦ ?_
  exact decides_gdite (fun _ ↦ decides_toGroup (decides_mono (decides_ringFront L hw hL
    (fun _ hd ↦ RetDom.shapedHist hD hd) _ _ _)))
    fun _ ↦ decides_toGroup (decides_mono decides_dead)

open Classical in
/-- **`pubFrontAt₂ σ`, decided**, from partly shaped histories. -/
theorem decides_pubFrontAt₂ (hD : ∀ h, Dom h → ShapedHist h) (input : PublicInput₂)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List ColumnClaim)
    (hcl : cl.length ≤ 545) (pt : Vector E (leanIsaInstance prog s).τmax) :
    Decides Dom (pubPartB₂ σ prog s ρ (firstCandsWith fun _ ↦ L) input cl
        (pt.toList.take (s.τ 5)) (keccakFrontB₂ σ prog s ρ L))
      (pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (pubFrontAt₂ σ L hw hL input hlb cl hcl pt).D := by
  unfold pubFrontAt₂ pubPartB₂
  refine decides_gdite_of (outLanesB_iff cl pt.toList) (fun _ ↦ ?_)
    fun _ ↦ decides_toGroup (decides_mono decides_dead)
  refine decides_gmono (decides_gbind (decides_gmono (decides_gframe
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_gretInv (decides_toGroup
      (Seg.decides_pubPhase₂ σ (listsC_famOf L) input cl pt _ _))))) fun pc ↦ ?_)
  exact decides_gdite (fun _ ↦ decides_gmono (decides_keccakFront₂ σ L hw hL
    (fun _ hd ↦ RetDom.shapedHist hD hd) hlb _ _))
    fun _ ↦ decides_toGroup (decides_mono decides_dead)

open Classical in
/-- **The public input for two digests after the table sumcheck at a list, at `σ`**
(`GroupSpec.exPre` over `pubFrontAt₂ σ`), decided at the point read off the claims, on claims with
one point on column `113`. -/
theorem decides_exPreFront₂ (hD : ∀ h, Dom h → ShapedHist h) (input : PublicInput₂)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List ColumnClaim)
    (hcl : cl.length ≤ 545) (h1 : OnePoint113 cl) :
    Decides Dom (restPubB₂ σ prog s ρ (firstCandsWith fun _ ↦ L) input
        (firstCandsWith fun _ ↦ holdingList prog s input.second L) cl
        (keccakFrontB₂ σ prog s ρ L))
      (pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (GroupSpec.exPre fun pt ↦ pubFrontAt₂ σ L hw hL input hlb cl hcl pt).D := by
  intro h₀ l hd hl hne
  have hguard : ∀ pt : Vector E (leanIsaInstance prog s).τmax,
      pubGuardB σ prog s ρ (firstCandsWith fun _ ↦ holdingList prog s input.second L)
          input.first cl (pt.toList.take (s.τ 5)) h₀ = true ↔
      ((OutLanesAt s cl pt.toList ∧
          Seg.PubPre₂ σ prog s (famOf L) cl input.first input.second pt h₀) ∧
        StackShape (verifierLayout prog s).stackLog ρ h₀) := fun pt ↦ by
    simp only [pubGuardB, Bool.and_eq_true, outLanesB_iff,
      Seg.pubPreB_iff σ (listsC_holdingList input.second L), stackShapeB_iff hw (hD h₀ hd)]
  unfold GroupSpec.exPre
  dsimp only
  split
  · next hex =>
    have hpt := hex.choose_spec
    have hp := pubPointOf_eq h1 hpt.1.1
    simp only [restPubB₂, hp, vecOf_take_take]
    rw [Bool.and_eq_true]
    have hd' := decides_pubFrontAt₂ σ L hw hL hD input hlb cl hcl hex.choose h₀ l hd hl hne
    exact ⟨fun h ↦ hd'.1 h.2, fun h ↦ ⟨(hguard _).2 hpt, hd'.2 h⟩⟩
  · next hex =>
    simp only [iff_false, Bool.not_eq_true]
    unfold restPubB₂
    rcases pubPointOf cl with _ | p₀
    · rfl
    · show (_ && _) = false
      rw [Bool.and_eq_false_iff]
      exact .inl (Bool.eq_false_iff.2 fun h ↦ hex ⟨vecOf _ p₀, (hguard _).1 h⟩)

end DecidePhases

section DecideRest

variable (σ : Segments) {prog : LeanIsaProgram} {input : PublicInput₂}
  (Cl : (s : Sizes) → ℕ → List (Column (verifierLayout prog s).stackLog))
  {s : Sizes} {ρ : ℕ} {Dom : List Ev → Prop}
  (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
  (hL : {q | q ∈ Cl s ρ}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

/-- **`restFront₂ σ`, decided**, from partly shaped histories. -/
theorem decides_restFront₂ (hD : ∀ h, Dom h → ShapedHist h)
    (hlb : LayoutBounds (verifierLayout prog s)) :
    Decides Dom (restB₂ σ prog input (fun s ρ _ ↦ Cl s ρ) s ρ
        (keccakFrontB₂ σ prog s ρ (Cl s ρ)))
      ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (restFront₂ σ (Cl s ρ) hw hL input hlb).D := by
  unfold restFront₂ restB₂
  refine decides_gcongr (decides_gbind (decides_gmono (decides_gframe
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_gretInv (decides_toGroup
      (Seg.decides_busTable σ prog s
        (listsCands_oraclesOf (holdingList prog s input.second (Cl s ρ))) input.first _ _ _ _ _ _
        _ _ _)))))
    fun cl ↦ ?_)
  refine decides_gdite (fun hcl ↦ decides_gmono ?_) fun _ ↦
    decides_toGroup (decides_mono decides_dead)
  intro h₀ l hd
  exact decides_exPreFront₂ σ (Cl s ρ) hw hL (fun _ hd' ↦ RetDom.shapedHist hD hd') input hlb cl
    hcl (onePoint113_of_retDom hd) h₀ l hd

include hw in
/-- **`FrontCommitPost₂ σ`, decided** on partly shaped words, at sizes `s` with an admissible
stack. -/
theorem commitFrontB₂_iff {h : List Ev} (hs : ShapedHist h) :
    commitPostB σ prog input.first
        (holdingSource prog input.second fun s ρ _ ↦ Cl s ρ) (verifierLayout prog s, ρ) h =
        true ↔
      FrontCommitPost₂ σ prog input s ρ (Cl s ρ) () h := by
  simp only [commitPostB, commitDoomB, sizesOf_verifierLayout, Bool.and_eq_true, FrontCommitPost₂,
    stackShapeB_iff hw hs]
  refine and_congr_left' ?_
  rcases hW : firstWord h with _ | W
  · simp [HDoom, hW]
  · simp only [firstCandsWith, hW, Option.isSome_some, true_and, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, HDoom, Option.some.injEq, exists_eq_left',
      oraclesOf, holdingSource, holdingList]
    constructor
    · rintro hq _ ⟨q, hq', rfl⟩ hin
      exact hq q hq' hin
    · intro hR q hq hin
      exact hR _ ⟨q, hq, rfl⟩ hin

include hw in
/-- **The stack's root at a list for two digests at `σ`, decided**, from partly shaped
histories. -/
theorem decides_commitFront₂ {εmax T : ENNReal} (hT : T ≤ εmax)
    (hD : ∀ h₀, Dom h₀ → ShapedHist h₀) :
    Decides Dom
      (commitB σ prog input.first (holdingSource prog input.second
        fun s ρ _ ↦ Cl s ρ) (verifierLayout prog s, ρ))
      (commitStack (verifierLayout prog s).stackLog ρ)
      (commitSpec (FrontCommitPost₂ σ prog input s ρ (Cl s ρ))
        (verifierLayout prog s).stackLog ρ hT).D := by
  refine decides_bind ?_ fun config ↦ ?_
  · cases Whir.ladder (verifierLayout prog s).stackLog ρ with
    | none => exact decides_fail
    | some c => exact decides_ret
  cases config with
  | nil => exact decides_fail
  | cons level rest =>
    refine decides_commitP fun h₀ word h0 hword ↦ ?_
    refine commitFrontB₂_iff σ Cl hw ?_
    obtain ⟨h₁, l, h1, hl, -, rfl⟩ := h0
    refine (shapedHist_of_reach hl (hD h₁ h1)) |> fun H ↦ shapedHist_append.2 ⟨H, fun c hc ↦ ?_⟩
    simp only [commits, List.mem_singleton] at hc
    subst hc
    exact hword

/-- **`realFront₂ σ`, decided**, from partly shaped histories. -/
theorem decides_realFront₂ (hD : ∀ h, Dom h → ShapedHist h)
    (hlb : LayoutBounds (verifierLayout prog s)) :
    Decides Dom (realB₂ σ prog input (fun s ρ _ ↦ Cl s ρ) s ρ
        (keccakFrontB₂ σ prog s ρ (Cl s ρ)))
      (veBody₂ (publicInputDigest input.first) (publicInputDigest input.second)
        (verifierLayout prog s) ρ)
      (realFront₂ σ (Cl s ρ) hw hL input hlb).D := by
  unfold realFront₂ realB₂
  exact decides_gbind (decides_toGroup (decides_commitFront₂ σ Cl hw _ hD)) fun _ ↦
    decides_restFront₂ σ Cl hw hL (fun _ hd ↦ RetDom.shapedHist hD hd) hlb

end DecideRest

section DecideWhole

variable (σ : Segments) (prog : LeanIsaProgram) (input : PublicInput₂)
  (Cl : (s : Sizes) → ℕ → List (Column (verifierLayout prog s).stackLog))
  (hCl : ∀ s ρ, Whir.Admissible (verifierLayout prog s).stackLog ρ →
    {q | q ∈ Cl s ρ}.ncard ≤ (code₀ (verifierLayout prog s).stackLog ρ).listMax)

/-- **`bodyFront₂ σ`, decided** on the announced values, at the sizes read off the layout. -/
theorem decides_bodyFront₂ {Dom : List Ev → Prop} (hD : ∀ h, Dom h → ShapedHist h)
    (a : Verifier.Layout × ℕ) :
    Decides (RetDom Dom (readAnnouncedSizes (bytecodeWords prog)) a)
      (match sizesOf a.1 with
        | some s => realB₂ σ prog input (fun s ρ _ ↦ Cl s ρ) s a.2
            (keccakFrontB₂ σ prog s a.2 (Cl s a.2))
        | none => fun _ _ ↦ false)
      (veBody₂ (publicInputDigest input.first) (publicInputDigest input.second) a.1 a.2)
      (bodyFront₂ σ prog input Cl hCl a).D := by
  intro h₀ l hd hl hne
  obtain ⟨_, l₀, _, _, ha, _⟩ := id hd
  have hex := good_of_readSizes prog ha
  unfold bodyFront₂
  split
  · next hex' =>
    rw [sizesOf_good hex'.choose_spec, GroupSpec.congr_D]
    exact decides_realFront₂ σ Cl _ _ (fun _ hd' ↦ RetDom.shapedHist hD hd') _ h₀ l hd
      (by rw [hex'.choose_spec.1] at hl; exact hl) hne
  · next hn => exact absurd hex hn

/-- **The computed doom for two digests at `σ`, at the constant source `Cl` and the tail `true`,
decides `frontSpec₂ σ`**, from the empty history. -/
theorem decides_frontSpecWith₂ :
    Decides (· = []) (fun _ l ↦ leanVmWith₂ σ prog input (fun s ρ _ ↦ Cl s ρ)
        (fun _ _ _ _ _ _ _ ↦ true) l)
      (leanVmVerifierProgram₂ (bytecodeWords prog) (publicInputDigest input.first)
        (publicInputDigest input.second))
      (frontSpec₂ σ prog input Cl hCl).D := by
  have hD : ∀ h : List Ev, h = [] → ShapedHist h := by
    rintro h rfl c hc
    simp [commits] at hc
  rintro h₀ l rfl hl hne
  revert hl hne
  show (leanVmVerifierProgram₂ (bytecodeWords prog) (publicInputDigest input.first)
      (publicInputDigest input.second)).Reach [] l → l ≠ [] →
    (leanVmB₂ σ prog input (fun s ρ _ ↦ Cl s ρ)
      (fun s ρ ↦ keccakFrontB₂ σ prog s ρ (Cl s ρ)) [] l = true ↔ _)
  refine fun hl hne ↦ ?_
  have hdec : Decides (fun h ↦ h = []) (leanVmB₂ σ prog input (fun s ρ _ ↦ Cl s ρ)
      fun s ρ ↦ keccakFrontB₂ σ prog s ρ (Cl s ρ))
      (leanVmVerifierProgram₂ (bytecodeWords prog) (publicInputDigest input.first)
        (publicInputDigest input.second)) (frontSpec₂ σ prog input Cl hCl).D := by
    unfold frontSpec₂ leanVmB₂
    refine decides_gcongr (decides_gbind ?_ fun _ ↦ decides_toGroup decides_ret)
    unfold veFront₂ readSizesSpec
    refine decides_gbind (decides_toGroup decides_dead) fun a ↦ ?_
    obtain ⟨layout, ρ⟩ := a
    show Decides _ _ (veBody₂ _ _ layout ρ) _
    exact decides_bodyFront₂ σ prog input Cl hCl hD (layout, ρ)
  exact hdec [] l rfl hl hne

end DecideWhole

end
end Recursion.SecondDigest
