/-
  Recursion.Seg.SecondSpec

  The specification of the verifier with a second public digest at two segment functions, as a
  group specification.
-/

module

public import Recursion.Seg.Assemble
public import Recursion.SecondDigest.Doom

/-!
# The verifier with a second public digest at two segment functions

`leanVmSpec₂ σ prog input` is the specification of the verifier with a second public digest
(`LeanVM/SecondDigest/Assemble.lean`) with the stack's root, the bus phase, the table sumcheck,
the public input and the start of the Keccak reduction at segment functions `σ`, as a group
specification. It is `leanVmSpec σ` (`Recursion/Seg/Assemble.lean`) with the changes the fork's
specification makes to leanVM's:

* the stack's root creates doom on the candidates that hold the second digest (`CommitDoom₂ σ`),
  the bus phase and the table sumcheck run on them (`SecondDigest.candsOf₂`), and the table seam
  gives the public input's precondition on them (`PubPre₂ σ`);
* the public input is the phase for two digests (`pubPhaseSpec₂ σ`): the layout check, then a
  challenge that escapes `PubPre₂ σ` with probability at most `L₀/|E|` (`pub_escape₂ σ`). Its six
  claims are on the memory's columns, which read no segment, so a candidate that satisfies the
  earlier claims and the Keccak predicate at `σ` either fails its public lines or does not hold the
  second digest, and its six claims hold at one challenge at most (`SecondDigest.sixClaims_unique`);
* the Keccak reduction starts from at most `551` claims (`keccakPart σ` at `551`).

Its errors are the fork's: every group's escape, discounted by its proof of work, is at most
`2^-128`.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open scoped ENNReal NNReal

@[expose] public section

variable (σ : Segments)

/-! ## The public input for two digests -/

section Pub

variable (prog : LeanIsaProgram) (s : Sizes)
  (C : List Ev → Set (Column (verifierLayout prog s).stackLog))
  (claims : List Verifier.ColumnClaim) (input second : PublicInput)
  (pt : Vector E (leanIsaInstance prog s).τmax)

/-- **The precondition of the public input for two digests at `σ`**: `PubPre σ` on the candidates
that hold the second digest. -/
abbrev PubPre₂ : List Ev → Prop :=
  PubPre σ prog s (SecondDigest.HoldingSecond prog s C second) claims input pt

/-- The six claims of the phase for two digests are on memory columns, off the output lanes. -/
theorem column_notMem_of_pubClaims₂ {r : E} {c : Verifier.ColumnClaim}
    (hc : c ∈ SecondDigest.pubClaims₂ prog s input second r) :
    c.column ∉ keccakOutputColumns := by
  rw [keccakOutputColumns_eq]
  simp only [SecondDigest.pubClaims₂, pubClaims, SecondDigest.secondClaims, List.map_cons,
    List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
    simp [memory0, memory1, memory2, List.mem_map] <;> omega

/-- **The public input's challenge for two digests escapes at `σ`** with probability at most
`L₀/|E|`. -/
theorem pub_escape₂ (hm : 2 ≤ s.logMem) {L₀ : ℕ} (hcard : ∀ h, (C h).ncard ≤ L₀) {h₀ : List Ev}
    (hpre : PubPre₂ σ prog s C claims input second pt h₀) :
    avgE (fun r ↦ indE (∃ q ∈ C h₀,
      ClaimsHoldBy (WireHolds σ prog s) (claims ++ SecondDigest.pubClaims₂ prog s input second r)
        q ∧ auxAt σ (inst prog s) pt.toList (toI prog s q))) ≤
      L₀ * ((overE 1 : ℝ≥0) : ℝ≥0∞) := by
  have := finite_column (verifierLayout prog s).stackLog
  have hfin : (C h₀).Finite := Set.toFinite _
  let P : Column (verifierLayout prog s).stackLog → E → Prop := fun q r ↦
    (ClaimsHoldBy (WireHolds σ prog s) claims q ∧ auxAt σ (inst prog s) pt.toList (toI prog s q)) ∧
    ClaimsHoldBy (WireHolds σ prog s) (SecondDigest.pubClaims₂ prog s input second r) q
  have hfront : ∀ r q, ClaimsHoldBy (WireHolds σ prog s)
      (SecondDigest.pubClaims₂ prog s input second r) q →
      ClaimsHoldBy (Front.WireHolds prog s) (SecondDigest.pubClaims₂ prog s input second r) q :=
    fun r q h c hc ↦ (wireHolds_off σ prog s (column_notMem_of_pubClaims₂ prog s input second hc)
      q).1 (h c hc)
  refine (avgE_mono fun r ↦ indE_mono ?_).trans
    (avgE_indE_exists_le hfin (hcard h₀) (P := P) fun q hq ↦ ?_)
  · rintro ⟨q, hq, hcl, haux⟩
    exact ⟨q, hq, ⟨fun c hc ↦ hcl c (List.mem_append_left _ hc), haux⟩,
      fun c hc ↦ hcl c (List.mem_append_right _ hc)⟩
  · by_cases hc : ClaimsHoldBy (WireHolds σ prog s) claims q ∧
        auxAt σ (inst prog s) pt.toList (toI prog s q)
    · have hne : ¬ ((leanIsaInstance prog s).PublicLinesHold input (toI prog s q) ∧
          SecondDigest.StackHoldsSecondDigest prog s second (toI prog s q)) := fun hl ↦
        hpre q ⟨hq, hl.2⟩ ⟨hc.1, hl.1, hc.2⟩
      refine (avgE_mono fun r ↦ indE_mono fun hP ↦ hP.2).trans ?_
      rw [avgE_indE_eq_prEvent, overE, Nat.cast_one]
      exact prEvent_uniformSample_le_of_subsingleton _ fun r₁ r₂ h₁ h₂ ↦
        SecondDigest.sixClaims_unique prog s hm hne
          (SecondDigest.sixClaimsHold_of_claims prog s hm input second r₁ q (hfront r₁ q h₁))
          (SecondDigest.sixClaimsHold_of_claims prog s hm input second r₂ q (hfront r₂ q h₂))
    · refine (avgE_mono fun r ↦ indE_mono (q := False) fun hP ↦ absurd hP.1 hc).trans ?_
      refine (avgE_le_of_le fun r ↦ (indE_of_not not_false).le).trans ?_
      exact zero_le

open Classical in
/-- **The public input for two digests at `σ` as a specification**, from `PubPre₂ σ` to
`PubPost σ` with the six claims (`pubPhaseSpec₂`). -/
noncomputable def pubPhaseSpec₂ (hstable : CandsStable (verifierLayout prog s) C) {L₀ : ℕ}
    (hcard : ∀ h, (C h).ncard ≤ L₀) {εmax T : ℝ≥0∞} :
    Spec (SecondDigest.publicInputPhase₂ (verifierLayout prog s) (publicInputDigest input)
        (publicInputDigest second))
      (PubPre₂ σ prog s C claims input second pt) (PubPost σ prog s C claims pt) εmax
      (L₀ * ((overE 1 : ℝ≥0) : ℝ≥0∞) + T) T :=
  Spec.congr (SecondDigest.publicInputPhase₂_eq _ _ _).symm
    ((Spec.require (Post := fun _ h ↦ PubPre₂ σ prog s C claims input second pt h ∧ 2 ≤ s.logMem)
      fun _ hp hc ↦ ⟨hp, (SecondDigest.memoryHasFourWords_iff prog s).mp hc⟩).bind' fun _ ↦
    (Spec.sampleE (L₀ * ((overE 1 : ℝ≥0) : ℝ≥0∞))
      (Post := fun r h ↦ PubPost σ prog s C claims pt
        (SecondDigest.pubClaims₂ prog s input second r) h)
      fun h₀ hpre ↦ by
        refine le_trans ?_ (pub_escape₂ σ prog s C claims input second pt hpre.2 hcard hpre.1)
        unfold avgE
        gcongr
        refine card_filter_le_sum_indE fun r hr ↦ ?_
        by_contra hg
        refine hr fun q hq hq' ↦ hg ⟨q, ?_, hq'⟩
        rwa [hstable h₀ [Ev.sample r] rfl] at hq).bind' fun r ↦
      Spec.ret (Post := PubPost σ prog s C claims pt)
        (SecondDigest.pubClaims₂ prog s input second r))

end Pub

/-! ## The stack's root -/

section Commit

variable (prog : LeanIsaProgram) (input : SecondDigest.PublicInput₂)

/-- **The doom the stack's root creates at `σ` for two digests**: no candidate of the committed
word that holds the second digest satisfies the relation of the stack's root at `σ` for the first
digest. -/
def CommitDoom₂ (A : ℕ → ℕ → ℕ) (a : Verifier.Layout × ℕ) (h : List Ev) : Prop :=
  ∃ s W₀, a.1 = verifierLayout prog s ∧ firstWord h = some W₀ ∧
    ∀ q ∈ Candidates (leanIsaμ prog s) a.2 (A (leanIsaμ prog s) a.2) W₀,
      SecondDigest.StackHoldsSecondDigest prog s input.second q → ¬ M3Holds σ prog s input.first q

/-- **The doom the stack's root creates at `σ` for two digests, with the shape of the
commitments.** -/
def CommitPost₂ (a : Verifier.Layout × ℕ) (_ : Unit) (h : List Ev) : Prop :=
  CommitDoom₂ σ prog input thrOf a h ∧ StackShape a.1.stackLog a.2 h

/-- **The root's doom for two digests at `σ` is the bus phase's** on the candidates that hold the
second digest. -/
theorem commitDoom₂_hdoom (s : Sizes) (ρ : ℕ) (h : List Ev)
    (hD : CommitDoom₂ σ prog input thrOf (verifierLayout prog s, ρ) h) :
    HDoom (SecondDigest.candsOf₂ prog input s ρ)
      (Read.commitSeam (colAt σ prog s) (aux σ (inst prog s))) input.first h := by
  obtain ⟨s', W, hs, hW, hq⟩ := hD
  obtain rfl := verifierLayout_injective prog hs.symm
  exact ⟨W, hW, by rintro _ ⟨q, ⟨hq', hsec⟩, rfl⟩ hin; exact hq q hq' hsec hin⟩

end Commit

/-! ## The phases at sizes `s` and rate `ρ` -/

section Phases

variable (prog : LeanIsaProgram) (input : SecondDigest.PublicInput₂) {s : Sizes} {ρ : ℕ}

open Classical in
/-- **The public input for two digests at the table point `pt`, then the rest, at `σ`**
(`pubPartAt₂`). -/
noncomputable def pubPartAt₂ (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (pt : Vector E (leanIsaInstance prog s).τmax) :
    GroupSpec (SecondDigest.pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (fun h ↦ (OutLanesAt s cl pt.toList ∧
          PubPre₂ σ prog s (Cs prog s ρ) cl input.first input.second pt h) ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ _ ↦ False) εLean ((L₀ : ℝ≥0∞) * ((overE 7 : ℝ≥0) : ℝ≥0∞)) 0 :=
  if hout : OutLanesAt s cl pt.toList then
    (((GroupSpec.frame (GroupSpec.retInv (pubPhaseSpec₂ σ prog s (Cs prog s ρ) cl input.first
        input.second pt (cs_stable prog s ρ) (cs_ncard prog s ρ hw)
        (T := (L₀ : ℝ≥0∞) * KeccakGkr.errE 6)).toGroup
        (fun pc ↦ pc.length ≤ 6) (SecondDigest.retOK_publicInputPhase₂ _ _ _))
      _ (stackShape_keep (SecondDigest.movesOK_publicInputPhase₂ _ _ _) _ _)).mono
      (Pre' := fun h ↦ (OutLanesAt s cl pt.toList ∧
          PubPre₂ σ prog s (Cs prog s ρ) cl input.first input.second pt h) ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ hp ↦ ⟨hp.1.2, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pc ↦
      if hpc : pc.length ≤ 6 then
        (keccakPart σ prog hw hlb 551 le_rfl (cl ++ pc) (by rw [List.length_append]; omega)).mono
          (fun _ hp ↦ ⟨⟨pt, fun l ↦ (hout l).imp fun _ hv ↦ List.mem_append_left _ hv,
            hp.1.1⟩, hp.2⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else (Spec.dead.mono (fun _ hp ↦ hpc hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl
        le_rfl).toGroup).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (pubLead_le L₀) le_rfl
  else (Spec.dead.mono (fun _ hp ↦ hout hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toGroup

open Classical in
/-- **Everything after the stack's root for two digests, at `σ`** (`restSpec₂`). -/
noncomputable def restSpec₂ (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) :
    GroupSpec ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        SecondDigest.pubProg₂ (prog := prog) (s := s) (ρ := ρ) input cl)
      (fun h ↦ CommitPost₂ σ prog input (verifierLayout prog s, ρ) () h)
      (fun _ _ ↦ False) εLean (abError (leanIsaInstance prog s) L₀ + 0) 0 :=
  have he := phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
    (B_leanIsa_le prog s)
  GroupSpec.congr (VerifierProgram.bind_assoc _ _ _) <|
    ((GroupSpec.frame (GroupSpec.retInv (busTableSpec σ prog s input.first
        (SecondDigest.candsOf₂ prog input s ρ)
        (fun W ↦ (SecondDigest.candsOf₂_bound prog input s ρ hw W).1)
        (fun W ↦ (SecondDigest.candsOf₂_bound prog input s ρ hw W).2) he.2.1 he.2.2.1
        he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 (he.2.2.2.2.2.2.2.1 _)).toGroup
        (fun cl ↦ cl.length ≤ 545) (retOK_busTable _))
      _ (stackShape_keep (movesOK_busTable _) _ _)).mono
      (fun h hp ↦ ⟨commitDoom₂_hdoom σ prog input s ρ h hp.1, hp.2⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.length ≤ 545 then
        (GroupSpec.exPre fun pt ↦ pubPartAt₂ σ prog input hw hlb cl hcl pt).mono
          (fun h hp ↦ by
            obtain ⟨pt, hout, hpre⟩ := tablePost_pubPre σ prog s input.first
              (SecondDigest.candsOf₂ prog input s ρ)
              (SecondDigest.HoldingSecond prog s (Cs prog s ρ) input.second)
              (SecondDigest.holdingSecond_mem prog input s ρ) cl h hp.1.1
            exact ⟨pt, ⟨hout, hpre⟩, hp.2⟩) (fun _ _ h ↦ h)
          le_rfl le_rfl le_rfl
      else (Spec.dead.mono (fun _ hp ↦ hcl hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toGroup

/-- **`verify_execution` with a second public digest after the announced sizes at `σ`**, at good
sizes (`realSpec₂`). -/
noncomputable def realSpec₂ (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) :
    GroupSpec (SecondDigest.veBody₂ (publicInputDigest input.first)
        (publicInputDigest input.second) (verifierLayout prog s) ρ) (fun _ ↦ False)
      (fun _ _ ↦ False) εLean 0 0 :=
  (commitSpec (CommitPost₂ σ prog input (verifierLayout prog s, ρ))
      (verifierLayout prog s).stackLog ρ
      (phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
        (B_leanIsa_le prog s)).1).toGroup.bind' fun _ ↦
    restSpec₂ σ prog input hw hlb

end Phases

/-! ## The whole program -/

section Whole

variable (prog : LeanIsaProgram) (input : SecondDigest.PublicInput₂)

open Classical in
/-- `verify_execution` with a second public digest after the announced value `a` at `σ`
(`bodySpec₂`). -/
noncomputable def bodySpec₂ (a : Verifier.Layout × ℕ) :
    GroupSpec (SecondDigest.veBody₂ (publicInputDigest input.first)
      (publicInputDigest input.second) a.1 a.2) (fun _ ↦ False) (fun _ _ ↦ False) εLean 0 0 :=
  if h : ∃ s, Good prog a s then
    (realSpec₂ σ prog input (s := h.choose) (ρ := a.2)
      (by rw [← h.choose_spec.1]; exact h.choose_spec.2.2.1)
      (by rw [← h.choose_spec.1]; exact h.choose_spec.2.2.2)).congr
      (by rw [h.choose_spec.1])
  else Spec.dead.toGroup

/-- **`verify_execution` with a second public digest at `σ`** (`veSpec₂`). -/
noncomputable def veSpec₂ :
    GroupSpec (SecondDigest.verifyExecutionClaims₂ computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second)) (fun _ ↦ False)
      (fun _ _ ↦ False) εLean 0 0 :=
  (readSizesSpec (bytecodeWords prog) (fun _ _ ↦ False)).toGroup.bind' (bodySpec₂ σ prog input)

/-- **The verifier with a second public digest at two segment functions**, as a group
specification (`leanVmSpec₂`). -/
@[irreducible] noncomputable def leanVmSpec₂ :
    GroupSpec (SecondDigest.leanVmVerifierProgram₂ (bytecodeWords prog)
      (publicInputDigest input.first) (publicInputDigest input.second)) (fun _ ↦ False)
      (fun b _ ↦ b = false) εLean 0 0 :=
  ((veSpec₂ σ prog input).bind' fun _ ↦
    ((Spec.ret (Post := fun b _ ↦ b = false) true).mono (fun _ h ↦ h.elim) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).toGroup).congr (SecondDigest.leanVmProgram₂_eq _ _ _).symm

end Whole

end
end Recursion.Seg
