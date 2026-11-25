/-
  Recursion.Seg.Assemble

  leanVM's specification of the whole verifier at two segment functions, as a group
  specification.
-/

module

public import Recursion.Seg.KeccakSpec
public import Recursion.Doom.Pub
public import LeanVM.SecondDigest.Assemble

/-!
# The verifier at two segment functions

`leanVmSpec σ prog input` is leanVM's `leanVmSpec` (`EndToEnd/Sound/Assemble.lean`) with the
stack's root, the bus phase, the table sumcheck, the public input and the start of the Keccak
reduction at segment functions `σ`, composed as leanVM composes them (`keccakPart`, `pubPartAt`,
`restSpec`, `realSpec`, `bodySpec`, `veSpec`), as a group specification. From the first product
read of the Keccak reduction on it is leanVM's (`midSpec`, ring switching, the stacked opening).
Its errors are leanVM's (`phase_errors`, `pubLead_le`): every group's escape, discounted by its
proof of work, is at most `2^-128`.

The seams at `σ` are leanVM's proofs on the reader: the stack's root creates doom on the relation
at `σ` (`commitDoom_hdoom`), and the table seam at `σ` is the public input's doom at `σ`
(`tablePost_pubPre`, through `wireHolds_iff`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open CompPoly CMlPolynomialEval
open scoped ENNReal NNReal

@[expose] public section

variable (σ : Segments)

/-! ## The seams at `σ` -/

section Seams

variable (prog : LeanIsaProgram) (s : Sizes)

/-- A column other than an output lane is read off the stack at every `σ`. -/
theorem colAt_of_not_isOut (q : Column (leanIsaμ prog s)) {c : Col} (hc : ¬ IsOut c) :
    colAt σ prog s q c = (leanIsaInstance prog s).column q c := by
  unfold colAt Seg.derived M3Instance.column
  simp only [dite_eq_right hc, LeanIsa.derived]
  rfl

/-- **The program's claim on an instance column at `σ` is the instance's claim on the columns at
`σ`** (`wireHolds_iff`). -/
theorem wireHolds_iff (col : Col) (z : Vector E (kappa prog s col)) (v : E)
    (q : Column (verifierLayout prog s).stackLog) :
    WireHolds σ prog s ⟨refCol col, z.toList, v⟩ q ↔
      Holds (inst prog s) (colAt σ prog s (toI prog s q)) ⟨col, z, v⟩ := by
  by_cases ho : IsOut col
  · have hm : refCol col ∈ keccakOutputColumns := (mem_keccakOutputColumns_pyCol col).mpr ho
    have he := eq_outCol_of_isOut ho
    unfold WireHolds
    rw [ite_eq_left hm]
    simp only
    generalize hl : (⟨(refCol col - 113) % 25, Nat.mod_lt _ (by norm_num)⟩ : Fin 25) = l at he ⊢
    subst he
    unfold Holds
    constructor
    · rintro ⟨hl, h⟩
      exact h
    · intro h
      exact ⟨by simp; rfl, h⟩
  · have hm : refCol col ∉ keccakOutputColumns := (mem_keccakOutputColumns_pyCol col).not.mpr ho
    rw [wireHolds_off σ prog s hm, Front.wireHolds_iff prog s col z v q]
    unfold Holds LeanVM.Protocol.ColumnClaim.Holds
    rw [colAt_of_not_isOut σ prog s _ ho]

/-- The public lines read memory columns only: they are the same at every `σ`. -/
theorem publicLinesHold_iff (input : PublicInput) (q : Column (leanIsaμ prog s)) :
    PublicLinesHold (inst prog s) (colAt σ prog s q) input ↔
      (leanIsaInstance prog s).PublicLinesHold input q := by
  have hm : ∀ i : Fin 4, ¬ IsOut (memCol i) := fun i hi ↦ by
    have := hi.1
    simp [memCol, opIdx] at this
  unfold PublicLinesHold M3Instance.PublicLinesHold
  refine forall₂_congr fun l hl ↦ ?_
  have hc : ¬ IsOut l.col := by
    simp only [inst, leanIsaWith, LeanIsa.publicLines, Vector.toList_mk, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> exact hm _
  rw [colAt_of_not_isOut σ prog s q hc]

variable (input' : PublicInput)

/-- **The doom the stack's root creates at `σ`** (`CommitDoom`): no candidate of the committed
word satisfies the relation of the stack's root at `σ`. -/
def CommitDoom (A : ℕ → ℕ → ℕ) (a : Verifier.Layout × ℕ) (h : List Ev) : Prop :=
  ∃ s W₀, a.1 = verifierLayout prog s ∧ firstWord h = some W₀ ∧
    ∀ q ∈ Candidates (leanIsaμ prog s) a.2 (A (leanIsaμ prog s) a.2) W₀,
      ¬ M3Holds σ prog s input' q

/-- **The doom the stack's root creates at `σ`, with the shape of the commitments**
(`CommitPost`). -/
def CommitPost (a : Verifier.Layout × ℕ) (_ : Unit) (h : List Ev) : Prop :=
  CommitDoom σ prog input' thrOf a h ∧ StackShape a.1.stackLog a.2 h

/-- **The root's doom at `σ` is the bus phase's** (`commitDoom_hdoom`). -/
theorem commitDoom_hdoom (A : ℕ → ℕ → ℕ) (ρ : ℕ) (h : List Ev)
    (hD : CommitDoom σ prog input' A (verifierLayout prog s, ρ) h) :
    HDoom (candsOf prog s ρ A) (Read.commitSeam (colAt σ prog s) (aux σ (inst prog s))) input'
      h := by
  obtain ⟨s', W, hs, hW, hq⟩ := hD
  obtain rfl := verifierLayout_injective prog hs.symm
  exact ⟨W, hW, by rintro _ ⟨q, hq', rfl⟩ hin; exact hq q hq' hin⟩

/-- **The table seam at `σ` on the wire is the public input's doom at `σ`**
(`tablePost_pubPre`). -/
theorem tablePost_pubPre (cands' : Word → Set (∀ i, TheOracle (inst prog s) i))
    (C : List Ev → Set (Column (verifierLayout prog s).stackLog))
    (hC : ∀ h q, q ∈ C h → ∀ W, firstWord h = some W → (fun _ ↦ toI prog s q) ∈ cands' W)
    (claims : List Verifier.ColumnClaim) (h : List Ev)
    (hpost : Read.TablePost (colAt σ prog s) (auxAt σ (inst prog s)) cands' input' refCol claims
      h) :
    ∃ pt : Vector E (leanIsaInstance prog s).τmax, OutLanesAt s claims pt.toList ∧
      PubPre σ prog s C claims input' pt h := by
  obtain ⟨W, tout, hW, hR, hin, hcl, st, v, rfl⟩ := hpost
  refine ⟨st.2.1.reverse, fun l ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hcol, hpt⟩ := outLane_mem_tableOut prog s st v l
    refine ⟨c.value, ?_⟩
    have := hcl c hc
    rw [hcol, hpt] at this
    exact this
  · rintro q hq ⟨hcols, hpl, haux⟩
    refine hR _ (hC h q hq W hW) ⟨fun c hc ↦ ?_, ?_, haux⟩
    · exact (wireHolds_iff σ prog s c.col c.point c.value q).mp (hcols _ (hcl c hc))
    · rw [hin]
      exact (publicLinesHold_iff σ prog s input' (toI prog s q)).2 hpl

end Seams

/-! ## The phases at sizes `s` and rate `ρ` -/

section Phases

variable (prog : LeanIsaProgram) (input : PublicInput) {s : Sizes} {ρ : ℕ}

/-- **The Keccak reduction, ring switching and the stacked opening at `σ`** (`keccakPart`), from
at most `n ≤ 551` claims: the opening batches at most `n + 2`. -/
noncomputable def keccakPart (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (n : ℕ) (hn : n ≤ 551)
    (cl : List Verifier.ColumnClaim) (hcl : cl.length ≤ n) :
    GroupSpec (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      (fun h ↦ KeccakPre σ prog s (Cs prog s ρ) cl h ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ _ ↦ False) εLean ((L₀ : ℝ≥0∞) * KeccakGkr.errE 6) 0 :=
  have he := phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
    (B_leanIsa_le prog s)
  (GroupSpec.frame (GroupSpec.retInv (keccakPhaseSpec σ prog s (Cs prog s ρ) (cs_stable prog s ρ)
      (cs_ncard prog s ρ hw)
      (T := (∑ _i ∈ Finset.range 6, (L₀ : ℝ≥0∞) * ((overE 1 : ℝ≥0) : ℝ≥0∞)) +
        eBatch (n + 2) (code₀ (verifierLayout prog s).stackLog ρ))
      (SecondDigest.openingError_le₂ (n + 2) _ (by omega) (listMax_le hw))
      he.2.2.2.2.2.2.2.2.2 cl)
      (fun r ↦ r.1.length ≤ cl.length + 1) (retOK_keccakPhase _ cl))
    _ (stackShape_keep (movesOK_keccakPhase _ cl) _ _)).bind' fun r ↦
    if hr : r.1.length ≤ n + 1 then
      ((ringPart hw r.1 r.2.1 r.2.2).mono (fun _ hp ↦ ⟨hp.1.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl
        (add_le_add le_rfl (eBatch_le_of_le _ (by omega))) le_rfl).toGroup
    else (Spec.dead.mono (fun _ hp ↦ hr (by have := hp.1.2; omega)) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl).toGroup

open Classical in
/-- **The public input at the table point `pt`, then the rest, at `σ`** (`pubPartAt`). -/
noncomputable def pubPartAt (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (pt : Vector E (leanIsaInstance prog s).τmax) :
    GroupSpec (Doom.pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (fun h ↦ (OutLanesAt s cl pt.toList ∧ PubPre σ prog s (Cs prog s ρ) cl input pt h) ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ _ ↦ False) εLean ((L₀ : ℝ≥0∞) * ((overE 7 : ℝ≥0) : ℝ≥0∞)) 0 :=
  if hout : OutLanesAt s cl pt.toList then
    (((GroupSpec.frame (GroupSpec.retInv (pubPhaseSpec σ prog s (Cs prog s ρ) cl input pt
        (cs_stable prog s ρ) (cs_ncard prog s ρ hw) (T := (L₀ : ℝ≥0∞) * KeccakGkr.errE 6)).toGroup
        (fun pc ↦ pc.length ≤ 3) (retOK_publicInputPhase _ _))
      _ (stackShape_keep (movesOK_publicInputPhase _ _) _ _)).mono
      (Pre' := fun h ↦ (OutLanesAt s cl pt.toList ∧
          PubPre σ prog s (Cs prog s ρ) cl input pt h) ∧
        StackShape (verifierLayout prog s).stackLog ρ h)
      (fun _ hp ↦ ⟨hp.1.2, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun pc ↦
      if hpc : pc.length ≤ 3 then
        (keccakPart σ prog hw hlb 549 (by norm_num) (cl ++ pc)
            (by rw [List.length_append]; omega)).mono
          (fun _ hp ↦ ⟨⟨pt, fun l ↦ (hout l).imp fun _ hv ↦ List.mem_append_left _ hv,
            hp.1.1⟩, hp.2⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else (Spec.dead.mono (fun _ hp ↦ hpc hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl
        le_rfl).toGroup).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (pubLead_le L₀) le_rfl
  else (Spec.dead.mono (fun _ hp ↦ hout hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toGroup

open Classical in
/-- **Everything after the stack's root, at `σ`** (`restSpec`). -/
noncomputable def restSpec (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) :
    GroupSpec ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        Doom.pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (fun h ↦ CommitPost σ prog input (verifierLayout prog s, ρ) () h)
      (fun _ _ ↦ False) εLean (abError (leanIsaInstance prog s) L₀ + 0) 0 :=
  have he := phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
    (B_leanIsa_le prog s)
  GroupSpec.congr (VerifierProgram.bind_assoc _ _ _) <|
    ((GroupSpec.frame (GroupSpec.retInv (busTableSpec σ prog s input
        (candsOf prog s ρ thrOf) (fun W ↦ (candsOf_bound hw W).1)
        (fun W ↦ (candsOf_bound hw W).2) he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1
        he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 (he.2.2.2.2.2.2.2.1 _)).toGroup
        (fun cl ↦ cl.length ≤ 545) (retOK_busTable _))
      _ (stackShape_keep (movesOK_busTable _) _ _)).mono
      (fun h hp ↦ ⟨commitDoom_hdoom σ prog s input thrOf ρ h hp.1, hp.2⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun cl ↦
      if hcl : cl.length ≤ 545 then
        (GroupSpec.exPre fun pt ↦ pubPartAt σ prog input hw hlb cl hcl pt).mono
          (fun h hp ↦ by
            obtain ⟨pt, hout, hpre⟩ := tablePost_pubPre σ prog s input (candsOf prog s ρ thrOf)
              (Cs prog s ρ) (candsL_mem prog s ρ thrOf) cl h hp.1.1
            exact ⟨pt, ⟨hout, hpre⟩, hp.2⟩) (fun _ _ h ↦ h)
          le_rfl le_rfl le_rfl
      else (Spec.dead.mono (fun _ hp ↦ hcl hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toGroup

/-- **`verify_execution` after the announced sizes at `σ`**, at good sizes (`realSpec`). -/
noncomputable def realSpec (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) :
    GroupSpec (veBody (publicInputDigest input) (verifierLayout prog s) ρ) (fun _ ↦ False)
      (fun _ _ ↦ False) εLean 0 0 :=
  (commitSpec (CommitPost σ prog input (verifierLayout prog s, ρ))
      (verifierLayout prog s).stackLog ρ
      (phase_errors (leanIsaInstance prog s) ((μBus_le prog s hlb).trans (by norm_num))
        (B_leanIsa_le prog s)).1).toGroup.bind' fun _ ↦
    restSpec σ prog input hw hlb

end Phases

/-! ## The whole program -/

section Whole

variable (prog : LeanIsaProgram) (input : PublicInput)

open Classical in
/-- `verify_execution` after the announced value `a` at `σ` (`bodySpec`). -/
noncomputable def bodySpec (a : Verifier.Layout × ℕ) :
    GroupSpec (veBody (publicInputDigest input) a.1 a.2) (fun _ ↦ False) (fun _ _ ↦ False) εLean 0
      0 :=
  if h : ∃ s, Good prog a s then
    (realSpec σ prog input (s := h.choose) (ρ := a.2)
      (by rw [← h.choose_spec.1]; exact h.choose_spec.2.2.1)
      (by rw [← h.choose_spec.1]; exact h.choose_spec.2.2.2)).congr
      (by rw [h.choose_spec.1])
  else Spec.dead.toGroup

/-- **`verify_execution` at `σ`** (`veSpec`). -/
noncomputable def veSpec :
    GroupSpec (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input)) (fun _ ↦ False) (fun _ _ ↦ False) εLean 0 0 :=
  (readSizesSpec (bytecodeWords prog) (fun _ _ ↦ False)).toGroup.bind' (bodySpec σ prog input)

/-- **leanVM's verifier at two segment functions**, as a group specification (`leanVmSpec`). -/
@[irreducible] noncomputable def leanVmSpec :
    GroupSpec (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) (fun _ ↦ False)
      (fun b _ ↦ b = false) εLean 0 0 :=
  ((veSpec σ prog input).bind' fun _ ↦
    ((Spec.ret (Post := fun b _ ↦ b = false) true).mono (fun _ h ↦ h.elim) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).toGroup).congr (leanVmProgram_eq _ _).symm

end Whole

end
end Recursion.Seg
