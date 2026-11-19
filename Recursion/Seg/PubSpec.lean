/-
  Recursion.Seg.PubSpec

  leanVM's specifications of the bus phase with the table sumcheck, and of the public input, at two
  segment functions.
-/

module

public import Recursion.Seg.Region
public import LeanVM.Protocol.EndToEnd.Front.PubPhase
public import LeanVM.Protocol.EndToEnd.Front.KeccakBridge

/-!
# The bus phase, the table sumcheck and the public input at two segment functions

* `busTableSpec σ`: leanVM's `busTableSpec_leanIsa` on the reader of the candidates' columns at `σ`
  (`colAt σ`) with the Keccak predicate at `σ`, from doom on the relation of the stack's root at
  `σ` to the table seam at `σ`. The table phase's identities are leanVM's (`tableFid_leanIsa`):
  they read no candidate.
* `pub_escape σ`: the public input's challenge escapes `PubPre σ` (the program's claims read on the
  candidate's columns at `σ`, the public lines and the Keccak predicate at `σ`) with probability at
  most `L₀/|E|`. For a candidate whose claims and Keccak predicate at `σ` hold, its public lines
  fail, and leanVM's bound at the instance without a Keccak region (`pub_escape` at `fl = none`,
  whose Keccak predicate holds of every stack) bounds the challenges at which its public claims
  hold.
* `pubPhaseSpec σ`: leanVM's `pubPhaseSpecWith` with that escape.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.LeanIsa
open scoped NNReal ENNReal

@[expose] public section

variable (σ : Segments) (prog : LeanIsaProgram) (s : Sizes)

/-! ## The bus phase and the table sumcheck -/

section BusTable

variable (input : PublicInput) {εmax : ℝ≥0∞} (cands : Word → Set (∀ i, TheOracle (inst prog s) i))

/-- **The bus phase, then the table sumcheck, at `σ`** (`busTableSpec_leanIsa`). -/
noncomputable def busTableSpec {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hab : abError (inst prog s) L₀ < 1)
    (he4 : roundError L₀ 4 ≤ εmax) (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax)
    (hlam : lambdaError L₀ + 0 ≤ εmax) {T : ℝ≥0∞} (he3 : roundError L₀ 3 + T ≤ εmax)
    (hTf : T ≤ εmax)
    (hxi : xiError (inst prog s) L₀ + sumcheckLead
      (List.replicate ((verifierLayout prog s).tableLogHeights.foldl max 0) none) T ≤ εmax) :
    Spec ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind
        (tablePhaseClaims (verifierLayout prog s)))
      (HDoom cands (Read.commitSeam (colAt σ prog s) (aux σ (inst prog s))) input)
      (Read.TablePost (colAt σ prog s) (auxAt σ (inst prog s)) cands input refCol) εmax
      (abError (inst prog s) L₀ + 0) T :=
  Read.busThenSpec4 (colAt σ prog s) (aux σ (inst prog s)) cands
    (leanIsaWith_conditions prog s _) input (verifierLayout prog s) hxi
    (fun w h4 ↦ if hw : w.Shaped (inst prog s) then
      Read.tablePhaseSpec (colAt σ prog s) (aux σ (inst prog s)) (auxStage σ (inst prog s))
        (auxAt σ (inst prog s)) cands (leanIsaWith_conditions prog s _) input
        (verifierLayout prog s) (stageLaws σ (inst prog s)) refCol w
        (tableFid_leanIsa prog s input (leanIsaWith_conditions prog s _) w hw h4) le_rfl hfin
        hcard he3 hTf
    else specOfFalse fun _ hp ↦ hw ⟨hp.1, hp.2.1, hp.2.2.1⟩)
    hfin hcard (μBus_ne_zero prog s) (busDepth_leanIsa prog s) hab he4 hT hlam

end BusTable

/-! ## The public input -/

section Pub

variable (C : List Ev → Set (Column (verifierLayout prog s).stackLog))
  (claims : List Verifier.ColumnClaim) (input : PublicInput)
  (pt : Vector E (leanIsaInstance prog s).τmax)

/-- **The public input's precondition at `σ`** (`PubPre`): no candidate satisfies the program's
claims read at `σ`, the public lines and the Keccak predicate at `σ` at `pt`. -/
def PubPre (h : List Ev) : Prop :=
  ∀ q ∈ C h, ¬ (ClaimsHoldBy (WireHolds σ prog s) claims q ∧
    (leanIsaInstance prog s).PublicLinesHold input (toI prog s q) ∧
      auxAt σ (inst prog s) pt.toList (toI prog s q))

/-- **The public input's postcondition at `σ`** (`PubPost`). -/
def PubPost (publicClaims : List Verifier.ColumnClaim) (h : List Ev) : Prop :=
  ∀ q ∈ C h, ¬ (ClaimsHoldBy (WireHolds σ prog s) (claims ++ publicClaims) q ∧
    auxAt σ (inst prog s) pt.toList (toI prog s q))

/-- A good challenge at `σ` (`PubGood`). -/
def PubGood (publicInput : Digest) (h₀ : List Ev) (r : E) : Prop :=
  ∃ q ∈ C h₀, ClaimsHoldBy (WireHolds σ prog s)
      (claims ++ pubClaims (verifierLayout prog s) publicInput r) q ∧
    auxAt σ (inst prog s) pt.toList (toI prog s q)

/-- A claim off the output lanes reads no segment. -/
theorem wireHolds_off {c : Verifier.ColumnClaim} (hc : c.column ∉ keccakOutputColumns)
    (q : Column (verifierLayout prog s).stackLog) :
    WireHolds σ prog s c q ↔ Front.WireHolds prog s c q := by
  unfold WireHolds
  rw [ite_eq_right hc, wireHolds_of_not_mem prog s hc]

/-- The memory claims, at the instance without a Keccak region (bridge A). -/
theorem pubLayoutHyp_none :
    pubLayoutHypWith prog s none (verifierLayout prog s) (toI prog s) (WireHolds σ prog s) := by
  intro j r v q h
  have hj : (⟨j.val, pubPoint (verifierLayout prog s) r, v⟩ : Verifier.ColumnClaim).column ∉
      keccakOutputColumns := by
    have := j.isLt
    simp only [keccakOutputColumns_eq, List.mem_map, List.mem_range, not_exists, not_and]
    omega
  exact pubLayoutHyp_verifierLayout prog s j r v q ((wireHolds_off σ prog s hj q).1 h)

/-- **The public input's challenge escapes at `σ`** with probability at most `L₀/|E|`. -/
theorem pub_escape {L₀ : ℕ} (hcard : ∀ h, (C h).ncard ≤ L₀) {h₀ : List Ev}
    (hpre : PubPre σ prog s C claims input pt h₀) :
    avgE (fun r ↦ indE (PubGood σ prog s C claims pt (publicInputDigest input) h₀ r)) ≤
      L₀ * ((overE 1 : ℝ≥0) : ℝ≥0∞) := by
  have := finite_column (verifierLayout prog s).stackLog
  have hfin : (C h₀).Finite := Set.toFinite _
  let P : Column (verifierLayout prog s).stackLog → E → Prop := fun q r ↦
    ClaimsHoldBy (WireHolds σ prog s) (claims ++ pubClaims (verifierLayout prog s)
      (publicInputDigest input) r) q ∧ auxAt σ (inst prog s) pt.toList (toI prog s q)
  refine (avgE_mono fun r ↦ indE_mono ?_).trans
    (avgE_indE_exists_le hfin (hcard h₀) (P := P) fun q hq ↦ ?_)
  · exact fun hg ↦ hg
  · by_cases hc : ClaimsHoldBy (WireHolds σ prog s) claims q ∧
        auxAt σ (inst prog s) pt.toList (toI prog s q)
    · have hpre' : PubPreWith prog s none (verifierLayout prog s) (fun _ ↦ {q}) (toI prog s)
          (WireHolds σ prog s) claims input (pt.cast rfl) h₀ := by
        intro q' hq' hall
        have hqq : q' = q := hq'
        rw [hqq] at hall
        exact hpre q hq ⟨hc.1, hall.2.1, hc.2⟩
      refine (avgE_mono fun r ↦ indE_mono fun hP ↦ ?_).trans
        ((Front.pub_escape prog s none (verifierLayout prog s) (fun _ ↦ {q}) (toI prog s)
          (WireHolds σ prog s) claims input (pt.cast rfl) (pubLayoutHyp_none σ prog s)
          (EndToEnd.Complete.digestScalars_publicDigest input) (L₀ := 1)
          (fun _ ↦ by rw [Set.ncard_singleton]) hpre').trans (by rw [Nat.cast_one, one_mul]))
      exact ⟨q, rfl, hP.1, fun r hr ↦ by simp at hr⟩
    · refine (avgE_mono fun r ↦ indE_mono (q := False) fun hP ↦
        hc ⟨fun c hc' ↦ hP.1 c (List.mem_append_left _ hc'), hP.2⟩).trans ?_
      refine (avgE_le_of_le fun r ↦ (indE_of_not not_false).le).trans ?_
      exact zero_le

open Classical in
/-- **The public input's specification at `σ`** (`pubPhaseSpecWith`). -/
noncomputable def pubPhaseSpec (hstable : CandsStable (verifierLayout prog s) C) {L₀ : ℕ}
    (hcard : ∀ h, (C h).ncard ≤ L₀) {εmax T : ℝ≥0∞} :
    Spec (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input))
      (PubPre σ prog s C claims input pt) (PubPost σ prog s C claims pt) εmax
      (L₀ * ((overE 1 : ℝ≥0) : ℝ≥0∞) + T) T :=
  Spec.congr (publicInputPhase_eq (verifierLayout prog s) (publicInputDigest input)).symm
    ((Spec.sampleE (L₀ * ((overE 1 : ℝ≥0) : ℝ≥0∞))
      (Post := fun r h ↦ PubPost σ prog s C claims pt
        (pubClaims (verifierLayout prog s) (publicInputDigest input) r) h)
      fun h₀ hpre ↦ by
        refine le_trans ?_ (pub_escape σ prog s C claims input pt hcard hpre)
        unfold avgE
        gcongr
        refine card_filter_le_sum_indE fun r hr ↦ ?_
        by_contra hg
        refine hr fun q hq hq' ↦ hg ⟨q, ?_, hq'⟩
        rwa [hstable h₀ [Ev.sample r] rfl] at hq).bind' fun r ↦
      Spec.ret (Post := PubPost σ prog s C claims pt)
        (pubClaims (verifierLayout prog s) (publicInputDigest input) r))

end Pub

end
end Recursion.Seg
