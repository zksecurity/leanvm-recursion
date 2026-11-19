/-
  Recursion.Doom.Table

  The executable doom of leanVM's table sumcheck decides theirs.
-/

module

public import RecursionStatement.Doom.Table
public import Recursion.Doom.Bus

/-!
# The table sumcheck

`tableRelB_iff`: at Keccak's segments, the stage relation is leanVM's, decided through the
invariant and the running claim. `decides_tableTerms`, `decides_tableSumcheck`,
`decides_tablePhase`, and `decides_busTable`: the bus phase then the table sumcheck at the leanISA
instance, from any history.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.LeanIsa CompPoly

@[expose] public section

variable {Dom : List Ev → Prop} {εmax : ENNReal}

theorem tableRelB_iff (prog : LeanIsaProgram) (s : Sizes) (j : ℕ)
    (x : SumcheckRound.Stmt (Data (Seg.inst prog s)) E j) (o : ∀ i, TheOracle (Seg.inst prog s) i) :
    tableRelB deployedSegments prog s j x o = true ↔
      ((x, o), ()) ∈ SumcheckRound.rel (tableFamily (Seg.inst prog s)) j := by
  simp only [tableRelB, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

/-- **`tableTermsSpec`, decided.** -/
theorem decides_tableTerms {T : ENNReal} (hT : T ≤ εmax) (cps fps point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (hw : ∀ r ∈ rows, 0 < r.1.width) (cursor : ℕ)
      (final : E) (claims : List Verifier.ColumnClaim) (P : List Ev → Prop)
      (hP : ∀ h x, P h → P (h ++ [Ev.read x])) (p : List Ev → Bool) (_ : ∀ h, p h = true ↔ P h)
      {Dom : List Ev → Prop},
      Decides Dom (tableTermsB p rows) (tableTermsClaims cps fps point rows cursor final claims)
        (tableTermsSpec hT P hP cps fps point rows hw cursor final claims).D
  | [], _, _, _, _, _, _, _, _, _ => decides_mono decides_ret
  | (table, height, forms, weight) :: rest, hw, cursor, final, claims, P, hP, p, hp, _ => by
    rw [tableTermsSpec, tableTermsB]
    exact decides_congr (decides_bind' (decides_readNSucc hp _) fun evaluations ↦
      decides_mono (decides_tableTerms hT cps fps point rest _ _ _ _ _ _ _ fun h ↦ by
        simp only [Bool.and_eq_true, decide_eq_true_eq, hp]))

section Phase

variable (prog : LeanIsaProgram) (s : Sizes)
  {cl : Word → List (∀ i, TheOracle (Seg.inst prog s) i)}
  {cands : Word → Set (∀ i, TheOracle (Seg.inst prog s) i)} (hcl : ListsCands cl cands)
  (input : PublicInput) (layout : Verifier.Layout)

include hcl

/-- **`tableSumcheckSpec`, decided.** -/
theorem decides_tableSumcheck (colOf : (Seg.inst prog s).ColumnId → ℕ) (w : BusWit)
    (fid : TableFid (Seg.inst prog s) (leanIsaWith_conditions prog s _) input layout colOf w)
    (hd : (Seg.inst prog s).d ≤ 2) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ENNReal}
    (he : roundError L₀ 3 + T ≤ εmax) (hT : T ≤ εmax) (ξ : E) :
    Decides Dom (tableSumcheckB deployedSegments prog s cl input layout w ξ)
      (Verifier.tableSumcheckClaims layout.tableLogHeights (w.result layout).forms (cpsOf ξ)
        (fpsOf ξ) (w.result layout).point (dot (fpsOf ξ) (w.result layout).totals))
      (tableSumcheckSpec (Seg.inst prog s) (leanIsaWith_conditions prog s _) cands input layout
        colOf w fid hd hfin hcard he hT ξ).D := by
  unfold tableSumcheckSpec tableSumcheckB
  refine decides_bind' (decides_wireSumcheck hcl (tableFamily (Seg.inst prog s))
    (tableRelB_iff prog s) _ _ hfin hcard _ he _ _ _ _ _ _ _) fun r ↦ ?_
  obtain ⟨ch, claim⟩ := r
  refine decides_bind' (decides_mono (decides_tableTerms hT _ _ _ _ _ _ _ _ _ _ _
    (sumcheckPostB_iff hcl (tableFamily (Seg.inst prog s)) (tableRelB_iff prog s) _ _ _ _)))
    fun r ↦ ?_
  obtain ⟨final, claims⟩ := r
  exact decides_noEvents (noEvents_bind (noEvents_require _) fun _ ↦ noEvents_ret _)

/-- **`tablePhaseSpec`, decided.** -/
theorem decides_tablePhase (colOf : (Seg.inst prog s).ColumnId → ℕ) (w : BusWit)
    (fid : TableFid (Seg.inst prog s) (leanIsaWith_conditions prog s _) input layout colOf w)
    (hd : (Seg.inst prog s).d ≤ 2) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ENNReal}
    (he : roundError L₀ 3 + T ≤ εmax) (hT : T ≤ εmax) :
    Decides Dom (tablePhaseB deployedSegments prog s cl input layout w)
      (tablePhaseClaims layout (w.result layout))
      (tablePhaseSpec (Seg.inst prog s) (leanIsaWith_conditions prog s _) cands input layout colOf w
        fid hd hfin hcard he hT).D := by
  unfold tablePhaseSpec tablePhaseB
  exact decides_bind' (decides_sampleE fun _ _ _ ↦ hdoomB_iff hcl (tableRelB_iff prog s 0) _ _)
    fun ξ ↦ decides_bind' (decides_tableSumcheck prog s hcl input layout colOf w fid hd hfin hcard
      he hT ξ) fun _ ↦ decides_mono decides_ret

/-- **`busTableSpec_leanIsa`, decided.** -/
theorem decides_busTable {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hab : abError (Seg.inst prog s) L₀ < 1)
    (he4 : roundError L₀ 4 ≤ εmax) (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax)
    (hlam : lambdaError L₀ + 0 ≤ εmax) {T : ENNReal} (he3 : roundError L₀ 3 + T ≤ εmax)
    (hTf : T ≤ εmax)
    (hxi : xiError (Seg.inst prog s) L₀ + sumcheckLead
      (List.replicate ((verifierLayout prog s).tableLogHeights.foldl max 0) none) T ≤ εmax) :
    Decides Dom (busTableB deployedSegments prog s cl input)
      ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind
        (tablePhaseClaims (verifierLayout prog s)))
      (busTableSpec_leanIsa (prog := prog) (s := s) (fl := some (keccakRegion prog s))
        (input := input) cands hfin hcard hab he4 hT hlam he3 hTf hxi).D := by
  unfold busTableSpec_leanIsa busTableB
  exact decides_busThen4 prog s hcl input _ hxi (fun w h4 ↦
    decides_dite (fun hw ↦ decides_tablePhase prog s hcl input _ _ w _ le_rfl hfin hcard he3 hTf)
      fun _ ↦ decides_mono decides_dead) hfin hcard _ _ hab he4 hT hlam

end Phase

end
end Recursion.Doom
