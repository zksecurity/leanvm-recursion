/-
  Recursion.Doom.Table

  The executable doom of leanVM's table sumcheck decides theirs.
-/

module

public import RecursionStatement.Doom.Table
public import Recursion.Doom.Bus

/-!
# The table sumcheck

`tableRelB_iff`: the stage relation is decided through the invariant and the running claim.
`decides_tableTerms`, `decides_tableSumcheck`, `decides_tablePhase`, and `decides_busTable`: the bus
phase then the table sumcheck at the leanISA instance, from any history.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.LeanIsa CompPoly

@[expose] public section

variable {Dom : List Ev → Prop} {εmax : ENNReal}

theorem tableRelB_iff (I : M3Instance) (j : ℕ) (x : SumcheckRound.Stmt (Data I) E j)
    (o : ∀ i, TheOracle I i) :
    tableRelB I j x o = true ↔ ((x, o), ()) ∈ SumcheckRound.rel (tableFamily I) j := by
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

variable (I : M3Instance) (hI : Bus.Conditions I) {cl : Word → List (∀ i, TheOracle I i)}
  {cands : Word → Set (∀ i, TheOracle I i)} (hcl : ListsCands cl cands) (input : I.Stmt)
  (layout : Verifier.Layout)

include hcl

/-- **`tableSumcheckSpec`, decided.** -/
theorem decides_tableSumcheck (colOf : I.ColumnId → ℕ) (w : BusWit)
    (fid : TableFid I hI input layout colOf w) (hd : I.d ≤ 2) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ENNReal}
    (he : roundError L₀ 3 + T ≤ εmax) (hT : T ≤ εmax) (ξ : E) :
    Decides Dom (tableSumcheckB I hI cl input layout w ξ)
      (Verifier.tableSumcheckClaims layout.tableLogHeights (w.result layout).forms (cpsOf ξ)
        (fpsOf ξ) (w.result layout).point (dot (fpsOf ξ) (w.result layout).totals))
      (tableSumcheckSpec I hI cands input layout colOf w fid hd hfin hcard he hT ξ).D := by
  unfold tableSumcheckSpec tableSumcheckB
  refine decides_bind' (decides_wireSumcheck hcl (tableFamily I) (tableRelB_iff I) _ _ hfin hcard
    _ he _ _ _ _ _ _ _) fun r ↦ ?_
  obtain ⟨ch, claim⟩ := r
  refine decides_bind' (decides_mono (decides_tableTerms hT _ _ _ _ _ _ _ _ _ _ _
    (sumcheckPostB_iff hcl (tableFamily I) (tableRelB_iff I) _ _ _ _))) fun r ↦ ?_
  obtain ⟨final, claims⟩ := r
  exact decides_noEvents (noEvents_bind (noEvents_require _) fun _ ↦ noEvents_ret _)

/-- **`tablePhaseSpec`, decided.** -/
theorem decides_tablePhase (colOf : I.ColumnId → ℕ) (w : BusWit)
    (fid : TableFid I hI input layout colOf w) (hd : I.d ≤ 2) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ENNReal}
    (he : roundError L₀ 3 + T ≤ εmax) (hT : T ≤ εmax) :
    Decides Dom (tablePhaseB I hI cl input layout w) (tablePhaseClaims layout (w.result layout))
      (tablePhaseSpec I hI cands input layout colOf w fid hd hfin hcard he hT).D := by
  unfold tablePhaseSpec tablePhaseB
  exact decides_bind' (decides_sampleE fun _ _ _ ↦ hdoomB_iff hcl (tableRelB_iff I 0) _ _) fun ξ ↦
    decides_bind' (decides_tableSumcheck I hI hcl input layout colOf w fid hd hfin hcard he hT ξ)
      fun _ ↦ decides_mono decides_ret

end Phase

/-- **`busTableSpec_leanIsa`, decided.** -/
theorem decides_busTable (prog : LeanIsaProgram) (s : Sizes)
    (fl : Option (KeccakRegion (shape prog s)))
    {cl : Word → List (∀ i, TheOracle (leanIsaWith prog s fl) i)}
    {cands : Word → Set (∀ i, TheOracle (leanIsaWith prog s fl) i)} (hcl : ListsCands cl cands)
    (input : PublicInput) {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hab : abError (leanIsaWith prog s fl) L₀ < 1)
    (he4 : roundError L₀ 4 ≤ εmax) (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax)
    (hlam : lambdaError L₀ + 0 ≤ εmax) {T : ENNReal} (he3 : roundError L₀ 3 + T ≤ εmax)
    (hTf : T ≤ εmax)
    (hxi : xiError (leanIsaWith prog s fl) L₀ + sumcheckLead
      (List.replicate ((verifierLayout prog s).tableLogHeights.foldl max 0) none) T ≤ εmax) :
    Decides Dom (busTableB prog s fl cl input)
      ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind
        (tablePhaseClaims (verifierLayout prog s)))
      (busTableSpec_leanIsa (prog := prog) (s := s) (fl := fl) (input := input) cands hfin hcard hab he4
        hT hlam he3 hTf hxi).D := by
  unfold busTableSpec_leanIsa busTableB
  exact decides_busThen4 _ _ hcl _ _ hxi (fun w h4 ↦
    decides_dite (fun hw ↦ decides_tablePhase _ _ hcl _ _ _ w _ le_rfl hfin hcard he3 hTf)
      fun _ ↦ decides_mono decides_dead) hfin hcard _ _ hab he4 hT hlam

end
end Recursion.Doom
