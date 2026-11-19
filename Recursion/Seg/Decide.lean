/-
  Recursion.Seg.Decide

  The executable doom at two segment functions decides the doom of leanVM's verifier at two
  segment functions as a group specification.
-/

module

public import Recursion.Seg.Assemble
public import Recursion.Seg.Agree

/-!
# The doom at two segment functions, decided

Item 8's executable doom at segment functions `σ` (`Seg.doomAt`, `RecursionStatement/Seg/Doom`)
decides the doom of the group specification `Seg.leanVmSpec σ` on every reachable history
(`doomAt_iff`). The proofs are those of `Recursion/Doom/` (leanVM's specifications decided by the
computed doom), part by part, at `σ`: the bus phase and the table sumcheck (`decides_busTable`),
the stack's root (`decides_commitSpec`), the public input (`decides_pubPartAt`,
`decides_exPrePub`), the start of the Keccak reduction and, from the first product read on, leanVM's
`midSpec` decided by leanVM's computed doom (`decides_gkrK`, through `decides_ofMove`), and the
assembly (`decides_leanVmSpec`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.TableSumcheck (Data)
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Recursion.Doom hiding abB abB4 gkrB busAtB busTailB4 busThenB4 tableRelB tableSumcheckB
  tablePhaseB busTableB commitDoomB commitPostB commitB claimsHoldB auxB pubPreB pubPostB pubPhaseB
  pubPartB restPubB gkrKB keccakPhaseKB keccakPartB restB realB leanVmB doomFrom leanVmWith
  decides_ab decides_ab4 decides_gkr busAtB_iff decides_busTail4 decides_busThen4 tableRelB_iff
  decides_tableSumcheck decides_tablePhase decides_busTable commitDoomB_iff commitPostB_iff
  decides_commitSpec claimsHoldB_iff auxB_iff pubPreB_iff pubPostB_iff decides_pubPhase
  decides_pubPartAt decides_exPrePub decides_gkrK decides_keccakPhase decides_keccakPart
  decides_restSpec decides_realSpec decides_bodySpec decides_leanVmSpec doomFrom_iff doomFrom_nil
  auxAt_take
open scoped ENNReal

@[expose] public section

variable (σ : Segments) {Dom : List Ev → Prop} {εmax : ENNReal}

/-! ## The bus phase and the table sumcheck -/

section BusTable

variable (prog : LeanIsaProgram) (s : Sizes) {cl : Word → List (∀ i, TheOracle (inst prog s) i)}
  {cands : Word → Set (∀ i, TheOracle (inst prog s) i)} (hcl : ListsCands cl cands)
  (input : PublicInput)

include hcl

/-- **`Read.abSpec` at `σ`, decided.** -/
theorem decides_ab (hI : Bus.Conditions (inst prog s)) {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hlt : abError (inst prog s) L₀ < 1) {T : ENNReal} :
    Decides Dom (abB σ prog s cl input) abProg
      (Read.abSpec (colAt σ prog s) (aux σ (inst prog s)) cands input hI (εmax := εmax) hfin hcard
        hlt (T := T)).D := by
  unfold Read.abSpec abB
  show Decides Dom _ abProg (Spec.noMoveD abProg _)
  exact decides_noMoveD fun _ _ _ _ _ _ ↦ hdoomB_memB_iff hcl (afterChallenge σ prog s) _ _

/-- **`Read.abSpec4` at `σ`, decided.** -/
theorem decides_ab4 (hI : Bus.Conditions (inst prog s)) {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hlt : abError (inst prog s) L₀ < 1) :
    Decides Dom (abB4 σ prog s cl input) abProg
      (Read.abSpec4 (colAt σ prog s) (aux σ (inst prog s)) cands input hI (εmax := εmax) hfin
        hcard hlt).D := by
  unfold Read.abSpec4 abB4
  exact decides_congr (decides_bind' (decides_ab σ prog s hcl input hI hfin hcard hlt) fun ab ↦
    Doom.decides_abGuard ab)

/-- **`Read.gkrSpec` at `σ`, decided.** -/
theorem decides_gkr (hI : Bus.Conditions (inst prog s)) (data : Bus.Data (inst prog s)) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀)
    (hμ : (inst prog s).μBus ≠ 0) (he : roundError L₀ 4 ≤ εmax)
    (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax) (hlam : lambdaError L₀ + 0 ≤ εmax) :
    Decides Dom (gkrB σ prog s cl data) (verifyGkrGrandProducts (inst prog s).μBus)
      (Read.gkrSpec (colAt σ prog s) (aux σ (inst prog s)) cands data hI hfin hcard hμ he hT
        hlam).D := by
  unfold Read.gkrSpec gkrB
  refine decides_bind' (decides_readE fun _ _ _ ↦
    hdoomB_memB_iff hcl (afterChallenge σ prog s) _ _) fun shared ↦ ?_
  refine decides_bind' (decides_readE fun _ _ _ ↦ by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [hdoomB_memB_iff hcl]
    rfl) fun count ↦ ?_
  exact decides_dite
    (fun _ ↦ decides_mono (decides_bind' Doom.decides_always0 fun _ ↦ decides_mono decides_ret))
    fun _ ↦ decides_mono (decides_bind'
      (decides_gkrLayers hcl (leaves σ prog s) (riders σ prog s) data hfin hcard he hT _ 0 _ _)
        fun _ ↦ decides_mono decides_ret)

theorem busAtB_iff (hI : Bus.Conditions (inst prog s))
    (hI' : hI = leanIsaWith_conditions prog s (some (keccakRegion prog s))) (w : BusWit)
    (h : List Ev) :
    busAtB σ prog s cl input w h = true ↔
      Read.BusAt (colAt σ prog s) (aux σ (inst prog s)) cands hI input w h := by
  subst hI'
  simp only [busAtB, Read.BusAt, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [hdoomB_memB_iff hcl]
  rfl

/-- **`Read.busTailSpec4` at `σ`, decided.** -/
theorem decides_busTail4 {β : Type} {k : BusWit → VerifierProgram β} {Q : β → List Ev → Prop}
    {Lk T : ENNReal} (hLk : Lk ≤ εmax)
    {K : ∀ w : BusWit, w.alphas.length = 4 → Spec (k w)
      (Read.BusAt (colAt σ prog s) (aux σ (inst prog s)) cands
        (leanIsaWith_conditions prog s _) input w) Q εmax Lk T}
    {dK : BusWit → List Ev → List Ev → Bool}
    (hK : ∀ w h4 {Dom : List Ev → Prop}, Decides Dom (dK w) (k w) (K w h4).D)
    (alphas : List E) (halpha : alphas.length = 4) (beta : E) (r : E × List E × List E) :
    Decides Dom (busTailB4 σ prog s cl input dK alphas beta r) (busTailK k alphas beta r)
      (Read.busTailSpec4 (colAt σ prog s) (aux σ (inst prog s)) cands
        (leanIsaWith_conditions prog s _) input hLk K alphas halpha beta r).D := by
  obtain ⟨countRoot, point, values⟩ := r
  have hP : ∀ h, (decide (point.length = (inst prog s).μBus) && decide (values.length = 3) &&
      hdoomB cl (memB (Gkr.relOut 3 (inst prog s).μBus (leaves σ prog s) (riders σ prog s)))
        (layerStmtOf (input, (toAlpha alphas, beta)) (inst prog s).μBus ⟨values, point⟩) h) =
          true ↔
      (point.length = (inst prog s).μBus ∧ values.length = 3 ∧
        HDoom cands (Gkr.relOut 3 (inst prog s).μBus (Read.leaves (colAt σ prog s))
          (Read.riders (colAt σ prog s) (aux σ (inst prog s))))
          (layerStmtOf (input, (toAlpha alphas, beta)) (inst prog s).μBus ⟨values, point⟩) h) :=
    fun h ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    rw [hdoomB_memB_iff hcl]
    rfl
  unfold Read.busTailSpec4 busTailB4
  refine decides_bind' decides_require fun _ ↦ ?_
  refine decides_bind' (decides_readNSucc hP 2) fun memory ↦ ?_
  refine decides_bind' (decides_readE fun h₀ _ _ ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hP]) fun mf ↦ ?_
  refine decides_bind' (decides_readE fun h₀ _ _ ↦
    busAtB_iff σ prog s hcl input _ rfl _ _) fun bf ↦ ?_
  exact hK _ halpha

/-- **`Read.busThenSpec4` at `σ`, decided.** -/
theorem decides_busThen4 {β : Type} {f : BusResult → VerifierProgram β}
    {Q : β → List Ev → Prop} {Lk T : ENNReal} (layout : Verifier.Layout) (hLk : Lk ≤ εmax)
    {K : ∀ w : BusWit, w.alphas.length = 4 →
      Spec (f (w.result layout)) (Read.BusAt (colAt σ prog s) (aux σ (inst prog s)) cands
        (leanIsaWith_conditions prog s _) input w) Q εmax Lk T}
    {dK : BusWit → List Ev → List Ev → Bool}
    (hK : ∀ w h4 {Dom : List Ev → Prop}, Decides Dom (dK w) (f (w.result layout)) (K w h4).D)
    {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hμ : (inst prog s).μBus ≠ 0)
    (hdepth : (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth =
      (inst prog s).μBus)
    (hab : abError (inst prog s) L₀ < 1) (he : roundError L₀ 4 ≤ εmax)
    (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax) (hlam : lambdaError L₀ + 0 ≤ εmax) :
    Decides Dom (busThenB4 σ prog s cl input layout dK)
      ((verifyBusBalance computedBytecodeValue layout).bind f)
      (Read.busThenSpec4 (colAt σ prog s) (aux σ (inst prog s)) cands
        (leanIsaWith_conditions prog s _) input layout hLk K hfin hcard hμ hdepth hab he hT
        hlam).D := by
  unfold Read.busThenSpec4 busThenB4
  exact decides_congr (decides_bind' (decides_ab4 σ prog s hcl input _ hfin hcard hab) fun ab ↦
    decides_dite (fun h ↦ decides_mono (decides_bind'
      (decides_congr (decides_gkr σ prog s hcl _ _ hfin hcard hμ he hT hlam)) fun r ↦
        decides_busTail4 σ prog s hcl input hLk hK ab.1 h ab.2 r))
      fun _ ↦ decides_mono decides_dead)

omit hcl in
theorem tableRelB_iff (j : ℕ) (x : SumcheckRound.Stmt (Data (inst prog s)) E j)
    (o : ∀ i, TheOracle (inst prog s) i) :
    tableRelB σ prog s j x o = true ↔
      ((x, o), ()) ∈
        SumcheckRound.rel (Read.tableFamily (colAt σ prog s) (auxStage σ (inst prog s))) j := by
  simp only [tableRelB, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

/-- **`Read.tableSumcheckSpec` at `σ`, decided.** -/
theorem decides_tableSumcheck (w : BusWit)
    (fid : TableFid (inst prog s) (leanIsaWith_conditions prog s _) input (verifierLayout prog s)
      refCol w) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ENNReal}
    (he : roundError L₀ 3 + T ≤ εmax) (hT : T ≤ εmax) (ξ : E) :
    Decides Dom (tableSumcheckB σ prog s cl input (verifierLayout prog s) w ξ)
      (Verifier.tableSumcheckClaims (verifierLayout prog s).tableLogHeights
        (w.result (verifierLayout prog s)).forms (cpsOf ξ) (fpsOf ξ)
        (w.result (verifierLayout prog s)).point
        (dot (fpsOf ξ) (w.result (verifierLayout prog s)).totals))
      (Read.tableSumcheckSpec (colAt σ prog s) (aux σ (inst prog s)) (auxStage σ (inst prog s))
        (auxAt σ (inst prog s)) cands (leanIsaWith_conditions prog s _) input
        (verifierLayout prog s) (stageLaws σ (inst prog s)) refCol w fid le_rfl hfin hcard he hT
        ξ).D := by
  unfold Read.tableSumcheckSpec tableSumcheckB
  refine decides_bind' (decides_wireSumcheck hcl _ (tableRelB_iff σ prog s) _ _ hfin hcard
    _ he _ _ _ _ _ _ _) fun r ↦ ?_
  obtain ⟨ch, claim⟩ := r
  refine decides_bind' (decides_mono (decides_tableTerms hT _ _ _ _ _ _ _ _ _ _ _
    (sumcheckPostB_iff hcl _ (tableRelB_iff σ prog s) _ _ _ _))) fun r ↦ ?_
  obtain ⟨final, claims⟩ := r
  exact decides_noEvents (noEvents_bind (noEvents_require _) fun _ ↦ noEvents_ret _)

/-- **`Read.tablePhaseSpec` at `σ`, decided.** -/
theorem decides_tablePhase (w : BusWit)
    (fid : TableFid (inst prog s) (leanIsaWith_conditions prog s _) input (verifierLayout prog s)
      refCol w) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ENNReal}
    (he : roundError L₀ 3 + T ≤ εmax) (hT : T ≤ εmax) :
    Decides Dom (tablePhaseB σ prog s cl input (verifierLayout prog s) w)
      (tablePhaseClaims (verifierLayout prog s) (w.result (verifierLayout prog s)))
      (Read.tablePhaseSpec (colAt σ prog s) (aux σ (inst prog s)) (auxStage σ (inst prog s))
        (auxAt σ (inst prog s)) cands (leanIsaWith_conditions prog s _) input
        (verifierLayout prog s) (stageLaws σ (inst prog s)) refCol w fid le_rfl hfin hcard he
        hT).D := by
  unfold Read.tablePhaseSpec tablePhaseB
  exact decides_bind' (decides_sampleE fun _ _ _ ↦ hdoomB_iff hcl (tableRelB_iff σ prog s 0) _ _)
    fun ξ ↦ decides_bind' (decides_tableSumcheck σ prog s hcl input w fid hfin hcard he hT ξ)
      fun _ ↦ decides_mono decides_ret

/-- **`busTableSpec σ`, decided.** -/
theorem decides_busTable {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hab : abError (inst prog s) L₀ < 1)
    (he4 : roundError L₀ 4 ≤ εmax) (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax)
    (hlam : lambdaError L₀ + 0 ≤ εmax) {T : ENNReal} (he3 : roundError L₀ 3 + T ≤ εmax)
    (hTf : T ≤ εmax)
    (hxi : xiError (inst prog s) L₀ + sumcheckLead
      (List.replicate ((verifierLayout prog s).tableLogHeights.foldl max 0) none) T ≤ εmax) :
    Decides Dom (busTableB σ prog s cl input)
      ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind
        (tablePhaseClaims (verifierLayout prog s)))
      (busTableSpec σ prog s input cands hfin hcard hab he4 hT hlam he3 hTf hxi).D := by
  unfold busTableSpec busTableB
  exact decides_busThen4 σ prog s hcl input _ hxi (fun w h4 ↦
    decides_dite (fun hw ↦ decides_tablePhase σ prog s hcl input w _ hfin hcard he3 hTf)
      fun _ ↦ decides_mono decides_dead) hfin hcard _ _ hab he4 hT hlam

end BusTable

/-! ## The stack's root -/

section Commit

variable (prog : LeanIsaProgram) (input : PublicInput) {cands : CandSource prog}

/-- **`CommitDoom σ`, decided**, from a listing source (`commitDoomB_iff`). -/
theorem commitDoomB_iff (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) (h : List Ev) :
    commitDoomB σ prog input cands (verifierLayout prog s, ρ) h = true ↔
      CommitDoom σ prog input thrOf (verifierLayout prog s, ρ) h := by
  have e := stackLog_verifierLayout prog s
  simp only [commitDoomB, sizesOf_verifierLayout, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨W, hW⟩, hq⟩
    refine ⟨s, W, rfl, hW, fun q hq' ↦ ?_⟩
    have H := hq (castColumn e.symm q) (by
      simp only [firstCandsWith, hW]
      rw [hc s ρ hw W, ← mem_candidates_castColumn e, castColumn_cast_symm]
      exact hq')
    rwa [toI, castColumn_cast_symm] at H
  · rintro ⟨s', W, hs, hW, hq⟩
    obtain rfl := verifierLayout_injective prog hs
    refine ⟨⟨W, hW⟩, fun q hq' ↦ hq _ ?_⟩
    simp only [firstCandsWith, hW] at hq'
    exact (mem_candidates_castColumn e ρ W q).2 ((hc s ρ hw W q).1 hq')

/-- **`CommitPost σ`, decided** (`commitPostB_iff`). -/
theorem commitPostB_iff (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) {h : List Ev} (hs : ShapedHist h) :
    commitPostB σ prog input cands (verifierLayout prog s, ρ) h = true ↔
      CommitPost σ prog input (verifierLayout prog s, ρ) () h := by
  simp only [commitPostB, Bool.and_eq_true, CommitPost, commitDoomB_iff σ prog input hc hw,
    stackShapeB_iff hw hs]

/-- **The stack's root at `σ`, decided** (`decides_commitSpec`). -/
theorem decides_commitSpec (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) {εmax T : ENNReal} (hT : T ≤ εmax)
    {Dom : List Ev → Prop} (hD : ∀ h₀, Dom h₀ → ShapedHist h₀) :
    Decides Dom (commitB σ prog input cands (verifierLayout prog s, ρ))
      (commitStack (verifierLayout prog s).stackLog ρ)
      (commitSpec (CommitPost σ prog input (verifierLayout prog s, ρ))
        (verifierLayout prog s).stackLog ρ hT).D := by
  refine decides_bind ?_ fun config ↦ ?_
  · cases Whir.ladder (verifierLayout prog s).stackLog ρ with
    | none => exact decides_fail
    | some c => exact decides_ret
  cases config with
  | nil => exact decides_fail
  | cons level rest =>
    refine decides_commitP fun h₀ word h0 hword ↦ ?_
    refine commitPostB_iff σ prog input hc hw ?_
    obtain ⟨h₁, l, h1, hl, -, rfl⟩ := h0
    refine (shapedHist_of_reach hl (hD h₁ h1)) |> fun H ↦ shapedHist_append.2 ⟨H, fun c hc ↦ ?_⟩
    simp only [commits, List.mem_singleton] at hc
    subst hc
    exact hword

end Commit

/-! ## The public input -/

section Pub

variable (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)

/-- **The Keccak predicate at `σ` reads the point's low `τ_KECCAK` coordinates.** -/
theorem auxAt_take (p : List E) (q : Column (leanIsaμ prog s)) :
    auxAt σ (inst prog s) (p.take (s.τ 5)) q ↔ auxAt σ (inst prog s) p q := by
  unfold auxAt
  refine forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_
  have hr' : r = keccakRegion prog s := (Option.some.inj hr).symm
  subst hr'
  have hl : (keccakRegion prog s).logSteps = s.τ 5 := rfl
  rw [List.take_take, hl, show min (min (s.τ 5) (inst prog s).τmax) (s.τ 5) =
    min (s.τ 5) (inst prog s).τmax by omega]

theorem claimsHoldB_iff (cs : List Verifier.ColumnClaim)
    (q : Column (verifierLayout prog s).stackLog) :
    claimsHoldB σ prog s cs q = true ↔ ClaimsHoldBy (WireHolds σ prog s) cs q := by
  simp only [claimsHoldB, List.all_eq_true, decide_eq_true_eq, ClaimsHoldBy]

theorem auxB_iff (pt : List E) (q : Column (verifierLayout prog s).stackLog) :
    auxB σ prog s (pt.take (s.τ 5)) q = true ↔ auxAt σ (inst prog s) pt (toI prog s q) := by
  unfold auxB
  rw [decide_eq_true_iff, auxAt_take]

variable {prog s ρ} {cs : List Ev → List (Column (verifierLayout prog s).stackLog)}
  {C : List Ev → Set (Column (verifierLayout prog s).stackLog)}

/-- **`PubPre σ`, decided** (`pubPreB_iff`). -/
theorem pubPreB_iff (hcs : ListsC cs C) (cl : List Verifier.ColumnClaim) (input : PublicInput)
    (pt : Vector E (leanIsaInstance prog s).τmax) (h : List Ev) :
    pubPreB σ prog s cs cl input (pt.toList.take (s.τ 5)) h = true ↔
      PubPre σ prog s C cl input pt h := by
  simp only [pubPreB, PubPre, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨fun H q hq ↦ ?_, fun H q hq ↦ ?_⟩
  · have := H q ((hcs h q).2 hq)
    rintro ⟨h1, h2, h3⟩
    rcases this with (h | h) | h
    · exact (Bool.eq_false_iff.1 h) ((claimsHoldB_iff σ prog s cl q).2 h1)
    · exact h h2
    · exact (Bool.eq_false_iff.1 h) ((auxB_iff σ prog s _ q).2 h3)
  · have := H q ((hcs h q).1 hq)
    by_cases h1 : ClaimsHoldBy (WireHolds σ prog s) cl q
    · by_cases h2 : (leanIsaInstance prog s).PublicLinesHold input (toI prog s q)
      · exact .inr (Bool.eq_false_iff.2 fun h3 ↦ this ⟨h1, h2, (auxB_iff σ prog s _ q).1 h3⟩)
      · exact .inl (.inr h2)
    · exact .inl (.inl (Bool.eq_false_iff.2 fun h ↦ h1 ((claimsHoldB_iff σ prog s cl q).1 h)))

/-- **`PubPost σ`, decided** (`pubPostB_iff`). -/
theorem pubPostB_iff (hcs : ListsC cs C) (cl pc : List Verifier.ColumnClaim)
    (pt : Vector E (leanIsaInstance prog s).τmax) (h : List Ev) :
    pubPostB σ prog s cs cl pc (pt.toList.take (s.τ 5)) h = true ↔
      PubPost σ prog s C cl pt pc h := by
  simp only [pubPostB, PubPost, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨fun H q hq ↦ ?_, fun H q hq ↦ ?_⟩
  · have := H q ((hcs h q).2 hq)
    rintro ⟨h1, h3⟩
    rcases this with h | h
    · exact (Bool.eq_false_iff.1 h) ((claimsHoldB_iff σ prog s _ q).2 h1)
    · exact (Bool.eq_false_iff.1 h) ((auxB_iff σ prog s _ q).2 h3)
  · have := H q ((hcs h q).1 hq)
    by_cases h1 : ClaimsHoldBy (WireHolds σ prog s) (cl ++ pc) q
    · exact .inr (Bool.eq_false_iff.2 fun h3 ↦ this ⟨h1, (auxB_iff σ prog s _ q).1 h3⟩)
    · exact .inl (Bool.eq_false_iff.2 fun h ↦ h1 ((claimsHoldB_iff σ prog s _ q).1 h))

/-- **`pubPhaseSpec σ`, decided** (`decides_pubPhase`). -/
theorem decides_pubPhase (hcs : ListsC cs C) (input : PublicInput)
    (cl : List Verifier.ColumnClaim) (pt : Vector E (leanIsaInstance prog s).τmax)
    (hstable : CandsStable (verifierLayout prog s) C) {L₀ : ℕ}
    (hcard : ∀ h, (C h).ncard ≤ L₀) {εmax T : ENNReal} :
    Decides Dom (pubPhaseB σ prog s cs input cl (pt.toList.take (s.τ 5)))
      (Verifier.publicInputPhase (verifierLayout prog s) (publicInputDigest input))
      (pubPhaseSpec σ prog s C cl input pt hstable hcard (εmax := εmax) (T := T)).D := by
  unfold pubPhaseSpec pubPhaseB
  exact decides_congr (decides_bind' (decides_sampleE fun h₀ r _ ↦ pubPostB_iff σ hcs _ _ pt _)
    fun _ ↦ decides_ret)

end Pub

/-! ## The Keccak reduction -/

section Reduction

variable {β : Type} [Finite β] {cl : List Ev → List β} {C : List Ev → Set β}
  (hcl : ListsC cl C) {r : β → Bool} {R : β → Prop} (hr : ∀ q, r q = true ↔ R q)
  (qk : β → ℕ → K) (P : ℕ) {L₀ : ℕ} {T : ENNReal}

include hcl hr

/-- **`gkrSpec σ`, decided** (`decides_gkrK`): from the first product read on, by leanVM's
computed doom of `midSpec`. -/
theorem decides_gkrK (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {inst output : List E}
    (hi : inst.length = P + 4) (ho : output.length = 25) (hT : T ≤ εmax)
    (h46 : (L₀ : ENNReal) * errE 46 ≤ εmax) :
    Decides Dom (gkrKB σ cl r qk P inst output) (verifyKeccak (P + 4) inst output)
      (gkrSpec σ hst hcard R qk P hi ho hT h46).D := by
  unfold gkrSpec gkrKB
  refine decides_gcongr (decides_gcongr (decides_gbind (decides_gmono (decides_toGroup
    (decides_doomSampleN hcl hst hcard (fun acc q ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hr]) _ _ 1 []))) fun segment ↦ ?_))
  refine decides_gdite (fun hs ↦ ?_) fun _ ↦ decides_toGroup (decides_mono decides_dead)
  refine decides_gbind (decides_gmono (decides_toGroup (decides_doomSampleN hcl hst hcard
    (fun acc q ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq, hr]) _ _ 5 [])))
    fun lanesPt ↦ ?_
  refine decides_gdite (fun hl ↦ ?_) fun _ ↦ decides_toGroup (decides_mono decides_dead)
  exact decides_gbind (decides_toGroup (decides_readE fun _ c _ ↦ doomedB_iff hcl (fun q ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, claimTrueB_iff, hr, AliveC]) _))
    fun committed ↦ decides_ofMove (decides_midK hcl hr qk P hst hcard output hi hs hl committed
      hT h46)

end Reduction

section Keccak

variable {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ}
  {cs : List Ev → List (Column (verifierLayout prog s).stackLog)}
  {C : List Ev → Set (Column (verifierLayout prog s).stackLog)}

/-- **`keccakPhaseSpec σ`, decided** (`decides_keccakPhase`). -/
theorem decides_keccakPhase (hcs : ListsC cs C) (hst : Stable C) {L₀ : ℕ}
    (hcard : ∀ h, (C h).ncard ≤ L₀) {T : ENNReal} (hT : T ≤ εmax)
    (h46 : (L₀ : ENNReal) * KeccakGkr.errE 46 ≤ εmax) (claims : List ColumnClaim) :
    Decides Dom (keccakPhaseKB σ prog s cs claims)
      (keccakPhaseClaims (verifierLayout prog s) claims)
      (keccakPhaseSpec σ prog s C hst hcard hT h46 claims).D := by
  have := finite_column (verifierLayout prog s).stackLog
  unfold keccakPhaseSpec keccakPhaseKB
  refine decides_gcongr (decides_gbind (decides_toGroup decides_require) fun _ ↦ ?_)
  refine decides_gdite (fun _ ↦ ?_) fun _ ↦ decides_toGroup (decides_mono decides_dead)
  refine decides_gdite (fun _ ↦ ?_) fun _ ↦ decides_toGroup (decides_mono decides_dead)
  exact decides_gcongr (decides_gbind (decides_gretInv (decides_gmono (decides_gkrK σ hcs
    (fun _ ↦ decide_eq_true_iff) _ _ hst hcard _ _ hT h46))) fun _ ↦
      decides_toGroup (decides_mono decides_ret))

/-- **`keccakPart σ`, decided**, from partly shaped histories, over a list source holding `Cs`,
given a decided stacked opening (`decides_keccakPart`). -/
theorem decides_keccakPart (hD : ∀ h, Dom h → ShapedHist h) (hcs : ListsC cs (Cs prog s ρ))
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dS : Sizes → ℕ → List ColumnClaim → E × (List E → E) → List Ev → List Ev → Bool}
    (hS : StackedDecides prog dS) (cl : List ColumnClaim) (hcl : cl.length ≤ 549) :
    Decides Dom (keccakPartB σ prog s ρ cs (dS s ρ) cl)
      (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
      (keccakPart σ prog hw hlb cl hcl).D := by
  unfold keccakPart keccakPartB
  refine decides_gbind (decides_gframe (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd))
    (decides_gretInv (decides_keccakPhase σ hcs _ _ _ _ cl))) fun r ↦ ?_
  exact decides_gdite (fun _ ↦ decides_toGroup (decides_mono (decides_ringPart
    (fun _ hd ↦ RetDom.shapedHist hD hd) hcs hw hS _ _ _)))
    fun _ ↦ decides_toGroup (decides_mono decides_dead)

end Keccak

/-! ## The public input and the Keccak reduction after it -/

section PubPart

variable {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ}
  {cs : List Ev → List (Column (verifierLayout prog s).stackLog)}

open Classical in
/-- **`pubPartAt σ`, decided** (`decides_pubPartAt`). -/
theorem decides_pubPartAt (hD : ∀ h, Dom h → ShapedHist h) (hcs : ListsC cs (Cs prog s ρ))
    (input : PublicInput) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (pt : Vector E (leanIsaInstance prog s).τmax)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ (cl' : List Verifier.ColumnClaim) (hcl' : cl'.length ≤ 549) {Dom' : List Ev → Prop},
      (∀ h, Dom' h → ShapedHist h) →
        Decides Dom' (dK cl') (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl')
          (keccakPart σ prog hw hlb cl' hcl').D) :
    Decides Dom (pubPartB σ prog s ρ cs input cl (pt.toList.take (s.τ 5)) dK)
      (Doom.pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (pubPartAt σ prog input hw hlb cl hcl pt).D := by
  unfold pubPartAt pubPartB
  refine decides_gdite_of (outLanesB_iff cl pt.toList) (fun _ ↦ ?_)
    fun _ ↦ decides_toGroup (decides_mono decides_dead)
  refine decides_gmono (decides_gbind (decides_gmono (decides_gframe
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_gretInv (decides_toGroup
      (decides_pubPhase σ hcs input cl pt _ _))))) fun pc ↦ ?_)
  exact decides_gdite (fun _ ↦ decides_gmono (hK _ _ fun _ hd ↦ RetDom.shapedHist hD hd))
    fun _ ↦ decides_toGroup (decides_mono decides_dead)

open Classical in
/-- **The public input after the table sumcheck at `σ`** (`GroupSpec.exPre` over `pubPartAt σ`),
decided at the point read off the claims (`decides_exPrePub`). -/
theorem decides_exPrePub (hD : ∀ h, Dom h → ShapedHist h) (hcs : ListsC cs (Cs prog s ρ))
    (input : PublicInput) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 545) (h1 : OnePoint113 cl)
    {dK : List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : ∀ (cl' : List Verifier.ColumnClaim) (hcl' : cl'.length ≤ 549) {Dom' : List Ev → Prop},
      (∀ h, Dom' h → ShapedHist h) →
        Decides Dom' (dK cl') (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl')
          (keccakPart σ prog hw hlb cl' hcl').D) :
    Decides Dom (restPubB σ prog s ρ cs input cl dK)
      (Doom.pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (GroupSpec.exPre fun pt ↦ pubPartAt σ prog input hw hlb cl hcl pt).D := by
  intro h₀ l hd hl hne
  have hpre : ∀ pt : Vector E (leanIsaInstance prog s).τmax,
      pubGuardB σ prog s ρ cs input cl (pt.toList.take (s.τ 5)) h₀ = true ↔
      ((OutLanesAt s cl pt.toList ∧ PubPre σ prog s (Cs prog s ρ) cl input pt h₀) ∧
        StackShape (verifierLayout prog s).stackLog ρ h₀) := fun pt ↦ by
    simp only [pubGuardB, Bool.and_eq_true, outLanesB_iff, pubPreB_iff σ hcs,
      stackShapeB_iff hw (hD h₀ hd)]
  unfold GroupSpec.exPre
  dsimp only
  split
  · next hex =>
    have hpt := hex.choose_spec
    have hp := pubPointOf_eq h1 hpt.1.1
    simp only [restPubB, hp, vecOf_take_take]
    rw [Bool.and_eq_true]
    have hd' := decides_pubPartAt σ hD hcs input hw hlb cl hcl hex.choose hK h₀ l hd hl hne
    exact ⟨fun h ↦ hd'.1 h.2, fun h ↦ ⟨(hpre _).2 hpt, hd'.2 h⟩⟩
  · next hex =>
    simp only [iff_false, Bool.not_eq_true]
    unfold restPubB
    rcases pubPointOf cl with _ | p₀
    · rfl
    · show (_ && _) = false
      rw [Bool.and_eq_false_iff]
      exact .inl (Bool.eq_false_iff.2 fun h ↦ hex ⟨vecOf _ p₀, (hpre _).1 h⟩)

end PubPart

/-! ## The whole verifier -/

section Cert

variable (prog : LeanIsaProgram) (input : PublicInput)

/-- `dK s ρ` decides the Keccak reduction at `σ` and what follows it (`keccakPart σ`) after any
claims, from partly shaped histories, at admissible sizes (`KeccakDecides`). -/
def KeccakDecides (dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool) :
    Prop :=
  ∀ (s : Sizes) (ρ : ℕ) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s)) (cl : List Verifier.ColumnClaim)
    (hcl : cl.length ≤ 549) {Dom : List Ev → Prop}, (∀ h, Dom h → ShapedHist h) →
      Decides Dom (dK s ρ cl) (Doom.keccakProg (prog := prog) (s := s) (ρ := ρ) cl)
        (keccakPart σ prog hw hlb cl hcl).D

variable {prog input} {cands : CandSource prog}

/-- **`restSpec σ`, decided** (`decides_restSpec`). -/
theorem decides_restSpec (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hD : ∀ h, Dom h → ShapedHist h) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides σ prog dK) :
    Decides Dom (restB σ prog input cands s ρ (dK s ρ))
      ((verifyBusBalance computedBytecodeValue (verifierLayout prog s)).bind fun bus ↦
        (tablePhaseClaims (verifierLayout prog s) bus).bind fun cl ↦
        Doom.pubProg (prog := prog) (s := s) (ρ := ρ) input cl)
      (restSpec σ prog input hw hlb).D := by
  unfold restSpec restB
  refine decides_gcongr (decides_gbind (decides_gmono (decides_gframe
    (fun h₀ hd ↦ stackShapeB_iff hw (hD h₀ hd)) (decides_gretInv (decides_toGroup
      (decides_busTable σ prog s (listsCands_candsOf hc hw) input _ _ _ _ _ _ _ _ _)))))
    fun cl ↦ ?_)
  refine decides_gdite (fun hcl ↦ decides_gmono ?_) fun _ ↦
    decides_toGroup (decides_mono decides_dead)
  intro h₀ l hd
  exact decides_exPrePub σ (fun _ hd' ↦ RetDom.shapedHist hD hd') (listsC_firstCandsWith hc hw)
    input hw hlb cl hcl (onePoint113_of_retDom hd) (hK s ρ hw hlb) h₀ l hd

/-- **`realSpec σ`, decided** (`decides_realSpec`). -/
theorem decides_realSpec (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hD : ∀ h, Dom h → ShapedHist h) (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ)
    (hlb : LayoutBounds (verifierLayout prog s))
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides σ prog dK) :
    Decides Dom (realB σ prog input cands s ρ (dK s ρ))
      (veBody (publicInputDigest input) (verifierLayout prog s) ρ)
      (realSpec σ prog input hw hlb).D := by
  unfold realSpec realB
  exact decides_gbind (decides_toGroup (decides_commitSpec σ prog input hc hw _ hD)) fun _ ↦
    decides_restSpec σ hc (fun _ hd ↦ RetDom.shapedHist hD hd) hw hlb hK

/-- **`bodySpec σ`, decided** on the announced values (`decides_bodySpec`). -/
theorem decides_bodySpec (hc : ListsStacks prog cands) (hD : ∀ h, Dom h → ShapedHist h)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides σ prog dK) (a : Verifier.Layout × ℕ) :
    Decides (RetDom Dom (readAnnouncedSizes (bytecodeWords prog)) a)
      (match sizesOf a.1 with
        | some s => realB σ prog input cands s a.2 (dK s a.2)
        | none => fun _ _ ↦ false)
      (veBody (publicInputDigest input) a.1 a.2) (bodySpec σ prog input a).D := by
  intro h₀ l hd hl hne
  obtain ⟨_, l₀, _, _, ha, _⟩ := id hd
  have hex := good_of_readSizes prog ha
  unfold bodySpec
  split
  · next hex' =>
    rw [sizesOf_good hex'.choose_spec, GroupSpec.congr_D]
    exact decides_realSpec σ hc (fun _ hd' ↦ RetDom.shapedHist hD hd') _ _ hK h₀ l hd
      (by rw [hex'.choose_spec.1] at hl; exact hl) hne
  · next hn => exact absurd hex hn

/-- **`leanVmSpec σ`, decided** from the empty history (`decides_leanVmSpec`). -/
theorem decides_leanVmSpec (hc : ListsStacks prog cands)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides σ prog dK) :
    Decides (fun h ↦ h = []) (leanVmB σ prog input cands dK)
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (leanVmSpec σ prog input).D := by
  have hD : ∀ h : List Ev, h = [] → ShapedHist h := by
    rintro h rfl c hc
    simp [commits] at hc
  unfold leanVmSpec leanVmB
  refine decides_gcongr (decides_gbind ?_ fun _ ↦ decides_toGroup (decides_mono decides_ret))
  unfold veSpec readSizesSpec
  refine decides_gbind (decides_toGroup decides_dead) fun a ↦ ?_
  obtain ⟨layout, ρ⟩ := a
  show Decides _ _ (veBody (publicInputDigest input) layout ρ) _
  exact decides_bodySpec σ (input := input) hc hD hK (layout, ρ)

/-! ## The empty history -/

theorem gbindD_nil {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {Q : β → List Ev → Prop}
    {εmax Lp Lf T : ENNReal} (S : GroupSpec p Pre Post εmax Lp Lf)
    (F : ∀ a, GroupSpec (f a) (Post a) Q εmax Lf T) (h₀ : List Ev) :
    (S.bind' F).D h₀ [] ↔ S.D h₀ [] := by
  rw [GroupSpec.bind'_D]
  rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
  · exact GroupSpec.bindD_none hs
  · rw [GroupSpec.bindD_some hs]
    obtain ⟨he, ha⟩ := VerifierProgram.retSplit_eq_some_iff.1 hs
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
    exact ⟨fun h ↦ h.1 rfl, fun h ↦ ⟨fun _ ↦ h, (F a).start_D _ (S.post .nil ha h)⟩⟩

theorem leanVmSpec_D_nil : ¬ (leanVmSpec σ prog input).D [] [] := by
  unfold leanVmSpec
  rw [GroupSpec.congr_D]
  intro h
  have h1 := (gbindD_nil (veSpec σ prog input) _ []).1 h
  unfold veSpec at h1
  have h2 := (gbindD_nil _ _ []).1 h1
  unfold readSizesSpec at h2
  exact h2

theorem doomFrom_nil {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool} :
    doomFrom σ prog input cands dK [] = false := by
  rw [doomFrom, leanVmB, Doom.bindB_nil, Doom.bindB_nil]

/-- **The doom at `σ`, decided on every run.** -/
theorem doomFrom_iff (hc : ListsStacks prog cands)
    {dK : Sizes → ℕ → List Verifier.ColumnClaim → List Ev → List Ev → Bool}
    (hK : KeccakDecides σ prog dK) {h : List Ev}
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable h) :
    doomFrom σ prog input cands dK h = true ↔ (leanVmSpec σ prog input).D [] h := by
  by_cases hne : h = []
  · subst hne
    rw [doomFrom_nil]
    exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h (leanVmSpec_D_nil σ)⟩
  · exact decides_leanVmSpec σ hc hK [] h rfl (VerifierProgram.reach_nil_iff.2 hr) hne

/-- **The executable doom at `σ` decides the doom of `leanVmSpec σ`** on every reachable
history. -/
theorem doomAt_iff {h : List Ev}
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable h) :
    doomAt σ prog input h = true ↔ (leanVmSpec σ prog input).D [] h :=
  doomFrom_iff σ (listsStacks_stackCands prog)
    (fun _ _ hw hlb cl hcl _ hD ↦ decides_keccakPart σ hD
      (listsC_firstCandsWith (listsStacks_stackCands prog) hw) hw hlb
      (stackedDecides (listsStacks_stackCands prog)) cl hcl) hr

end Cert

end
end Recursion.Seg
