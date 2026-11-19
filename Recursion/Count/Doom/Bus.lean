/-
  Recursion.Count.Doom.Bus

  The counted bus phase and table sumcheck compute their doom.
-/

module

public import RecursionStatement.Count.Doom.Bus
public import Recursion.Count.Doom.Rules
public import Recursion.Count.Rel.Table
public import Recursion.Count.Rel.LeanIsa

/-!
# The counted bus phase's values

Each counted definition of `RecursionStatement/Count/Doom/Bus.lean` computes the doom of the same
name at its parts' values (`readNB_val₂`, …, `busTableB_val₂`), its counted relations deciding
the relations (`Recursion/Count/Rel/Bus.lean`, `Recursion/Count/Rel/Table.lean`) on a reader of
the candidate's stack.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.LeanIsa CompPoly Recursion.Doom
open Recursion.Counted

@[expose] public section

theorem readNB_val₂ (P : List Ev → Counted Bool) :
    ∀ n, val₂ (Steps.readNB P n) = Doom.readNB (fun h ↦ (P h).val) n
  | 0 => noneB_val₂
  | n + 1 => by
    simp only [Steps.readNB, Doom.readNB, bindB_val₂, readB_val₂, noneB_val₂, readNB_val₂ P n]

section Sumcheck

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type} (d : ℕ)
  {rel : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Counted Bool}
  {rel' : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Bool}
  (hrel : ∀ j s o, (rel j s o).val = rel' j s o)

include hrel

theorem wireRoundPolyB_val₂ (j : ℕ) (s : SumcheckRound.Stmt X E j) (eq : Option E) :
    val₂ (Steps.wireRoundPolyB cl d rel j s eq) =
      Doom.wireRoundPolyB (fun W ↦ (cl W).val) d rel' j s eq := by
  cases eq <;> simp only [Steps.wireRoundPolyB, Doom.wireRoundPolyB, bindB_val₂, readB_val₂,
    noneB_val₂, readNB_val₂, hdoomB_val cl (hrel j)]

theorem roundChallengeB_val₂ (j : ℕ) (s : SumcheckRound.Stmt X E j) (msg : List E) :
    val₂ (Steps.roundChallengeB cl rel j s msg) =
      Doom.roundChallengeB (fun W ↦ (cl W).val) rel' j s msg := by
  simp only [Steps.roundChallengeB, Doom.roundChallengeB, sampleB_val₂, hdoomB_val cl (hrel _)]

theorem sumcheckPostB_val (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E)
    (h : List Ev) : (Steps.sumcheckPostB cl rel x m cv r h).val =
      Doom.sumcheckPostB (fun W ↦ (cl W).val) rel' x m cv r h := by
  simp only [Steps.sumcheckPostB, Doom.sumcheckPostB, andThen_val, hdoomB_val cl (hrel m)]

theorem wireSumcheckB_val₂ (x : X) (m : ℕ) :
    ∀ (eqs : List (Option E)) (j : ℕ) (cv : Vector E j) (claim : E),
      val₂ (Steps.wireSumcheckB cl d rel x m eqs j cv claim) =
        Doom.wireSumcheckB (fun W ↦ (cl W).val) d rel' x m eqs j cv claim
  | [], _, _, _ => noneB_val₂
  | eq :: eqs, j, cv, claim => by
    simp only [Steps.wireSumcheckB, Doom.wireSumcheckB, bindB_val₂, wireRoundPolyB_val₂ cl d hrel,
      roundChallengeB_val₂ cl hrel, noneB_val₂, wireSumcheckB_val₂ x m eqs]

end Sumcheck

section Gkr

variable {I : M3Instance} (cl : Word → Counted (List (∀ i, TheOracle I i))) {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

section Track

variable {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m)
  {fr : (j : ℕ) → SumcheckRound.Stmt (Gkr.LayerX X E 3 m) E j → (∀ i, TheOracle I i) →
    Counted Bool}
  {cr : (i : ℕ) → Gkr.InterpStmt X E 3 m ρ i → (∀ i, TheOracle I i) → Counted Bool}

theorem interpB_val₂ [∀ x o χ i u, Decidable (T.invU x o χ i u)]
    (hc : ∀ i p o, (cr i p o).val = memB (Gkr.childRelT 3 μ leaves riders ρ m T i) p o)
    (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ))) :
    ∀ (n i : ℕ) (pre : Vector E i), val₂ (Steps.interpB cl cr base n i pre) =
      Doom.interpB (fun W ↦ (cl W).val) leaves riders T base n i pre
  | 0, _, _ => noneB_val₂
  | n + 1, i, pre => by
    simp only [Steps.interpB, Doom.interpB, bindB_val₂, sampleB_val₂, hdoomB_val cl (hc _),
      noneB_val₂, interpB_val₂ hc base n]

variable [∀ x o j v, Decidable (T.inv x o j v)] [∀ x o χ i u, Decidable (T.invU x o χ i u)]
  (data : X)

theorem stepB_val₂
    (hf : ∀ j s o, (fr j s o).val =
      memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j) s o)
    (hc : ∀ i p o, (cr i p o).val = memB (Gkr.childRelT 3 μ leaves riders ρ m T i) p o)
    (s : GkrState) :
    val₂ (Steps.stepB cl fr cr data s) =
      Doom.stepB (fun W ↦ (cl W).val) leaves riders T data s := by
  simp only [Steps.stepB, Doom.stepB, iteD_val₂, bindB_val₂, sampleB_val₂, hdoomB_val cl (hf _),
    wireSumcheckB_val₂ cl _ hf, readNB_val₂, sumcheckPostB_val cl hf, andThen_val, noneB_val₂,
    interpB_val₂ cl leaves riders T hc]

end Track

variable {famR : (n m j : ℕ) → SumcheckRound.Stmt (Gkr.LayerX X E 3 m) E j →
    (∀ i, TheOracle I i) → Counted Bool}
  {childR : (n m i : ℕ) → Gkr.InterpStmt X E 3 m (ρOf n) i → (∀ i, TheOracle I i) → Counted Bool}
  (hF : ∀ n m (h : m + n = μ) j s o, (famR n m j s o).val = memB (SumcheckRound.rel
    (Gkr.familyT 3 μ leaves riders (ρOf n) m (trackOf riders n m h)) j) s o)
  (hC : ∀ n m (h : m + n = μ) i p o, (childR n m i p o).val =
    memB (Gkr.childRelT 3 μ leaves riders (ρOf n) m (trackOf riders n m h) i) p o)
  (data : X)

include hF hC

theorem walkStepB_val₂ (n m : ℕ) (h : m + n = μ) (s : GkrState) :
    val₂ (Steps.walkStepB cl famR childR data n m s) =
      Doom.walkStepB (fun W ↦ (cl W).val) leaves riders data n m h s :=
  stepB_val₂ cl leaves riders _ data (hF n m h) (hC n m h) s

theorem gkrLayersB_val₂ : ∀ (n m : ℕ) (h : m + n = μ) (s : GkrState),
    val₂ (Steps.gkrLayersB cl famR childR data n m s) =
      Doom.gkrLayersB (fun W ↦ (cl W).val) leaves riders data n m h s
  | 0, _, _, _ => noneB_val₂
  | 1, m, h, s => by
    simp only [Steps.gkrLayersB, Doom.gkrLayersB, bindB_val₂,
      walkStepB_val₂ cl leaves riders hF hC data 1 m h]
    rfl
  | n + 2, m, h, s => by
    simp only [Steps.gkrLayersB, Doom.gkrLayersB]
    split
    · simp only [bindB_val₂, walkStepB_val₂ cl leaves riders hF hC data (n + 2) m h,
        gkrLayersB_val₂ (n + 1) (m + 1) (by omega)]
    · simp only [bindB_val₂, walkStepB_val₂ cl leaves riders hF hC data (n + 2) m h,
        gkrLayersB_val₂ n (m + 2) (by omega)]

end Gkr

section Rels

variable (I : M3Instance) {rd : (∀ i, TheOracle I i) → Counted (CellReader I)}
  (hrd : ∀ o, ReadsAs I (rd o).val (theStack o))

include hrd

theorem afterR_val (x : Bus.Data I) (o : ∀ i, TheOracle I i) :
    (afterR I rd x o).val = memB (Bus.afterChallenge I) x o := by
  simp only [afterR, bind_val]
  exact afterChallengeC_val (hrd o) x rfl

theorem relInR_val (x : Bus.Data I × (Fin 3 → E)) (o : ∀ i, TheOracle I i) :
    (relInR I rd x o).val = memB (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)) x o := by
  simp only [relInR, bind_val]
  exact relInC_val (hrd o) x rfl

theorem relOutR_val (x : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus) (o : ∀ i, TheOracle I i) :
    (relOutR I rd x o).val = memB (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)) x o := by
  simp only [relOutR, bind_val]
  exact relOutC_val (hrd o) x rfl

theorem famR_val (n m : ℕ) (h : m + n = I.μBus) (j : ℕ)
    (x : SumcheckRound.Stmt (Gkr.LayerX (Bus.Data I) E 3 m) E j) (o : ∀ i, TheOracle I i) :
    (famR I rd n m j x o).val = memB (SumcheckRound.rel (Gkr.familyT 3 I.μBus (Bus.leaves I)
      (Bus.riders I) (ρOf n) m (trackOf (Bus.riders I) n m h)) j) x o := by
  simp only [famR, bind_val]
  exact famRelC_val (fun x ↦ leavesC_val (hrd o) x rfl) (fun x ↦ ridersC_val (hrd o) x rfl) n m h j x

theorem childR_val (n m : ℕ) (h : m + n = I.μBus) (i : ℕ)
    (x : Gkr.InterpStmt (Bus.Data I) E 3 m (ρOf n) i) (o : ∀ i, TheOracle I i) :
    (childR I rd n m i x o).val = memB (Gkr.childRelT 3 I.μBus (Bus.leaves I) (Bus.riders I)
      (ρOf n) m (trackOf (Bus.riders I) n m h) i) x o := by
  simp only [childR, bind_val]
  exact childRelC_val (fun x ↦ leavesC_val (hrd o) x rfl) (fun x ↦ ridersC_val (hrd o) x rfl) n m h
    i x

theorem seamR_val (x : I.Stmt × BusOut I) (o : ∀ i, TheOracle I i) :
    (seamR I rd x o).val = memB (Seam.bus I) x o := by
  simp only [seamR, bind_val]
  exact seamBusC_val (hrd o) x rfl

theorem tableR_val (j : ℕ) (x : SumcheckRound.Stmt (TableSumcheck.Data I) E j)
    (o : ∀ i, TheOracle I i) : (tableR I rd j x o).val = tableRelB I j x o := by
  simp only [tableR, bind_val]
  exact tableRelC_val (hrd o) j x rfl

end Rels

section Phase

variable (I : M3Instance) (hI : Bus.Conditions I) (cl : Word → Counted (List (∀ i, TheOracle I i)))
  {rd : (∀ i, TheOracle I i) → Counted (CellReader I)} (hrd : ∀ o, ReadsAs I (rd o).val (theStack o))
  (input : I.Stmt) (layout : Verifier.Layout)

include hrd

theorem abB_val₂ : val₂ (Steps.abB I cl rd input) = Doom.abB I (fun W ↦ (cl W).val) input := by
  simp only [Steps.abB, Doom.abB, noMoveB_val₂, hdoomB_val cl (afterR_val I hrd)]

theorem abB4_val₂ : val₂ (Steps.abB4 I cl rd input) = Doom.abB4 I (fun W ↦ (cl W).val) input := by
  simp only [Steps.abB4, Doom.abB4, bindB_val₂, abB_val₂ I cl hrd, noneB_val₂]

theorem gkrB_val₂ (data : Bus.Data I) :
    val₂ (Steps.gkrB I cl rd data) = Doom.gkrB I (fun W ↦ (cl W).val) data := by
  simp only [Steps.gkrB, Doom.gkrB, bindB_val₂, readB_val₂, hdoomB_val cl (afterR_val I hrd),
    hdoomB_val cl (relInR_val I hrd), orC_val, step_val, iteE_val₂, noneB_val₂,
    gkrLayersB_val₂ cl (Bus.leaves I) (Bus.riders I) (famR_val I hrd) (childR_val I hrd) data
      I.μBus 0 (by simp)]
  rfl

theorem busAtB_val (w : BusWit) (h : List Ev) :
    (Steps.busAtB I hI cl rd input w h).val = Doom.busAtB I hI (fun W ↦ (cl W).val) input w h := by
  simp only [Steps.busAtB, Doom.busAtB, andThen_val, hdoomB_val cl (seamR_val I hrd)]

theorem busTailB4_val₂ (dK : BusWit → List Ev → List Ev → Counted Bool) (alphas : List E)
    (beta : E) (x : E × List E × List E) :
    val₂ (Steps.busTailB4 I hI cl rd input dK alphas beta x) =
      Doom.busTailB4 I hI (fun W ↦ (cl W).val) input (fun w ↦ val₂ (dK w)) alphas beta x := by
  obtain ⟨countRoot, point, values⟩ := x
  simp only [Steps.busTailB4, Doom.busTailB4, bindB_val₂, noneB_val₂, readNB_val₂, readB_val₂,
    andThen_val, hdoomB_val cl (relOutR_val I hrd), busAtB_val I hI cl hrd]

theorem busThenB4_val₂ (dK : BusWit → List Ev → List Ev → Counted Bool) :
    val₂ (Steps.busThenB4 I hI cl rd input layout dK) =
      Doom.busThenB4 I hI (fun W ↦ (cl W).val) input layout (fun w ↦ val₂ (dK w)) := by
  simp only [Steps.busThenB4, Doom.busThenB4, bindB_val₂, abB4_val₂ I cl hrd, iteD_val₂,
    gkrB_val₂ I cl hrd, busTailB4_val₂ I hI cl hrd]

omit hrd in
theorem tableTermsB_val₂ : ∀ (P : List Ev → Counted Bool) (rows : List (Table × ℕ × List Form × E)),
    val₂ (Steps.tableTermsB P rows) = Doom.tableTermsB (fun h ↦ (P h).val) rows
  | _, [] => noneB_val₂
  | P, (table, _, _, _) :: rest => by
    simp only [Steps.tableTermsB, Doom.tableTermsB, bindB_val₂, readNB_val₂]
    congr 1
    funext evaluations
    rw [tableTermsB_val₂ _ rest]
    simp only [andThen_val]

theorem tableSumcheckB_val₂ (w : BusWit) (ξ : E) :
    val₂ (Steps.tableSumcheckB I hI cl rd input layout w ξ) =
      Doom.tableSumcheckB I hI (fun W ↦ (cl W).val) input layout w ξ := by
  simp only [Steps.tableSumcheckB, Doom.tableSumcheckB, bindB_val₂,
    wireSumcheckB_val₂ cl _ (tableR_val I hrd), tableTermsB_val₂, sumcheckPostB_val cl
      (tableR_val I hrd), noneB_val₂]

theorem tablePhaseB_val₂ (w : BusWit) :
    val₂ (Steps.tablePhaseB I hI cl rd input layout w) =
      Doom.tablePhaseB I hI (fun W ↦ (cl W).val) input layout w := by
  simp only [Steps.tablePhaseB, Doom.tablePhaseB, bindB_val₂, sampleB_val₂,
    hdoomB_val cl (tableR_val I hrd 0), tableSumcheckB_val₂ I hI cl hrd, noneB_val₂]

end Phase

theorem leanIsaRd_readsAs (prog : LeanIsaProgram) (s : Sizes)
    (fl : Option (KeccakRegion (shape prog s))) (o : ∀ i, TheOracle (leanIsaWith prog s fl) i) :
    ReadsAs (leanIsaWith prog s fl) (leanIsaRd prog s fl o).val (theStack o) :=
  leanIsaCellC_readsAs prog s (theStack o)

theorem busTableB_val₂ (prog : LeanIsaProgram) (s : Sizes)
    (fl : Option (KeccakRegion (shape prog s)))
    (cl : Word → Counted (List (∀ i, TheOracle (leanIsaWith prog s fl) i))) (input : PublicInput) :
    val₂ (Steps.busTableB prog s fl cl input) =
      Doom.busTableB prog s fl (fun W ↦ (cl W).val) input := by
  simp only [Steps.busTableB, Doom.busTableB,
    busThenB4_val₂ _ _ cl (leanIsaRd_readsAs prog s fl), iteD_val₂,
    tablePhaseB_val₂ _ _ cl (leanIsaRd_readsAs prog s fl)]

end
end Recursion.Steps
