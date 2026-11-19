/-
  Recursion.Seg.BusSpec

  leanVM's specification of the bus phase with the candidates' columns read by a column reader.
-/

module

public import Recursion.Seg.BusSecurity
public import LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsa

/-!
# The bus phase on a column reader

leanVM's specifications of the bus phase (`LeanVM.Protocol.EndToEnd.Front.BusPhase`,
`TableFidLeanIsa`) at the relations of `Recursion.Seg.BusSecurity`: an instance `I`, the columns of
a candidate read by `rd`, the Keccak predicate `ax`. The compositions are leanVM's; the
per-candidate bounds are the reader's (`ab_card_le`, `roots_keep`, `values_keep`), and the
grand-product walk is leanVM's `gkrLayersSpec` at the reader's leaves and riders.

* `abSpec`, `abSpec4`: the fingerprint challenges, from doom on the relation of the stack's root;
* `GkrPost`, `gkrSpec`: the roots and the walk;
* `BusAt`, `busTailSpec4`, `busThenSpec4`: the boundary values, then a continuation.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open CompPoly CMlPolynomialEval
open scoped NNReal ENNReal

@[expose] public section

variable {I : M3Instance} (rd : Column I.μ → (c : I.ColumnId) → Column (I.κ c))
  (ax : Column I.μ → Prop) [DecidablePred ax] (cands : Word → Set (∀ i, TheOracle I i))

namespace Read

variable {εmax : ℝ≥0∞}

/-! ## The fingerprint challenges -/

open Classical in
/-- **The fingerprint challenges** on the reader (`abSpec`). -/
noncomputable def abSpec (input : I.Stmt) (hI : Bus.Conditions I) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀)
    (hlt : abError I L₀ < 1) {T : ℝ≥0∞} :
    Spec abProg (HDoom cands (commitSeam rd ax) input)
      (fun ab h ↦ HDoom cands (afterChallenge rd ax) (input, (toAlpha ab.1, ab.2)) h) εmax
      (abError I L₀ + T) T :=
  Spec.ofNoMove (fun _ ha ↦ (sampleOnly_abProg.after ha).not_isMove) hlt fun h₀ hp ↦ by
    obtain ⟨W, hW, hR⟩ := hp
    let bad : (Fin 4 → E) × E → Prop := fun ab ↦
      ∃ o ∈ cands W, (((input, ab), o), ()) ∈ afterChallenge rd ax
    unfold VerifierProgram.escRet abProg
    refine le_trans (retExp_sampleN_bind_le _ h₀ 4 _
      (fun as ↦ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ b : E, if bad (toAlpha as, b) then 1 else 0)
      (fun as l ↦ ?_) []) ?_
    · show (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ b : E, (if HDoom cands (afterChallenge rd ax)
          (input, (toAlpha as, b)) (h₀ ++ (l ++ [Ev.sample b])) then 0 else 1) ≤ _
      gcongr with b
      by_cases h1 : HDoom cands (afterChallenge rd ax) (input, (toAlpha as, b))
          (h₀ ++ (l ++ [Ev.sample b]))
      · simp [h1]
      · have h2 : bad (toAlpha as, b) := by
          by_contra h2
          exact h1 ⟨W, firstWord_append hW _, fun o ho hin ↦ h2 ⟨o, ho, hin⟩⟩
        simp [h1, h2]
    · simp only [toAlpha_ofFn]
      have hcardT : (Fintype.card ((Fin 4 → E) × E) : ℝ≥0∞) =
          (Fintype.card E : ℝ≥0∞) ^ 4 * Fintype.card E := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        push_cast
        ring
      calc ((Fintype.card E : ℝ≥0∞) ^ 4)⁻¹ * ∑ v : Fin 4 → E, (Fintype.card E : ℝ≥0∞)⁻¹ *
            ∑ b : E, (if bad (v, b) then 1 else 0)
          = (Fintype.card ((Fin 4 → E) × E) : ℝ≥0∞)⁻¹ *
              ((Finset.univ.filter fun ab ↦ bad ab).card : ℝ≥0∞) := by
            rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.mul_inv (by simp) (by simp), ← hcardT,
              ← Fintype.sum_prod_type', Finset.sum_boole]
        _ ≤ L₀ * (overE (4 * 2 ^ I.μBus) : ℝ≥0∞) :=
            card_exists_le_of (hfin W) (hcard W)
              (fun o ab ↦ (((input, ab), o), ()) ∈ afterChallenge rd ax)
              fun o ho ↦ ab_card_le rd ax hI input o (hR o ho)

/-- **The fingerprint challenges, four of them**, on the reader (`abSpec4`). -/
noncomputable def abSpec4 (input : I.Stmt) (hI : Bus.Conditions I) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀)
    (hlt : abError I L₀ < 1) :
    Spec abProg (HDoom cands (commitSeam rd ax) input)
      (fun ab h ↦ ab.1.length = 4 ∧
        HDoom cands (afterChallenge rd ax) (input, (toAlpha ab.1, ab.2)) h) εmax
      (abError I L₀ + 0) 0 :=
  let P4 : List E × E → List Ev → Prop := fun ab h ↦ ab.1.length = 4 ∧
    HDoom cands (afterChallenge rd ax) (input, (toAlpha ab.1, ab.2)) h
  let G : ∀ ab : List E × E, Spec (abGuard ab)
      (fun h ↦ HDoom cands (afterChallenge rd ax) (input, (toAlpha ab.1, ab.2)) h) P4 εmax 0 0 :=
    fun ab ↦ if h : ab.1.length = 4 then
      Spec.congr (p := VerifierProgram.ret ab) (by simp [abGuard, h])
        ((Spec.ret (Post := P4) ab).mono (fun _ hp ↦ ⟨h, hp⟩) (fun _ _ hq ↦ hq) le_rfl le_rfl
          le_rfl)
    else Spec.congr (p := VerifierProgram.fail) (by simp [abGuard, h]) Spec.fail
  Spec.congr abProg_bind_guard ((abSpec rd ax cands input hI hfin hcard hlt (T := 0)).bind' G)

/-! ## The roots and the walk -/

/-- What the wire's GKR gives, on the reader (`GkrPost`). -/
def GkrPost (data : Bus.Data I) (r : E × List E × List E) (h : List Ev) : Prop :=
  r.1 = 0 ∨ (r.2.1.length = I.μBus ∧ r.2.2.length = 3 ∧
    HDoom cands (Gkr.relOut 3 I.μBus (leaves rd) (riders rd ax))
      (layerStmtOf data I.μBus ⟨r.2.2, r.2.1⟩) h)

open Classical in
/-- **`verify_gkr_grand_products`** on the reader (`gkrSpec`). -/
noncomputable def gkrSpec (data : Bus.Data I) (hI : Bus.Conditions I) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) (hμ : I.μBus ≠ 0)
    (he : roundError L₀ 4 ≤ εmax) (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax)
    (hlam : lambdaError L₀ + 0 ≤ εmax) :
    Spec (verifyGkrGrandProducts I.μBus) (HDoom cands (afterChallenge rd ax) data)
      (GkrPost rd ax cands data) εmax 0 0 :=
  (Spec.readE (Post := fun _ h ↦ HDoom cands (afterChallenge rd ax) data h)
    (fun _ _ hp ↦ hp.append _) zero_le).bind' fun shared ↦
  (Spec.readE (Post := fun count h ↦ count = 0 ∨ HDoom cands
      (Gkr.relIn 3 I.μBus (leaves rd) (riders rd ax)) (data, ![shared, shared, count]) h)
    (fun _ count hp ↦ by
      by_cases hz : count = 0
      · exact .inl hz
      · obtain ⟨W, hW, hR⟩ := hp
        exact .inr ⟨W, firstWord_append hW _, roots_keep rd ax hI hR shared count hz⟩)
    hlam).bind' fun count ↦
  if hz : count = 0 then
    ((alwaysSpec0 (Post := fun _ _ ↦ True) (fun _ _ ↦ trivial)).bind' fun (s : GkrState) ↦
      (Spec.ret (Post := GkrPost rd ax cands data) (count, s.point, s.values)).mono
        (fun _ _ ↦ .inl hz) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ _ ↦ trivial) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else
    ((gkrLayersSpec (leaves rd) (riders rd ax) cands data hfin hcard he hT I.μBus 0 (by simp)
      ⟨[shared, shared, count], []⟩).bind' fun s ↦
    (Spec.ret (Post := GkrPost rd ax cands data) (count, s.point, s.values)).mono
      (fun _ hp ↦ by
        unfold LayersPre at hp
        simp only [↓reduceIte] at hp
        exact .inr hp) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun h₀ hp ↦ by
        obtain ⟨W, hW, hR⟩ := hp.resolve_left hz
        unfold LayersPre
        simp only [hμ, ↓reduceIte]
        refine ⟨rfl, rfl, W, hW, fun o ho hin ↦ hR o ho
          ((Gkr.relIn_iff_layerRel_zero 3 I.μBus (leaves rd) (riders rd ax) _ o).mpr ?_)⟩
        rw [rootStmt_eq I data shared count]
        exact hin) (fun _ _ h ↦ h) le_rfl (by simp [nextError, hμ]) le_rfl

/-! ## The boundary values and a continuation -/

variable (hI : Bus.Conditions I) (input : I.Stmt) (layout : Verifier.Layout)

/-- **The bus seam on the wire**, on the reader (`BusAt`). -/
def BusAt (w : BusWit) (h : List Ev) : Prop :=
  w.point.length = I.μBus ∧ w.values.length = 3 ∧ w.memory.length = 3 ∧
    HDoom cands (busSeam rd ax) (input, Bus.busOut hI (w.layer I input) (w.vals I)) h

/-- **The bus phase's tail, then a continuation**, on the reader (`busTailSpec4`). -/
noncomputable def busTailSpec4 {β : Type} {k : BusWit → VerifierProgram β}
    {Q : β → List Ev → Prop} {Lk T : ℝ≥0∞} (hLk : Lk ≤ εmax)
    (K : ∀ w : BusWit, w.alphas.length = 4 → Spec (k w) (BusAt rd ax cands hI input w) Q εmax Lk T)
    (alphas : List E) (halpha : alphas.length = 4) (beta : E) (r : E × List E × List E) :
    Spec (busTailK k alphas beta r) (GkrPost rd ax cands (input, (toAlpha alphas, beta)) r) Q
      εmax 0 T :=
  match r with
  | (countRoot, point, values) =>
    let P : List Ev → Prop := fun h ↦ point.length = I.μBus ∧ values.length = 3 ∧
      HDoom cands (Gkr.relOut 3 I.μBus (leaves rd) (riders rd ax))
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h
    have hP : ∀ h x, P h → P (h ++ [Ev.read x]) := fun _ _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.append _⟩
    (Spec.require (Post := fun _ h ↦ P h) fun _ hp hc ↦ hp.resolve_left hc).bind' fun _ ↦
    (readNSuccSpec P hP zero_le 2).bind' fun memory ↦
    (Spec.readE (Post := fun _ h ↦ memory.length = 3 ∧ P h)
      (fun _ _ hp ↦ ⟨hp.1, hP _ _ hp.2⟩) zero_le).bind' fun mf ↦
    (Spec.readE (Post := fun bf h ↦ BusAt rd ax cands hI input
        ⟨alphas, beta, point, values, memory, mf, bf⟩ h)
      (fun _ bf hp ↦ by
        obtain ⟨hm, hl, hv, W, hW, hR⟩ := hp
        exact ⟨hl, hv, hm, W, firstWord_append hW _, values_keep rd ax hI hR _⟩) hLk).bind'
      fun bf ↦ K ⟨alphas, beta, point, values, memory, mf, bf⟩ halpha

/-- **The bus phase, then a continuation**, on the reader (`busThenSpec4`). -/
noncomputable def busThenSpec4 {β : Type} {f : BusResult → VerifierProgram β}
    {Q : β → List Ev → Prop} {Lk T : ℝ≥0∞} (hLk : Lk ≤ εmax)
    (K : ∀ w : BusWit, w.alphas.length = 4 →
      Spec (f (w.result layout)) (BusAt rd ax cands hI input w) Q εmax Lk T)
    {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hμ : I.μBus ≠ 0)
    (hdepth : (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth = I.μBus)
    (hab : abError I L₀ < 1) (he : roundError L₀ 4 ≤ εmax)
    (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax) (hlam : lambdaError L₀ + 0 ≤ εmax) :
    Spec ((verifyBusBalance computedBytecodeValue layout).bind f)
      (HDoom cands (commitSeam rd ax) input) Q εmax (abError I L₀ + 0) T :=
  Spec.congr (verifyBusBalance_bind_eq layout f).symm
    ((abSpec4 rd ax cands input hI hfin hcard hab).bind' fun ab ↦
      if h : ab.1.length = 4 then
        ((Spec.congr (by rw [hdepth])
          (gkrSpec rd ax cands (input, (toAlpha ab.1, ab.2)) hI hfin hcard hμ he hT hlam)).bind'
          fun r ↦ busTailSpec4 rd ax cands hI input hLk K ab.1 h ab.2 r).mono (fun _ hp ↦ hp.2)
          (fun _ _ hq ↦ hq) le_rfl le_rfl le_rfl
      else specOfFalse fun _ hp ↦ h hp.1)

end Read

end
end Recursion.Seg
