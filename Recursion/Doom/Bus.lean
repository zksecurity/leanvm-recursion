/-
  Recursion.Doom.Bus

  The executable doom of leanVM's bus phase decides theirs.
-/

module

public import RecursionStatement.Doom.Bus
public import Recursion.Doom.Rules

/-!
# The bus phase

`hdoomB_iff`: over a list holding exactly the candidates, `hdoomB` is `HDoom`. Then, spec by spec,
the bus phase's executable dooms decide leanVM's, from any history: `decides_readN`,
`decides_wireRoundPoly`, `decides_roundChallenge`, `decides_wireSumcheck`, `decides_interp`,
`decides_step`, `decides_gkrLayers`, and, at Keccak's segments (`deployedSegments`), where the
relations of `RecursionStatement/Doom/Segments` are leanVM's, `decides_ab`, `decides_ab4`,
`decides_gkr`, `decides_busTail4`, `decides_busThen4` (for a continuation decided from any
history).
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound CompPoly
open LeanVM.Protocol.LeanIsa

@[expose] public section

/-- The list `cl W` holds exactly the candidates `cands W`. -/
def ListsCands {ι : Type} {O : ι → Type} (cl : Word → List (∀ i, O i))
    (cands : Word → Set (∀ i, O i)) : Prop :=
  ∀ W o, o ∈ cl W ↔ o ∈ cands W

/-- **`HDoom`, decided.** -/
theorem hdoomB_iff {ι : Type} {O : ι → Type} {cl : Word → List (∀ i, O i)}
    {cands : Word → Set (∀ i, O i)} (hcl : ListsCands cl cands) {S : Type}
    {R : Set ((S × ∀ i, O i) × Unit)} {r : S → (∀ i, O i) → Bool}
    (hr : ∀ x o, r x o = true ↔ ((x, o), ()) ∈ R) (x : S) (h : List Ev) :
    hdoomB cl r x h = true ↔ HDoom cands R x h := by
  unfold hdoomB HDoom RelDoom
  rcases hW : firstWord h with _ | W
  · simp
  · simp only [List.all_eq_true, Bool.not_eq_true', Option.some.injEq, exists_eq_left']
    refine forall_congr' fun o ↦ ?_
    rw [hcl W o]
    exact imp_congr_right fun _ ↦ by rw [← hr x o]; simp

/-- **`HDoom`, decided** by the relation's instance. -/
theorem hdoomB_memB_iff {ι : Type} {O : ι → Type} {cl : Word → List (∀ i, O i)}
    {cands : Word → Set (∀ i, O i)} (hcl : ListsCands cl cands) {S : Type}
    (R : Set ((S × ∀ i, O i) × Unit)) [DecidablePred (· ∈ R)] (x : S) (h : List Ev) :
    hdoomB cl (memB R) x h = true ↔ HDoom cands R x h :=
  hdoomB_iff hcl (fun _ _ ↦ decide_eq_true_iff) x h

variable {Dom : List Ev → Prop} {εmax T : ENNReal}

/-! ## Reads -/

/-- **`readNSpec`, decided.** -/
theorem decides_readN {P : List Ev → Prop} {hP : ∀ h x, P h → P (h ++ [Ev.read x])}
    {hT : T ≤ εmax} {p : List Ev → Bool} (hp : ∀ h, p h = true ↔ P h) :
    ∀ (n : ℕ) {Dom : List Ev → Prop},
      Decides Dom (readNB p n) (VerifierProgram.readScalars n) (readNSpec P hP hT n).D
  | 0, _ => decides_mono decides_ret
  | n + 1, _ =>
    decides_mono (decides_bind' (decides_readE fun _ _ _ ↦ hp _) fun _ ↦
      decides_bind' (decides_readN hp n) fun _ ↦ decides_mono decides_ret)

/-- **`readNSuccSpec`, decided.** -/
theorem decides_readNSucc {P : List Ev → Prop} {hP : ∀ h x, P h → P (h ++ [Ev.read x])}
    {hT : T ≤ εmax} {p : List Ev → Bool} (hp : ∀ h, p h = true ↔ P h) (n : ℕ) :
    Decides Dom (readNB p (n + 1)) (VerifierProgram.readScalars (n + 1))
      (readNSuccSpec P hP hT n).D :=
  decides_bind' (decides_readE fun _ _ _ ↦ hp _) fun _ ↦
    decides_bind' (decides_readN hp n) fun _ ↦ decides_mono decides_ret

/-! ## The wire's sumcheck -/

section Sumcheck

variable {I : M3Instance} {cl : Word → List (∀ i, TheOracle I i)}
  {cands : Word → Set (∀ i, TheOracle I i)} (hcl : ListsCands cl cands) {X : Type} {d : ℕ}
  (Φ : SumcheckRound.Family E X (TheOracle I) Unit d)
  {rel : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Bool}
  (hrel : ∀ j x o, rel j x o = true ↔ ((x, o), ()) ∈ SumcheckRound.rel Φ j)

include hcl hrel

/-- **`wireRoundPolySpec`, decided.** -/
theorem decides_wireRoundPoly (hd : 1 ≤ d) (j : ℕ) (s : SumcheckRound.Stmt X E j) (eq : Option E)
    (hT : T ≤ εmax) :
    Decides Dom (wireRoundPolyB cl d rel j s eq) (sumcheckRoundPoly (d + 1) s.2.2 eq)
      (wireRoundPolySpec Φ cands hd j s eq hT).D := by
  cases eq with
  | none =>
    exact decides_bind' (decides_readE fun h₀ _ _ ↦ hdoomB_iff hcl (hrel _) _ _) fun _ ↦
      decides_bind' (decides_readN (fun h ↦ hdoomB_iff hcl (hrel _) _ h) _) fun _ ↦
        decides_mono decides_ret
  | some r =>
    rw [wireRoundPolySpec, wireRoundPolyB]
    exact decides_congr (decides_bind' (decides_readNSucc
      (fun h ↦ hdoomB_iff hcl (hrel j) s h) (d - 1)) fun _ ↦
        decides_mono decides_ret)

/-- **`roundChallengeSpec`, decided.** -/
theorem decides_roundChallenge {m : ℕ} (H : Φ.Consistent m) (S : Φ.Sound m) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) (j : ℕ) (hj : j < m)
    (s : SumcheckRound.Stmt X E j) (eq : Option E) (hw : Φ.weight s.1 j = wireDomain eq)
    (msg : List E) :
    Decides Dom (roundChallengeB cl rel j s msg) VerifierProgram.sampleChallenge
      (roundChallengeSpec (εmax := εmax) (T := T) Φ cands H S hfin hcard j hj s eq hw msg).D :=
  decides_sampleD fun _ _ _ ↦ hdoomB_iff hcl (hrel _) _ _

theorem sumcheckPostB_iff (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E)
    (h : List Ev) :
    sumcheckPostB cl rel x m cv r h = true ↔ SumcheckPost Φ cands x m cv r h := by
  simp only [sumcheckPostB, SumcheckPost, Bool.and_eq_true, decide_eq_true_eq, hdoomB_iff hcl (hrel _)]

/-- **`wireSumcheckSpec`, decided.** -/
theorem decides_wireSumcheck {m : ℕ} (H : Φ.Consistent m) (S : Φ.Sound m) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) (hd : 1 ≤ d)
    (he : roundError L₀ d + T ≤ εmax) (x : X) :
    ∀ (eqs : List (Option E)) (j : ℕ) (cv : Vector E j) (claim : E) (hj : j + eqs.length = m)
      (hw : ∀ k (hk : k < eqs.length), Φ.weight x (j + k) = wireDomain eqs[k])
      {Dom : List Ev → Prop},
      Decides Dom (wireSumcheckB cl d rel x m eqs j cv claim) (sumcheck claim (d + 1) eqs)
        (wireSumcheckSpec Φ cands H S hfin hcard hd he x eqs j cv claim hj hw).D
  | [], j, cv, claim, hj, hw, _ => decides_mono decides_ret
  | eq :: eqs, j, cv, claim, hj, hw, _ =>
    decides_bind' (decides_wireRoundPoly hcl Φ hrel hd j _ eq _) fun msg ↦
      decides_bind' (decides_roundChallenge hcl Φ hrel H S hfin hcard j _ _ eq _ msg) fun c ↦
        decides_bind' (decides_wireSumcheck H S hfin hcard hd he x eqs (j + 1) (cv.push c)
          (polyEval msg c) _ _) fun r ↦ by
          obtain ⟨pt, fin⟩ := r
          exact decides_mono decides_ret

end Sumcheck

/-! ## The GKR walk -/

section Gkr

variable {I : M3Instance} {cl : Word → List (∀ i, TheOracle I i)}
  {cands : Word → Set (∀ i, TheOracle I i)} (hcl : ListsCands cl cands) {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

include hcl

/-- **`interpSpec`, decided.** -/
theorem decides_interp {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m)
    [∀ x o χ i u, Decidable (T.invU x o χ i u)] {T' : ENNReal} {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀)
    (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ))) :
    ∀ (n i : ℕ) (pre : Vector E i) {Dom : List Ev → Prop},
      Decides Dom (interpB cl leaves riders T base n i pre) (VerifierProgram.sampleChallenges n)
        (interpSpec leaves riders cands T (εmax := εmax) (T' := T') hfin hcard base n i pre).D
  | 0, _, _, _ => decides_mono decides_ret
  | n + 1, i, pre, _ =>
    decides_bind' (decides_sampleE fun _ _ _ ↦ hdoomB_memB_iff hcl _ _ _) fun c ↦
      decides_bind' (decides_interp T hfin hcard base n (i + 1) (pre.push c)) fun _ ↦
        decides_mono decides_ret

variable (data : X)

/-- **`stepSpec`, decided.** -/
theorem decides_step {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m)
    [∀ x o j v, Decidable (T.inv x o j v)] [∀ x o χ i u, Decidable (T.invU x o χ i u)]
    [∀ x o ζ, Decidable (T.out x o ζ)] {T' : ENNReal} {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) (hm : m + ρ ≤ μ)
    (he : roundError L₀ (2 ^ ρ) + 0 ≤ εmax) (hT : interpLead L₀ ρ T' ≤ εmax) (s : GkrState) :
    Decides Dom (stepB cl leaves riders T data s) (gkrStep ρ s)
      (stepSpec leaves riders cands data T hfin hcard hm he hT s).D := by
  unfold stepSpec stepB
  refine decides_dite (fun hs ↦ ?_) fun _ ↦ decides_mono decides_dead
  refine decides_bind' (decides_sampleE fun _ _ _ ↦ hdoomB_memB_iff hcl _ _ _) fun combiner ↦ ?_
  refine decides_bind' (decides_mono (decides_wireSumcheck hcl _
    (fun _ _ _ ↦ decide_eq_true_iff) _ _ hfin hcard _ he _ _ _ _ _ _ _)) fun r ↦ ?_
  obtain ⟨x, claim⟩ := r
  have hP0 := sumcheckPostB_iff hcl (Gkr.familyT 3 μ leaves riders ρ m T)
    (rel := fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
    (fun _ _ _ ↦ decide_eq_true_iff) (layerStmtOf data m s, combiner) m #v[] (x, claim)
  refine decides_bind' (decides_congr (decides_readNSucc hP0 _)) fun child0 ↦ ?_
  refine decides_bind' (decides_congr (decides_readNSucc (fun h ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hP0]) _)) fun child1 ↦ ?_
  refine decides_bind' (decides_congr (decides_readNSucc (fun h ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hP0]) _)) fun child2 ↦ ?_
  refine decides_dite (fun hq ↦ ?_) fun _ ↦ decides_mono decides_dead
  refine decides_bind' decides_require fun _ ↦ ?_
  exact decides_bind' (decides_interp hcl leaves riders T hfin hcard _ ρ 0 #v[]) fun _ ↦
    decides_ret

/-- **`walkStepSpec`, decided.** -/
theorem decides_walkStep {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (he : roundError L₀ 4 ≤ εmax)
    (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax) (n m : ℕ) (h : m + n = μ) (hn : n ≠ 0)
    (s : GkrState) :
    Decides Dom (walkStepB cl leaves riders data n m h s) (gkrStep (ρOf n) s)
      (walkStepSpec leaves riders cands data hfin hcard he hT n m h hn s).D :=
  decides_mono (decides_step hcl leaves riders data _ hfin hcard _ _ _ s)

/-- **`gkrLayersSpec`, decided.** -/
theorem decides_gkrLayers {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (he : roundError L₀ 4 ≤ εmax)
    (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax) :
    ∀ (n m : ℕ) (h : m + n = μ) (s : GkrState) {Dom : List Ev → Prop},
      Decides Dom (gkrLayersB cl leaves riders data n m h s) (gkrLayers n s)
        (gkrLayersSpec leaves riders cands data hfin hcard he hT n m h s).D
  | 0, m, h, s, _ => decides_mono decides_ret
  | 1, m, h, s, _ => decides_mono (decides_bind'
      (decides_walkStep hcl leaves riders data hfin hcard he hT 1 m h one_ne_zero s) fun s' ↦
        decides_mono (decides_gkrLayers hfin hcard he hT 0 (m + 1) (by omega) s'))
  | n + 2, m, h, s, _ => by
    rw [gkrLayersSpec, gkrLayersB]
    exact decides_ite
      (fun _ ↦ decides_congr (decides_mono (decides_bind'
        (decides_walkStep hcl leaves riders data hfin hcard he hT (n + 2) m h (by omega) s)
        fun s' ↦ decides_mono (decides_gkrLayers hfin hcard he hT (n + 1) (m + 1) (by omega) s'))))
      (fun _ ↦ decides_congr (decides_mono (decides_bind'
        (decides_walkStep hcl leaves riders data hfin hcard he hT (n + 2) m h (by omega) s)
        fun s' ↦ decides_mono (decides_gkrLayers hfin hcard he hT n (m + 2) (by omega) s'))))

end Gkr

/-! ## The phase -/

section Phase

variable (prog : LeanIsaProgram) (s : Sizes)
  {cl : Word → List (∀ i, TheOracle (Seg.inst prog s) i)}
  {cands : Word → Set (∀ i, TheOracle (Seg.inst prog s) i)} (hcl : ListsCands cl cands)
  (input : PublicInput)

include hcl

/-- **`abSpec`, decided.** -/
theorem decides_ab (hI : Bus.Conditions (Seg.inst prog s)) {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hlt : abError (Seg.inst prog s) L₀ < 1) {T : ENNReal} :
    Decides Dom (abB deployedSegments prog s cl input) abProg
      (abSpec (Seg.inst prog s) cands input (εmax := εmax) hI hfin hcard hlt (T := T)).D := by
  unfold abSpec abB
  show Decides Dom _ abProg (Spec.noMoveD abProg _)
  exact decides_noMoveD fun _ _ _ _ _ _ ↦ hdoomB_memB_iff hcl _ _ _

omit hcl in
theorem decides_abGuard (ab : List E × E) {d : List Ev → List Ev → Bool}
    {D : List Ev → List Ev → Prop} : Decides Dom d (abGuard ab) D := by
  unfold abGuard
  split
  · exact decides_ret
  · exact decides_fail

/-- **`abSpec4`, decided.** -/
theorem decides_ab4 (hI : Bus.Conditions (Seg.inst prog s)) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀)
    (hlt : abError (Seg.inst prog s) L₀ < 1) :
    Decides Dom (abB4 deployedSegments prog s cl input) abProg
      (abSpec4 (εmax := εmax) (Seg.inst prog s) hI cands input hfin hcard hlt).D := by
  unfold abSpec4 abB4
  exact decides_congr (decides_bind' (decides_ab prog s hcl input hI hfin hcard hlt) fun ab ↦
    decides_abGuard ab)

omit hcl in
/-- **`alwaysSpec0`, decided.** -/
theorem decides_always0 {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {hpost : ∀ a h, Post a h} :
    Decides Dom (fun _ _ ↦ true) p (alwaysSpec0 (εmax := εmax) (p := p) (Pre := Pre) hpost).D :=
  fun _ _ _ _ _ ↦ by simp only [true_iff]; trivial

/-- **`gkrSpec`, decided.** -/
theorem decides_gkr (hI : Bus.Conditions (Seg.inst prog s)) (data : Bus.Data (Seg.inst prog s))
    {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀)
    (hμ : (Seg.inst prog s).μBus ≠ 0) (he : roundError L₀ 4 ≤ εmax)
    (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax) (hlam : lambdaError L₀ + 0 ≤ εmax) :
    Decides Dom (gkrB deployedSegments prog s cl data)
      (verifyGkrGrandProducts (Seg.inst prog s).μBus)
      (gkrSpec (Seg.inst prog s) cands data hI hfin hcard hμ he hT hlam).D := by
  unfold gkrSpec gkrB
  refine decides_bind' (decides_readE fun _ _ _ ↦ hdoomB_memB_iff hcl _ _ _) fun shared ↦ ?_
  refine decides_bind' (decides_readE fun _ _ _ ↦ by
    simp only [Bool.or_eq_true, decide_eq_true_eq, hdoomB_memB_iff hcl]
    rfl) fun count ↦ ?_
  exact decides_dite
    (fun _ ↦ decides_mono (decides_bind' decides_always0 fun _ ↦ decides_mono decides_ret))
    fun _ ↦ decides_mono (decides_bind'
      (decides_gkrLayers hcl (Seg.leaves deployedSegments prog s)
        (Seg.riders deployedSegments prog s) data hfin hcard he hT _ 0 _ _) fun _ ↦
      decides_mono decides_ret)

theorem busAtB_iff (w : BusWit) (h : List Ev) :
    busAtB deployedSegments prog s cl input w h = true ↔
      BusAt (Seg.inst prog s) (leanIsaWith_conditions prog s _) cands input w h := by
  simp only [busAtB, BusAt, Bool.and_eq_true, decide_eq_true_eq, hdoomB_memB_iff hcl, and_assoc]
  rfl

/-- **`busTailSpec4`, decided.** -/
theorem decides_busTail4 {β : Type} {k : BusWit → VerifierProgram β} {Q : β → List Ev → Prop}
    {Lk T : ENNReal} (hLk : Lk ≤ εmax)
    {K : ∀ w : BusWit, w.alphas.length = 4 →
      Spec (k w) (BusAt (Seg.inst prog s) (leanIsaWith_conditions prog s _) cands input w) Q εmax
        Lk T}
    {dK : BusWit → List Ev → List Ev → Bool}
    (hK : ∀ w h4 {Dom : List Ev → Prop}, Decides Dom (dK w) (k w) (K w h4).D)
    (alphas : List E) (halpha : alphas.length = 4) (beta : E) (r : E × List E × List E) :
    Decides Dom (busTailB4 deployedSegments prog s cl input dK alphas beta r)
      (busTailK k alphas beta r)
      (busTailSpec4 (Seg.inst prog s) (leanIsaWith_conditions prog s _) cands input hLk K alphas
        halpha beta r).D := by
  obtain ⟨countRoot, point, values⟩ := r
  have hP : ∀ h, (decide (point.length = (Seg.inst prog s).μBus) && decide (values.length = 3) &&
      hdoomB cl (memB (Gkr.relOut 3 (Seg.inst prog s).μBus (Seg.leaves deployedSegments prog s)
          (Seg.riders deployedSegments prog s)))
        (layerStmtOf (input, (toAlpha alphas, beta)) (Seg.inst prog s).μBus ⟨values, point⟩) h) =
          true ↔
      (point.length = (Seg.inst prog s).μBus ∧ values.length = 3 ∧
        HDoom cands (Gkr.relOut 3 (Seg.inst prog s).μBus (Bus.leaves (Seg.inst prog s))
          (Bus.riders (Seg.inst prog s)))
          (layerStmtOf (input, (toAlpha alphas, beta)) (Seg.inst prog s).μBus ⟨values, point⟩)
          h) := fun h ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hdoomB_memB_iff hcl, and_assoc]
    rfl
  unfold busTailSpec4 busTailB4
  refine decides_bind' decides_require fun _ ↦ ?_
  refine decides_bind' (decides_readNSucc hP 2) fun memory ↦ ?_
  refine decides_bind' (decides_readE fun h₀ _ _ ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hP]) fun mf ↦ ?_
  refine decides_bind' (decides_readE fun h₀ _ _ ↦ busAtB_iff prog s hcl input _ _) fun bf ↦ ?_
  exact hK _ halpha

/-- **`busThenSpec4`, decided.** -/
theorem decides_busThen4 {β : Type} {f : BusResult → VerifierProgram β}
    {Q : β → List Ev → Prop} {Lk T : ENNReal} (layout : Verifier.Layout) (hLk : Lk ≤ εmax)
    {K : ∀ w : BusWit, w.alphas.length = 4 →
      Spec (f (w.result layout))
        (BusAt (Seg.inst prog s) (leanIsaWith_conditions prog s _) cands input w) Q εmax Lk T}
    {dK : BusWit → List Ev → List Ev → Bool}
    (hK : ∀ w h4 {Dom : List Ev → Prop}, Decides Dom (dK w) (f (w.result layout)) (K w h4).D)
    {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hμ : (Seg.inst prog s).μBus ≠ 0)
    (hdepth : (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth =
      (Seg.inst prog s).μBus)
    (hab : abError (Seg.inst prog s) L₀ < 1) (he : roundError L₀ 4 ≤ εmax)
    (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax) (hlam : lambdaError L₀ + 0 ≤ εmax) :
    Decides Dom (busThenB4 deployedSegments prog s cl input layout dK)
      ((verifyBusBalance computedBytecodeValue layout).bind f)
      (busThenSpec4 (Seg.inst prog s) (leanIsaWith_conditions prog s _) cands input layout hLk K
        hfin hcard hμ hdepth hab he hT hlam).D := by
  unfold busThenSpec4 busThenB4
  exact decides_congr (decides_bind' (decides_ab4 prog s hcl input _ hfin hcard hab) fun ab ↦
    decides_dite (fun h ↦ decides_mono (decides_bind'
      (decides_congr (decides_gkr prog s hcl _ _ hfin hcard hμ he hT hlam)) fun r ↦
        decides_busTail4 prog s hcl input hLk hK ab.1 h ab.2 r))
      fun _ ↦ decides_mono decides_dead)

end Phase

end
end Recursion.Doom
