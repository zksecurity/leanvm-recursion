/-
  Recursion.Doom.Whir

  The executable doom of leanVM's WHIR opening decides theirs.
-/

module

public import RecursionStatement.Doom
public import Recursion.Doom.WhirInv
public import Recursion.Doom.Ring

/-!
# The WHIR opening

From partly shaped histories, with each level's code certified (`CertOf`): the moves keeping a
commitment invariant (`decides_readInv`, `decides_readNInv`, `decides_roundPolyInv`,
`decides_grindInv`, `decides_commitInv`), the fold rounds, the tail, a level with a next level,
the final level, the levels, the WHIR opening, the stacked opening from a source listing the
candidates, and **`stackedDecides`**: the stacked opening after ring switching, followed by the
WHIR opening (`whirTail`), is decided (`StackedDecides`).

**The weights of the states.** The computed invariants do not check that the weights glued into
the state are multiaffine (leanVM's `GluedOK`): it holds at every state the verifier builds. The
opening starts with no glued claim; a fold round only appends a challenge to the folds
(`gluedOK_foldRoundsT`); and a level glues the out-of-domain claim's weight `eqEval z` and the
query claims' `inducedWeight`, both multiaffine (leanVM's `isMultiaffine_eqEval_any` and
`isMultiaffine_inducedWeight`), at the current fold (`gluedOK_glueT`). The running weight of the
tail is then multiaffine (leanVM's `isMultiaffine_runW`). The proofs below carry `GluedOK` along the
levels, from `decides_whir` through `decides_levels`.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.LeanIsa
open VerifierProgram

@[expose] public section

/-- `i` decides the commitment invariant `I` on partly shaped commitments. -/
def CInvDecides (i : CInvB) (I : CInv) : Prop :=
  ∀ cs : List (ℕ × ℕ × Word), (∀ x ∈ cs, PartShaped x.2.1 x.2.2) → (i cs = true ↔ I cs)

theorem shaped_commits {h : List Ev} (hs : ShapedHist h) : ∀ x ∈ commits h, PartShaped x.2.1 x.2.2 :=
  hs

theorem shaped_snoc {h : List Ev} {e : Ev} (hs : ShapedHist h) (he : ∀ ht wd W, e = Ev.commit ht wd W → PartShaped wd W) :
    ShapedHist (h ++ [e]) := by
  refine shapedHist_append.2 ⟨hs, fun c hc ↦ ?_⟩
  cases e with
  | commit ht wd W =>
    simp only [commits, List.mem_singleton] at hc
    subst hc
    exact he ht wd W rfl
  | _ => simp [commits] at hc

/-! ## The weights of the states -/

section Weights

open LeanVM.Protocol.Verifier.Claims

/-- `Decides` on a domain whose histories all give `Q`, from `Decides` given `Q`. -/
theorem Decides.of_dom {α : Type} {Dom : List Ev → Prop} {d : List Ev → List Ev → Bool}
    {p : VerifierProgram α} {D : List Ev → List Ev → Prop} {Q : Prop} (hQ : ∀ h, Dom h → Q)
    (hd : Q → Decides Dom d p D) : Decides Dom d p D :=
  fun h₀ l hD hl hne ↦ hd (hQ h₀ hD) h₀ l hD hl hne

/-- A value a program returns satisfies what all its returns satisfy. -/
theorem AllRet.of_after {α : Type} {P : α → Prop} {p : VerifierProgram α} (hp : AllRet p P) :
    ∀ {l : List Ev} {a : α}, p.after l = some (.ret a) → P a := by
  induction hp with
  | ret h =>
    intro l a hl
    cases l with
    | nil =>
      simp only [after, Option.some.injEq, VerifierProgram.ret.injEq] at hl
      exact hl ▸ h
    | cons e es => simp [after] at hl
  | fail => intro l a hl; cases l <;> simp [after] at hl
  | read _ ih =>
    intro l a hl
    cases l with
    | nil => simp [after] at hl
    | cons e es => cases e <;> simp only [after, reduceCtorEq] at hl; exact ih _ hl
  | sample _ ih =>
    intro l a hl
    cases l with
    | nil => simp [after] at hl
    | cons e es => cases e <;> simp only [after, reduceCtorEq] at hl; exact ih _ hl
  | grind _ ih =>
    intro l a hl
    cases l with
    | nil => simp [after] at hl
    | cons e es =>
      cases e <;> simp only [after, reduceCtorEq] at hl
      split at hl
      · exact ih hl
      · simp at hl
  | commit _ ih =>
    intro l a hl
    cases l with
    | nil => simp [after] at hl
    | cons e es =>
      cases e <;> simp only [after, reduceCtorEq] at hl
      split at hl
      · exact ih hl
      · simp at hl
  | query _ ih =>
    intro l a hl
    cases l with
    | nil => simp [after] at hl
    | cons e es => cases e <;> simp only [after, reduceCtorEq] at hl; exact ih _ hl

/-- A value returned along a run from the domain satisfies what all returns satisfy. -/
theorem RetDom.of_allRet {α : Type} {Dom : List Ev → Prop} {p : VerifierProgram α} {P : α → Prop} (hp : AllRet p P)
    {a : α} {h : List Ev} (hr : RetDom Dom p a h) : P a := by
  obtain ⟨_, _, _, _, ha, _⟩ := hr
  exact AllRet.of_after hp ha

/-- The fold rounds keep the glued claims and only append to the folds. -/
theorem allRet_foldRoundsT_glued : ∀ (n : ℕ) (s : WhirStateT) (lf : List E),
    AllRet (foldRoundsT n s lf) fun r ↦ r.1.glued = s.glued ∧ s.folds.length ≤ r.1.folds.length
  | 0, _, _ => .ret ⟨rfl, le_rfl⟩
  | n + 1, s, lf => by
    unfold foldRoundsT
    simp only [VerifierProgram.bind_eq]
    refine AllRet.bind (fun c _ ↦ ?_) _ (allRet_true _)
    refine AllRet.bind (fun q _ ↦ ?_) _ (allRet_true _)
    refine AllRet.mono (fun r hr ↦ ?_) (allRet_foldRoundsT_glued n _ _)
    simp only [List.length_append, List.length_singleton] at hr
    exact ⟨hr.1, by omega⟩

/-- **A fold round keeps the glued claims' weights.** -/
theorem gluedOK_fold {μ : ℕ} {s s' : WhirStateT} (hg : GluedOK μ s) (he : s'.glued = s.glued)
    (hl : s.folds.length ≤ s'.folds.length) : GluedOK μ s' := fun c hc ↦ by
  obtain ⟨h1, h2⟩ := hg c (he ▸ hc)
  exact ⟨h1.trans hl, h2⟩

/-- The state the fold rounds return keeps the glued claims' weights. -/
theorem gluedOK_foldRoundsT {Dom : List Ev → Prop} {μ n : ℕ} {s : WhirStateT} {lf : List E} (hg : GluedOK μ s)
    {r : WhirStateT × List E} {h : List Ev} (hr : RetDom Dom (foldRoundsT n s lf) r h) :
    GluedOK μ r.1 :=
  have hh := RetDom.of_allRet (allRet_foldRoundsT_glued n s lf) hr
  gluedOK_fold hg hh.1 hh.2

/-- A fold of steps that each glue the step's weight at the current fold, keeping the folds,
keeps `GluedOK` and the folds, if the weights are multiaffine. -/
theorem gluedOK_foldl {μ : ℕ} {f : WhirStateT × E → E × List E × (List E → E) → WhirStateT × E}
    (hf : ∀ acc x, (f acc x).1.folds = acc.1.folds ∧
      ∃ sc, (f acc x).1.glued = acc.1.glued ++ [⟨sc, acc.1.folds.length, x.2.2⟩]) :
    ∀ (pending : List (E × List E × (List E → E))) (acc : WhirStateT × E),
      GluedOK μ acc.1 → (∀ p ∈ pending, IsMultiaffine (μ - acc.1.folds.length) p.2.2) →
      GluedOK μ (pending.foldl f acc).1 ∧ (pending.foldl f acc).1.folds = acc.1.folds
  | [], _, hg, _ => ⟨hg, rfl⟩
  | x :: rest, acc, hg, hp => by
    rw [List.foldl_cons]
    obtain ⟨hfo, sc, hgl⟩ := hf acc x
    have hg' : GluedOK μ (f acc x).1 := fun c hc ↦ by
      rw [hgl] at hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨h1, h2⟩ := hg c hc
        exact ⟨hfo ▸ h1, h2⟩
      · rw [List.mem_singleton] at hc
        subst hc
        exact ⟨hfo ▸ le_rfl, hp x List.mem_cons_self⟩
    obtain ⟨h1, h2⟩ := gluedOK_foldl hf rest (f acc x) hg'
      (fun p hp' ↦ by rw [hfo]; exact hp p (List.mem_cons_of_mem _ hp'))
    exact ⟨h1, h2.trans hfo⟩

/-- **Gluing multiaffine weights at the current fold keeps `GluedOK`** and the folds. -/
theorem gluedOK_glueT {μ : ℕ} (lam : E) (s : WhirStateT)
    (pending : List (E × List E × (List E → E))) (hg : GluedOK μ s)
    (hp : ∀ p ∈ pending, IsMultiaffine (μ - s.folds.length) p.2.2) :
    GluedOK μ (glueT lam s pending) ∧ (glueT lam s pending).folds = s.folds := by
  unfold glueT
  exact gluedOK_foldl (fun acc x ↦ by obtain ⟨v, i, w⟩ := x; exact ⟨rfl, _, rfl⟩) pending (s, 1)
    hg hp

theorem length_powers (base : E) (n : ℕ) : (powers base n).length = n := by
  have : ∀ acc n, (powersFrom acc base n).length = n := by
    intro acc n
    induction n generalizing acc with
    | zero => rfl
    | succ n ih => simp [powersFrom, ih]
  exact this 1 n

/-- **A level with a next one keeps `GluedOK`**: it glues `eqEval z` and the queries' induced
weight. -/
theorem gluedOK_glueMid {μ : ℕ} (i : ℕ) {r : WhirStateT × List E} (hg : GluedOK μ r.1)
    (z : List E) (y : E) (hy : List E) (qs : List ℕ) (lam : E) (words : List (List K))
    (hq : List E) : GluedOK μ (glueMid μ i r z y hy qs lam words hq) := by
  refine (gluedOK_glueT lam r.1 _ hg fun p hp ↦ ?_).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact EndToEnd.Sound.isMultiaffine_eqEval_any z _
  · exact isMultiaffine_inducedWeight _ qs _ (length_powers lam qs.length)

/-- **The final level keeps `GluedOK`**: it glues the queries' induced weight. -/
theorem gluedOK_glueFin {μ : ℕ} (i : ℕ) {r : WhirStateT × List E} (hg : GluedOK μ r.1)
    (qs : List ℕ) (lam : E) (words : List (List K)) (hq : List E) :
    GluedOK μ (glueFin μ i r qs lam words hq) := by
  refine (gluedOK_glueT lam r.1 _ hg fun p hp ↦ ?_).1
  simp only [List.nil_append, List.mem_singleton] at hp
  subst hp
  exact isMultiaffine_inducedWeight _ qs _ (length_powers lam qs.length)

/-- A fold of steps that keep the folds keeps them. -/
theorem folds_foldl {f : WhirStateT × E → E × List E × (List E → E) → WhirStateT × E}
    (hf : ∀ acc x, (f acc x).1.folds = acc.1.folds) :
    ∀ (pending : List (E × List E × (List E → E))) (acc : WhirStateT × E),
      (pending.foldl f acc).1.folds = acc.1.folds
  | [], _ => rfl
  | x :: rest, acc => by rw [List.foldl_cons, folds_foldl hf rest, hf]

theorem folds_glueFin {μ : ℕ} (i : ℕ) (r : WhirStateT × List E) (qs : List ℕ) (lam : E)
    (words : List (List K)) (hq : List E) :
    (glueFin μ i r qs lam words hq).folds = r.1.folds := by
  unfold glueFin glueT
  exact folds_foldl (fun acc x ↦ by obtain ⟨v, i, w⟩ := x; rfl) _ _

end Weights

variable {Dom : List Ev → Prop} {εmax T : ENNReal} {i : CInvB} {I : CInv}

theorem reach_grindProofOfWork {b : ℕ} (hb : b ≠ 0) {h₀ l : List Ev}
    (hl : (grindProofOfWork b).Reach h₀ l) : l = [] ∨ l = [Ev.grind b] := by
  have hp : grindProofOfWork b = grind b (ret ()) := by simp [grindProofOfWork, hb]
  rw [hp] at hl
  induction hl with
  | nil => exact .inl rfl
  | grind _ ha ih =>
    rcases ih with rfl | rfl
    · simp only [after, Option.some.injEq, VerifierProgram.grind.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      exact .inr rfl
    · simp [after] at ha
  | read _ _ ha ih | sample _ _ ha ih | commit _ _ ha _ ih | query _ ha _ ih =>
    rcases ih with rfl | rfl <;> simp [after] at ha

/-- **`readInv`, decided.** -/
theorem decides_readInv (hD : ∀ h, Dom h → ShapedHist h) (hi : CInvDecides i I) (hT : T ≤ εmax) :
    Decides Dom (readInvB i) readScalar (readInv I hT).D :=
  decides_readE fun h₀ x hd ↦ by
    simp only [commits_read]
    exact hi _ (hD h₀ hd)

/-- **`readNInv`, decided.** -/
theorem decides_readNInv (hi : CInvDecides i I) (hT : T ≤ εmax) :
    ∀ (n : ℕ) {Dom : List Ev → Prop}, (∀ h, Dom h → ShapedHist h) →
      Decides Dom (readNInvB i n) (readScalars n) (readNInv I hT n).D
  | 0, _, _ => decides_mono decides_ret
  | n + 1, _, hD => decides_mono (decides_bind' (decides_readInv hD hi hT) fun _ ↦
      decides_bind' (decides_readNInv hi hT n fun _ hd ↦ RetDom.shapedHist hD hd) fun _ ↦
        decides_mono decides_ret)

/-- **`roundPolyInv`, decided.** -/
theorem decides_roundPolyInv (hD : ∀ h, Dom h → ShapedHist h) (hi : CInvDecides i I) (σ : E)
    (hT : T ≤ εmax) :
    Decides Dom (roundPolyInvB i) (sumcheckRoundPoly 3 σ none) (roundPolyInv I σ hT).D :=
  decides_bind' (decides_readInv hD hi hT) fun _ ↦
    decides_bind' (decides_readNInv hi hT 1 fun _ hd ↦ RetDom.shapedHist hD hd) fun _ ↦
      decides_mono decides_ret

/-- **`grindInv`, decided.** -/
theorem decides_grindInv (hD : ∀ h, Dom h → ShapedHist h) (hi : CInvDecides i I) {b : ℕ}
    (hb : b ≠ 0) (hT : (2 : ENNReal)⁻¹ ^ b * T ≤ εmax) :
    Decides Dom (oneInvB i) (grindProofOfWork b) (grindInv I hb hT).D := by
  intro h₀ l hd hl hne
  rcases reach_grindProofOfWork hb hl with rfl | rfl
  · exact absurd rfl hne
  · show i (commits (h₀ ++ [Ev.grind b])) = true ↔ I (commits (h₀ ++ [Ev.grind b]))
    simp only [commits_grind]
    exact hi _ (hD h₀ hd)

/-- **`commitInv`, decided.** -/
theorem decides_commitInv (hD : ∀ h, Dom h → ShapedHist h) {i' : CInvB} {I' : CInv}
    (hi' : CInvDecides i' I') {ht wd : ℕ}
    (hI : ∀ cs W, I cs → PartShaped wd W → I' (cs ++ [(ht, wd, W)])) (hT : T ≤ εmax) :
    Decides Dom (oneInvB i') (readCommitment ht wd) (commitInv I I' ht wd hI hT).D :=
  decides_commitP fun h₀ W hd hW ↦
    hi' _ (shaped_snoc (hD h₀ hd) fun _ _ _ he ↦ by cases he; exact hW)

/-- **`foldRoundsSpec`, decided.** -/
theorem decides_foldRounds {μ ℓ₀ : ℕ} {w : List E → E} {i' : ℕ} {P : LevelCode} {c : Params.Cert}
    {ℓ pre : ℕ} (hP : CertOf P c) {X : CInv} {x : CInvB} (hx : CInvDecides x X)
    (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (hε : eFold P ℓ ≤ εmax) :
    ∀ (n : ℕ) (s : WhirStateT) (lf : List E), GluedOK μ s → ∀ {Dom : List Ev → Prop},
      (∀ h, Dom h → ShapedHist h) →
      Decides Dom (foldRoundsB μ ℓ₀ w i' c ℓ pre x n s lf) (foldRoundsT n s lf)
        (foldRoundsSpec μ ℓ₀ w i' P ℓ pre X hw hℓ₀ hε n s lf).D
  | 0, _, _, _, _, _ => by
    rw [foldRoundsSpec]
    exact decides_mono decides_ret
  | n + 1, s, lf, hg, _, hD => by
    rw [foldRoundsSpec, foldRoundsB]
    refine decides_mono (decides_bind' (decides_sampleE fun h₀ ch hd ↦ ?_) fun ch ↦ ?_)
    · rw [commits_sample]
      simp only [Bool.and_eq_true, decide_eq_true_eq, foldMidB_iff hP hg, hx _ (hD h₀ hd)]
    · refine decides_bind' (decides_roundPolyInv (fun _ hd ↦ RetDom.shapedHist hD hd)
        (fun cs hcs ↦ by
          simp only [Bool.and_eq_true, decide_eq_true_eq, foldMidB_iff hP hg, hx cs hcs])
        _ _) fun quad ↦ ?_
      exact decides_mono (decides_foldRounds hP hx hw hℓ₀ hε n _ _
        (gluedOK_fold hg (by rfl) (by simp))
        fun _ hd ↦ RetDom.shapedHist (fun _ hd' ↦ RetDom.shapedHist hD hd') hd)

/-- **`tailSpec`, decided.** -/
theorem decides_tail {ℓ₀ : ℕ} {w : List E → E} (s : WhirStateT) (res : List E)
    (hεT : eTail ≤ εmax) :
    ∀ (n : ℕ) (τ : List E) (target : E) (quad : List E),
      (0 < n → IsMultiaffine (τ.length + n) (runW w ℓ₀ s)) → ∀ {Dom : List Ev → Prop},
      (∀ h, Dom h → ShapedHist h) →
      Decides Dom (tailB ℓ₀ w s res n τ target quad) (tailRoundsT n target quad)
        (tailSpec ℓ₀ w s res hεT n τ target quad).D
  | 0, _, _, _, _, _, _ => by
    rw [tailSpec]
    exact decides_mono decides_ret
  | n + 1, τ, target, quad, hma, _, hD => by
    have hma' : IsMultiaffine (τ.length + 1 + n) (runW w ℓ₀ s) := by
      rw [show τ.length + 1 + n = τ.length + (n + 1) by omega]; exact hma (by omega)
    rw [tailSpec, tailB]
    refine decides_mono (decides_bind' (decides_sampleE fun _ _ _ ↦
      tailMidB_iff _ _ _ _ _ _ _ _ hma') fun ch ↦ ?_)
    refine decides_ite (fun _ ↦ decides_mono decides_ret) fun _ ↦ ?_
    refine decides_bind' (decides_roundPolyInv (fun _ hd ↦ RetDom.shapedHist hD hd)
      (fun _ _ ↦ tailMidB_iff _ _ _ _ _ _ _ _ hma') _ _) fun quad' ↦ ?_
    exact decides_bind' (decides_mono (decides_tail s res hεT n _ _ _
      (fun _ ↦ by rw [List.length_append, List.length_singleton,
        show τ.length + 1 + n = τ.length + (n + 1) by omega]; exact hma (by omega))
      fun _ hd ↦ RetDom.shapedHist (fun _ hd' ↦ RetDom.shapedHist hD hd') hd)) fun _ ↦
      decides_mono decides_ret

section Level

variable {μ ℓ₀ : ℕ} {w : List E → E} {i' : ℕ} {P P' : LevelCode} {c c' : Params.Cert}
  (hP : CertOf P c) (hP' : CertOf P' c') {level next : Whir.Level} {rest : List Whir.Level}
  {pre : ℕ}

theorem shaped_reach {α : Type} {p : VerifierProgram α} {h₀ l : List Ev}
    (hD : ∀ h, Dom h → ShapedHist h) (hd : Dom h₀) (hl : p.Reach h₀ l) :
    ∀ x ∈ commits (h₀ ++ l), PartShaped x.2.1 x.2.2 :=
  shapedHist_of_reach hl (hD h₀ hd)

include hP hP'

/-- **`midQuerySpec`, decided.** -/
theorem decides_midQuery (H : MidHyp μ ℓ₀ w P P' level next pre)
    (hQlt : eQuery P P' level.queries < 1)
    {K : ∀ s', Spec (whirLevelsT μ ℓ₀ w (i' + 1) (next :: rest) s')
      (fun h ↦ LevelPre μ ℓ₀ w (i' + 1) P' next.fold (pre + level.fold) s' (commits h))
      (fun _ _ ↦ False) εmax εmax 0}
    {dK : WhirStateT → List Ev → List Ev → Bool}
    (hK : ∀ s', GluedOK μ s' → ∀ {Dom : List Ev → Prop}, (∀ h, Dom h → ShapedHist h) →
      Decides Dom (dK s') (whirLevelsT μ ℓ₀ w (i' + 1) (next :: rest) s') (K s').D)
    (r : WhirStateT × List E) (hg : GluedOK μ r.1) (z : List E) (y : E) (hy : List E)
    (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom (midQueryB μ ℓ₀ w i' c c' level next pre dK r z y hy)
      ((queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i').bind fun g ↦
        midFinish μ ℓ₀ w i' next rest r z y hy g.1 g.2.1 g.2.2)
      (midQuerySpec H hQlt K r z y hy).D := by
  unfold midQuerySpec midQueryB
  refine decides_bind' (decides_mono ?_) fun g ↦ ?_
  · exact decides_noMoveD (Post := fun g h ↦
      GlueC μ ℓ₀ w i' P P' level.fold next.fold pre r z y hy g (commits h))
      fun h₀ l g hd hl _ ↦ glueCB_iff hP hP' hg z y hy g (shaped_reach hD hd hl)
  · refine decides_bind' (decides_roundPolyInv (fun _ hd ↦ RetDom.shapedHist hD hd)
      (fun cs hcs ↦ glueCB_iff hP hP' hg z y hy g hcs) _ _) fun hq ↦ ?_
    exact decides_mono (hK _ (gluedOK_glueMid i' hg _ _ _ _ _ _ _)
      fun _ hd ↦ RetDom.shapedHist (fun _ hd' ↦ RetDom.shapedHist hD hd') hd)

/-- **`midTailSpec`, decided.** -/
theorem decides_midTail (H : MidHyp μ ℓ₀ w P P' level next pre)
    (hεO : eOod P' P.κ ≤ εmax) (hOlt : eOod P' P.κ < 1) (hQlt : eQuery P P' level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQuery P P' level.queries ≤ εmax)
    {K : ∀ s', Spec (whirLevelsT μ ℓ₀ w (i' + 1) (next :: rest) s')
      (fun h ↦ LevelPre μ ℓ₀ w (i' + 1) P' next.fold (pre + level.fold) s' (commits h))
      (fun _ _ ↦ False) εmax εmax 0}
    {dK : WhirStateT → List Ev → List Ev → Bool}
    (hK : ∀ s', GluedOK μ s' → ∀ {Dom : List Ev → Prop}, (∀ h, Dom h → ShapedHist h) →
      Decides Dom (dK s') (whirLevelsT μ ℓ₀ w (i' + 1) (next :: rest) s') (K s').D)
    (r : WhirStateT × List E) (hg : GluedOK μ r.1) (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom (midTailB μ ℓ₀ w i' c c' level next pre dK r) (midTail μ ℓ₀ w i' level next rest r)
      (midTailSpec H hεO hOlt hQlt hεQ K r).D := by
  unfold midTailSpec midTailB
  have hD1 : ∀ {β : Type} {p : VerifierProgram β} {a : β} {Dom' : List Ev → Prop},
      (∀ h, Dom' h → ShapedHist h) → ∀ h, RetDom Dom' p a h → ShapedHist h :=
    fun hD' _ hd ↦ RetDom.shapedHist hD' hd
  refine decides_bind' (decides_commitInv hD (fun cs hcs ↦ midCB_iff hP hP' hg hcs) _ _) fun _ ↦ ?_
  refine decides_bind' (decides_mono ?_) fun z ↦ ?_
  · exact decides_noMoveD (Post := fun z h ↦
      OodC μ ℓ₀ w i' P P' level.fold next.fold pre r z (commits h)) fun h₀ l z hd hl _ ↦
      oodCB_iff hP hP' hg z (shaped_reach (hD1 hD) hd hl)
  refine decides_bind' (decides_readInv (hD1 (hD1 hD)) (fun cs hcs ↦ oodCB_iff hP hP' hg z hcs) _)
    fun y ↦ ?_
  refine decides_bind' (decides_roundPolyInv (hD1 (hD1 (hD1 hD)))
    (fun cs hcs ↦ oodCB_iff hP hP' hg z hcs) _ _) fun hy ↦ ?_
  refine decides_bind' (decides_grindInv (hD1 (hD1 (hD1 (hD1 hD)))) (fun cs hcs ↦ by
    simp only [Bool.and_eq_true, quadOKB_iff, oodCB_iff hP hP' hg z hcs]) (by decide) _) fun _ ↦ ?_
  exact decides_congr (decides_midQuery hP hP' H hQlt hK r hg z y hy
    (hD1 (hD1 (hD1 (hD1 (hD1 hD))))))

/-- **`midSpec`, decided.** -/
theorem decides_mid (H : MidHyp μ ℓ₀ w P P' level next pre) (hεF : eFold P level.fold ≤ εmax)
    (hεO : eOod P' P.κ ≤ εmax) (hOlt : eOod P' P.κ < 1) (hQlt : eQuery P P' level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQuery P P' level.queries ≤ εmax)
    {K : ∀ s', Spec (whirLevelsT μ ℓ₀ w (i' + 1) (next :: rest) s')
      (fun h ↦ LevelPre μ ℓ₀ w (i' + 1) P' next.fold (pre + level.fold) s' (commits h))
      (fun _ _ ↦ False) εmax εmax 0}
    {dK : WhirStateT → List Ev → List Ev → Bool}
    (hK : ∀ s', GluedOK μ s' → ∀ {Dom : List Ev → Prop}, (∀ h, Dom h → ShapedHist h) →
      Decides Dom (dK s') (whirLevelsT μ ℓ₀ w (i' + 1) (next :: rest) s') (K s').D)
    (s : WhirStateT) (hg : GluedOK μ s) (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom (midB μ ℓ₀ w i' c c' level next pre dK s)
      (whirLevelsT μ ℓ₀ w i' (level :: next :: rest) s)
      (midSpec H hεF hεO hOlt hQlt hεQ K s).D := by
  unfold midSpec midB
  exact decides_congr (decides_mono (decides_bind' (decides_foldRounds hP
    (x := shapeOKB i' (c.κ + c.R) (wdOf i' level.fold))
    (fun cs hcs ↦ by rw [← hP.κ, ← hP.R]; exact shapeOKB_iff hcs) H.hw H.hℓ₀ hεF level.fold s []
    hg hD) fun r ↦ Decides.of_dom (fun _ hd ↦ gluedOK_foldRoundsT hg hd) fun hgr ↦
      decides_midTail hP hP' H hεO hOlt hQlt hεQ hK r hgr fun _ hd ↦ RetDom.shapedHist hD hd))

omit hP' in
/-- **`finQuerySpec`, decided.** -/
theorem decides_finQuery (H : FinHyp μ ℓ₀ w P level pre) (hQlt : eQueryFinal P level.queries < 1)
    (hεT : eTail ≤ εmax) (r : WhirStateT × List E) (hg : GluedOK μ r.1) (res : List E)
    (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom (finQueryB μ ℓ₀ w i' c level pre r res)
      ((queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i').bind fun g ↦
        finFinish μ ℓ₀ w i' r res g.1 g.2.1 g.2.2)
      (finQuerySpec (i := i') H hQlt hεT r res).D := by
  unfold finQuerySpec finQueryB
  refine decides_bind' (decides_mono (decides_noMoveD (Post := fun g h ↦
    GlueFinC μ ℓ₀ w i' P level.fold pre r res g (commits h))
    fun h₀ l g hd hl _ ↦ glueFinCB_iff hP hg res g (shaped_reach hD hd hl))) fun g ↦ ?_
  refine decides_bind' (decides_roundPolyInv (fun _ hd ↦ RetDom.shapedHist hD hd)
    (fun cs hcs ↦ glueFinCB_iff hP hg res g hcs) _ _) fun hq ↦ ?_
  have hf : (glueFin μ i' r g.1 g.2.1 g.2.2 hq).folds = r.1.folds := folds_glueFin _ _ _ _ _ _
  have hma : 0 < μ - r.1.folds.length → IsMultiaffine (([] : List E).length +
      (μ - r.1.folds.length)) (runW w ℓ₀ (glueFin μ i' r g.1 g.2.1 g.2.2 hq)) := fun hn ↦ by
    have := isMultiaffine_runW H.hw H.hℓ₀ _ (by rw [hf]; omega) (gluedOK_glueFin i' hg _ _ _ _)
    rw [hf] at this
    simpa using this
  exact decides_bind' (decides_mono (decides_tail _ res hεT _ [] _ _ hma
    fun _ hd ↦ RetDom.shapedHist (fun _ hd' ↦ RetDom.shapedHist hD hd') hd)) fun _ ↦
    decides_require

omit hP' in
/-- **`finTailSpec`, decided.** -/
theorem decides_finTail (H : FinHyp μ ℓ₀ w P level pre) (hQlt : eQueryFinal P level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQueryFinal P level.queries ≤ εmax)
    (hεT : eTail ≤ εmax) (r : WhirStateT × List E) (hg : GluedOK μ r.1)
    (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom (finTailB μ ℓ₀ w i' c level pre r) (finTail μ ℓ₀ w i' level r)
      (finTailSpec (i := i') H hQlt hεQ hεT r).D := by
  unfold finTailSpec finTailB
  refine decides_bind' (decides_readNInv (fun cs hcs ↦ afterFoldB_iff hP hg hcs) _ _ hD)
    fun res ↦ ?_
  refine decides_bind' (decides_grindInv (fun _ hd ↦ RetDom.shapedHist hD hd) (fun cs hcs ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, afterFoldB_iff hP hg hcs]) (by decide) _)
    fun _ ↦ ?_
  exact decides_congr (decides_finQuery hP H hQlt hεT r hg res
    fun _ hd ↦ RetDom.shapedHist (fun _ hd' ↦ RetDom.shapedHist hD hd') hd)

omit hP' in
/-- **`finSpec`, decided.** -/
theorem decides_fin (H : FinHyp μ ℓ₀ w P level pre) (hεF : eFold P level.fold ≤ εmax)
    (hQlt : eQueryFinal P level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQueryFinal P level.queries ≤ εmax)
    (hεT : eTail ≤ εmax) (s : WhirStateT) (hg : GluedOK μ s) (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom (finB μ ℓ₀ w i' c level pre s) (whirLevelsT μ ℓ₀ w i' [level] s)
      (finSpec (i := i') H hεF hQlt hεQ hεT s).D := by
  unfold finSpec finB
  exact decides_congr (decides_mono (decides_bind' (decides_foldRounds hP
    (x := shapeOKB i' (c.κ + c.R) (wdOf i' level.fold))
    (fun cs hcs ↦ by rw [← hP.κ, ← hP.R]; exact shapeOKB_iff hcs) H.hw H.hℓ₀ hεF level.fold s []
    hg hD) fun r ↦ Decides.of_dom (fun _ hd ↦ gluedOK_foldRoundsT hg hd) fun hgr ↦
      decides_finTail hP H hQlt hεQ hεT r hgr fun _ hd ↦ RetDom.shapedHist hD hd))

end Level

/-- **`levelsSpec`, decided**, every level's code certified. -/
theorem decides_levels {μ ℓ₀ : ℕ} {w : List E → E} {codes : ℕ → LevelCode}
    {cert : ℕ → Params.Cert} (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) :
    ∀ (levels : List Whir.Level) (i pre : ℕ) (hA : LadderArith μ codes i pre levels)
      (hε : levelEps codes i levels ≤ εmax) (s : WhirStateT), GluedOK μ s → ∀ {Dom : List Ev → Prop},
      (∀ k < levels.length, CertOf (codes (i + k)) (cert (i + k))) →
      (∀ h, Dom h → ShapedHist h) →
      Decides Dom (levelsB μ ℓ₀ w cert levels i pre s) (whirLevelsT μ ℓ₀ w i levels s)
        (levelsSpec hw hℓ₀ levels i pre hA hε s).D
  | [], _, _, _, _, _, _, _, _, _ => by
    rw [levelsSpec]
    exact decides_mono decides_fail
  | [level], i, pre, hA, hε, s, hg, _, hc, hD => by
    rw [levelsSpec, levelsB]
    exact decides_fin (by simpa using hc 0 (by simp)) _ _ _ _ _ s hg hD
  | level :: next :: rest, i, pre, hA, hε, s, hg, _, hc, hD => by
    rw [levelsSpec, levelsB]
    exact decides_mid (by simpa using hc 0 (by simp)) (by simpa using hc 1 (by simp)) _ _ _ _ _ _
      (fun s' hgs' _ hD' ↦ decides_levels hw hℓ₀ (next :: rest) (i + 1) (pre + level.fold) _ _ s'
        hgs' (fun k hk ↦ by
          have := hc (k + 1) (by simp at hk ⊢; omega)
          rwa [show i + (k + 1) = i + 1 + k by omega] at this) hD') s hg hD

theorem decides_anyT {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {L T : ENNReal}
    {S : Spec p Pre (fun _ _ ↦ False) εmax L T} {d : List Ev → List Ev → Bool}
    (hS : Decides Dom d p S.D) (T' : ENNReal) : Decides Dom d p (anyT S T').D :=
  hS

theorem whirB_eq {μ R : ℕ} {w : List E → E} {t : E} {level : Whir.Level}
    {rest : List Whir.Level} (hc : Whir.ladder μ R = some (level :: rest)) :
    whirB μ w R t = bindB (sumcheckRoundPoly 3 t none) (roundPolyInvB (whirPreB μ w R t))
      fun quad ↦ levelsB μ laneBits w (Params.certOf μ R) (level :: rest) 0 0 ⟨t, quad, [], []⟩ := by
  unfold whirB
  rw [hc]

/-- **`whirSpec`, decided**, every level's code certified. -/
theorem decides_whir {μ R : ℕ} {codes : ℕ → LevelCode} {t : E} {w : List E → E}
    {level : Whir.Level} {rest : List Whir.Level} (hc : Whir.ladder μ R = some (level :: rest))
    (hℓ : level.fold = laneBits) (hμ : laneBits ≤ μ) (hκ₀ : (codes 0).κ = μ - laneBits)
    (hR₀ : (codes 0).R = R) (hw : IsMultiaffine μ w) (hA : LadderArith μ codes 0 0 (level :: rest))
    (hε : whirEps codes (level :: rest) ≤ εmax) (T : ENNReal) (hwA : Whir.Admissible μ R)
    (hthr : (codes 0).thr = EndToEnd.Sound.thrOf μ R)
    (hcert : ∀ k < (level :: rest).length, CertOf (codes k) (Params.certOf μ R k))
    (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom (whirB μ w R t) (verifyWhirT μ R t w)
      (whirSpec (codes := codes) (t := t) hc hℓ hμ hκ₀ hR₀ hw hA hε T).D := by
  rw [whirB_eq hc]
  unfold whirSpec
  refine decides_anyT (decides_congr (decides_bind' (decides_roundPolyInv hD
    (fun cs hcs ↦ whirPreB_iff hwA hκ₀ hR₀ hthr w t hcs) _ _) fun quad ↦ ?_)) T
  exact decides_mono (decides_levels hw hμ (level :: rest) 0 0 hA hε _
    (fun c hc ↦ absurd hc (by simp)) (fun k hk ↦ by simpa using hcert k hk)
    fun _ hd ↦ RetDom.shapedHist hD hd)

/-- **`stackedSpec`, decided**, every level's code certified, from a source `pc` listing the
candidates. -/
theorem decides_stacked {μ R : ℕ} {codes : ℕ → LevelCode} {level : Whir.Level}
    {rest : List Whir.Level} {pc : Word → List (Column μ)}
    (hpc : ∀ W q, q ∈ pc W ↔ q ∈ EndToEnd.Candidates μ R (EndToEnd.Sound.thrOf μ R) W)
    (claims : List StackClaim) (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1)
    (hc : Whir.ladder μ R = some (level :: rest)) (hℓ : level.fold = laneBits) (hμ : laneBits ≤ μ)
    (hκ₀ : (codes 0).κ = μ - laneBits) (hR₀ : (codes 0).R = R)
    (hA : LadderArith μ codes 0 0 (level :: rest)) (hε : whirEps codes (level :: rest) ≤ εmax)
    (T : ENNReal) (hwA : Whir.Admissible μ R) (hthr : (codes 0).thr = EndToEnd.Sound.thrOf μ R)
    (hcert : ∀ k < (level :: rest).length, CertOf (codes k) (Params.certOf μ R k))
    (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom
      (stackedWithB μ R claims pc fun ρ ↦ whirB μ (batchedW claims ρ) R (batchedT claims ρ))
      (verifyStackedOpening μ R claims) (stackedSpec claims hcl hc hℓ hμ hκ₀ hR₀ hA hε T).D := by
  unfold stackedSpec stackedWithB
  exact decides_anyT (decides_congr (decides_mono (decides_bind (decides_sampleE fun h₀ ρ hd ↦ by
    rw [commits_sample]
    exact whirPreWithB_iff hpc hκ₀ hR₀ hthr _ _ (hD h₀ hd)) fun ρ ↦
    decides_whir hc hℓ hμ hκ₀ hR₀ _ hA hε 0 hwA hthr hcert fun _ hd ↦ RetDom.shapedHist hD hd))) T

/-- A checked ladder's certificates check. -/
theorem chkLevels_ok {B μ : ℕ} {cs : ℕ → Params.Cert} :
    ∀ (levels : List Whir.Level) (i pre : ℕ), Params.chkLevels B μ cs i pre levels = true →
      ∀ k < levels.length, (cs (i + k)).OK
  | [], _, _, _, k, hk => absurd hk (by simp)
  | [_], i, _, h, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    exact Params.chkLevels_head h
  | l :: l' :: rest, i, pre, h, k, hk => by
    cases k with
    | zero => exact Params.chkLevels_head h
    | succ k =>
      have h' : Params.chkLevels B μ cs (i + 1) (pre + l.fold) (l' :: rest) = true := by
        simp only [Params.chkLevels, Bool.and_eq_true] at h
        exact h.2
      have := chkLevels_ok (l' :: rest) (i + 1) (pre + l.fold) h' k (by simp at hk ⊢; omega)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

/-- **The deployed codes are their certificates'**, along the ladder of an admissible shape. -/
theorem deployed_certs {μ R : ℕ} (hw : Whir.Admissible μ R) {level : Whir.Level}
    {rest : List Whir.Level} (hc : Whir.ladder μ R = some (level :: rest)) :
    ∀ k < (level :: rest).length,
      CertOf (Params.deployedCodes μ R k) (Params.certOf μ R k) := by
  have hμ : μ < 31 := by have := hw.2.1; unfold Whir.maxLogStack at this; omega
  have hR : R < 5 := by have := hw.2.2.2; omega
  have hok := Params.shapeOK_all μ hμ R hR hw
  rw [Params.shapeOK, hc, Bool.and_eq_true] at hok
  intro k hk
  have hk' := chkLevels_ok _ 0 0 hok.1 k hk
  rw [Nat.zero_add] at hk'
  have he : Params.deployedCodes μ R k = (Params.certOf μ R k).toCode hk' :=
    Params.mkCode_eq hk'
  rw [he]
  exact ⟨rfl, rfl, certThr_eq _ hk'⟩

/-- **`stackedGen`, decided**, from a source `pc` listing the candidates. -/
theorem decides_stackedGen {μ R : ℕ} (hw : Whir.Admissible μ R) {pc : Word → List (Column μ)}
    (hpc : ∀ W q, q ∈ pc W ↔ q ∈ EndToEnd.Candidates μ R (EndToEnd.Sound.thrOf μ R) W)
    (claims : List StackClaim) (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1)
    (hD : ∀ h, Dom h → ShapedHist h) :
    Decides Dom
      (stackedWithB μ R claims pc fun ρ ↦ whirB μ (batchedW claims ρ) R (batchedT claims ρ))
      (verifyStackedOpening μ R claims) (EndToEnd.Sound.stackedGen hw claims hcl).D := by
  unfold EndToEnd.Sound.stackedGen
  exact decides_stacked hpc claims hcl _ _ _ _ _ _ _ 0 hw rfl
    (deployed_certs hw (Whir.Complete.exists_ladder hw).choose_spec.choose_spec.1) hD

/-- **`stackedPart`, decided**, when ring switching's claim is multilinear, from a source listing
the candidates and with the WHIR opening as the tail. -/
theorem decides_stackedPart {prog : LeanIsaProgram} {cands : CandSource prog}
    (hc : ListsStacks prog cands) {s : Sizes} {ρ : ℕ}
    (hw : Whir.Admissible (verifierLayout prog s).stackLog ρ) (cl : List ColumnClaim)
    (y : E × (List E → E)) (hD : ∀ h, Dom h → ShapedHist h)
    (hm : IsMultilinearFn (verifierLayout prog s).stackLog
      (ringSwitchClaim (verifierLayout prog s) y.1 y.2).1) :
    Decides Dom (stackedWithB (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y)
        (cands s ρ) (whirTail prog s ρ cl y))
      (verifyStackedOpening (verifierLayout prog s).stackLog ρ (stackClaims prog s cl y))
      (EndToEnd.Sound.stackedPart (prog := prog) (s := s) (ρ := ρ) hw cl y).D := by
  unfold EndToEnd.Sound.stackedPart
  split
  · exact decides_mono (decides_stackedGen hw (hc s ρ hw) _ _ hD)
  · contradiction

/-- **The stacked opening after ring switching is decided**, from a source listing the
candidates, with the WHIR opening as the tail. -/
theorem stackedDecides {prog : LeanIsaProgram} {cands : CandSource prog}
    (hc : ListsStacks prog cands) :
    StackedDecides prog fun s ρ cl y ↦ stackedWithB (verifierLayout prog s).stackLog ρ
      (stackClaims prog s cl y) (cands s ρ) (whirTail prog s ρ cl y) :=
  fun _ _ hw cl y _ hD hm ↦ decides_stackedPart hc hw cl y hD hm

end
end Recursion.Doom
