/-
  Recursion.Seg.FormGeneric

  The executable dooms of the generic phases, as conjunctions over a list when their relations are.
-/

module

public import Recursion.Seg.Form

/-!
# The generic phases as conjunctions over a list

The dooms of `RecursionStatement/Doom/Bus.lean`, `Table.lean` and `Keccak.lean` that take their
relations or predicates as arguments (the wire's sumcheck, the GKR walk, the table's terms, the
reads and challenges of the Keccak reduction) are conjunctions over a list `L` inside a history `H`
when the relations they test are (`formD_wireSumcheckB`, `formD_gkrLayersB`, `formD_tableTermsB`,
`formD_doomSampleNB`, ...). Each is proved by the induction that defines the doom.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Recursion.Doom CompPoly

@[expose] public section

variable {Θ γ : Type} {L : Θ → List γ} {H : List Ev}

/-! ## Reads -/

theorem formD_readNB {P : Θ → List Ev → Bool} (hP : FormH L H P) :
    ∀ n, FormD L H fun θ ↦ readNB (P θ) n
  | 0 => formD_noneB
  | n + 1 => by
    unfold readNB
    refine formD_bindB _ (formD_readB fun _ ↦ hP) fun _ _ ↦ ?_
    exact formD_bindB _ (formD_readNB hP n) fun _ _ ↦ formD_noneB

/-! ## The wire's sumcheck -/

section Sumcheck

variable {I : M3Instance} (cl : Word → List (∀ i, TheOracle I i)) {X : Type} (d : ℕ)
  {rel : Θ → (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Bool}

theorem formD_wireRoundPolyB (hrel : ∀ j s, FormH L H fun θ ↦ hdoomB cl (rel θ j) s) (j : ℕ)
    (s : SumcheckRound.Stmt X E j) (eq : Option E) :
    FormD L H fun θ ↦ wireRoundPolyB cl d (rel θ) j s eq := by
  cases eq
  · exact formD_bindB _ (formD_readB fun _ ↦ hrel j s) fun _ _ ↦
      formD_bindB _ (formD_readNB (hrel j s) _) fun _ _ ↦ formD_noneB
  · exact formD_bindB _ (formD_readNB (hrel j s) _) fun _ _ ↦ formD_noneB

theorem formD_roundChallengeB (hrel : ∀ j s, FormH L H fun θ ↦ hdoomB cl (rel θ j) s) (j : ℕ)
    (s : SumcheckRound.Stmt X E j) (msg : List E) :
    FormD L H fun θ ↦ roundChallengeB cl (rel θ) j s msg :=
  formD_sampleB fun _ ↦ hrel _ _

theorem formH_sumcheckPostB (hrel : ∀ j s, FormH L H fun θ ↦ hdoomB cl (rel θ j) s) (x : X)
    (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) :
    FormH L H fun θ ↦ sumcheckPostB cl (rel θ) x m cv r :=
  fun h hh ↦ ((allForm_const _).and (hrel _ _ h hh)).congr fun _ ↦ rfl

theorem formD_wireSumcheckB (hrel : ∀ j s, FormH L H fun θ ↦ hdoomB cl (rel θ j) s) (x : X)
    (m : ℕ) : ∀ (eqs : List (Option E)) (j : ℕ) (cv : Vector E j) (claim : E),
      FormD L H fun θ ↦ wireSumcheckB cl d (rel θ) x m eqs j cv claim
  | [], _, _, _ => formD_noneB
  | eq :: eqs, j, cv, claim => by
    unfold wireSumcheckB
    refine formD_bindB _ (formD_wireRoundPolyB cl d hrel _ _ _) fun msg _ ↦ ?_
    refine formD_bindB _ (formD_roundChallengeB cl hrel _ _ _) fun c _ ↦ ?_
    exact formD_bindB _ (formD_wireSumcheckB hrel x m eqs (j + 1) _ _) fun _ _ ↦ formD_noneB

end Sumcheck

/-! ## The GKR walk -/

section Gkr

variable {I : M3Instance} (cl : Word → List (∀ i, TheOracle I i)) {X : Type} {μ : ℕ}
  (leaves : Θ → X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : Θ → X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
  (data : X)

/-- The relations the step `n m h` of the walk tests, as conjunctions over `L`. -/
structure StepForms (n m : ℕ) (h : m + n = μ) : Prop where
  rel : ∀ j x, FormH L H fun θ ↦ hdoomB cl
    (memB (SumcheckRound.rel (Gkr.familyT 3 μ (leaves θ) (riders θ) (ρOf n) m
      (trackOf (riders θ) n m h)) j)) x
  child : ∀ i x, FormH L H fun θ ↦ hdoomB cl
    (memB (Gkr.childRelT 3 μ (leaves θ) (riders θ) (ρOf n) m (trackOf (riders θ) n m h) i)) x

variable {cl leaves riders}

theorem formD_interpB {n m : ℕ} {h : m + n = μ} (hs : StepForms (L := L) (H := H) cl leaves riders n m h)
    (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E (ρOf n)))) :
    ∀ (k i : ℕ) (pre : Vector E i),
      FormD L H fun θ ↦ interpB cl (leaves θ) (riders θ) (trackOf (riders θ) n m h) base k i pre
  | 0, _, _ => formD_noneB
  | k + 1, i, pre => by
    unfold interpB
    exact formD_bindB _ (formD_sampleB fun c ↦ hs.child _ _) fun c _ ↦
      formD_bindB _ (formD_interpB hs base k (i + 1) (pre.push c)) fun _ _ ↦ formD_noneB

theorem formD_walkStepB {n m : ℕ} {h : m + n = μ}
    (hs : StepForms (L := L) (H := H) cl leaves riders n m h) (s : GkrState) :
    FormD L H fun θ ↦ walkStepB cl (leaves θ) (riders θ) data n m h s := by
  unfold walkStepB stepB
  refine FormD.ite _ ?_ (formD_const _)
  refine formD_bindB _ (formD_sampleB fun c ↦ hs.rel _ _) fun combiner _ ↦ ?_
  refine formD_bindB _ (formD_wireSumcheckB cl _ (fun j x ↦ hs.rel j x) _ _ _ _ _ _)
    fun r _ ↦ ?_
  have hP0 := formH_sumcheckPostB cl (fun j x ↦ hs.rel j x) (layerStmtOf data m s, combiner) m
    #v[] r
  refine formD_bindB _ (formD_readNB hP0 _) fun child0 _ ↦ ?_
  have hP1 := (formH_const (L := L) (H := H) fun _ ↦
    decide (child0.length = 2 ^ ρOf n - 1 + 1)).and hP0
  refine formD_bindB _ (formD_readNB hP1 _) fun child1 _ ↦ ?_
  have hP2 := (formH_const (L := L) (H := H) fun _ ↦
    decide (child1.length = 2 ^ ρOf n - 1 + 1)).and hP1
  refine formD_bindB _ (formD_readNB hP2 _) fun child2 _ ↦ ?_
  refine FormD.ite _ ?_ (formD_const _)
  refine formD_bindB _ formD_noneB fun _ _ ↦ ?_
  exact formD_bindB _ (formD_interpB hs _ _ _ _) fun _ _ ↦ formD_noneB

theorem formD_gkrLayersB (hs : ∀ n m h, StepForms (L := L) (H := H) cl leaves riders n m h) :
    ∀ (n m : ℕ) (h : m + n = μ) (s : GkrState),
      FormD L H fun θ ↦ gkrLayersB cl (leaves θ) (riders θ) data n m h s
  | 0, _, _, _ => formD_noneB
  | 1, m, h, s => by
    unfold gkrLayersB
    exact formD_bindB _ (formD_walkStepB data (hs _ _ _) s) fun s' _ ↦
      formD_gkrLayersB hs 0 (m + 1) (by omega) s'
  | n + 2, m, h, s => by
    unfold gkrLayersB
    refine FormD.ite _ ?_ ?_
    · exact formD_bindB _ (formD_walkStepB data (hs _ _ _) s) fun s' _ ↦
        formD_gkrLayersB hs (n + 1) (m + 1) (by omega) s'
    · exact formD_bindB _ (formD_walkStepB data (hs _ _ _) s) fun s' _ ↦
        formD_gkrLayersB hs n (m + 2) (by omega) s'

end Gkr

/-! ## The table's terms -/

theorem formD_tableTermsB {P : Θ → List Ev → Bool} :
    ∀ (rows : List (Table × ℕ × List Form × E)), FormH L H P →
      FormD L H fun θ ↦ tableTermsB (P θ) rows
  | [], _ => formD_noneB
  | (table, _, _, _) :: rest, hP => by
    unfold tableTermsB
    exact formD_bindB _ (formD_readNB hP _) fun evaluations _ ↦
      formD_tableTermsB rest ((formH_const _).and hP)

/-! ## The Keccak reduction's reads and challenges -/

section Keccak

variable {β : Type} (cl : List Ev → List β)

/-- `doomedB` over a list source of the first word's candidates, a conjunction over `L` wherever
the first word of `H` gives one. -/
theorem formH_doomedB {cands : Word → List β} (hcl : cl = firstCandsWith cands) {a : Θ → β → Bool}
    (ha : ∀ W, firstWord H = some W → AllForm L fun θ ↦ (cands W).all fun q ↦ !a θ q) :
    FormH L H fun θ ↦ doomedB cl (a θ) := by
  subst hcl
  exact formH_firstCandsWith cands (fun θ q ↦ !a θ q) ha

variable {cl}

theorem formD_doomReadNB {a : Θ → β → Bool} (ha : FormH L H fun θ ↦ doomedB cl (a θ)) :
    ∀ n, FormD L H fun θ ↦ doomReadNB cl (a θ) n
  | 0 => by
    unfold doomReadNB
    exact formD_bindB _ (formD_readB fun _ ↦ ha) fun _ _ ↦ formD_noneB
  | n + 1 => by
    unfold doomReadNB
    exact formD_bindB _ (formD_readB fun _ ↦ ha) fun _ _ ↦
      formD_bindB _ (formD_doomReadNB ha n) fun _ _ ↦ formD_noneB

theorem formD_doomSampleNB {a : Θ → List E → β → Bool}
    (ha : ∀ acc, FormH L H fun θ ↦ doomedB cl (a θ acc)) :
    ∀ (n : ℕ) (acc : List E), FormD L H fun θ ↦ doomSampleNB cl (a θ) n acc
  | 0, _ => formD_noneB
  | n + 1, acc => by
    unfold doomSampleNB doomSampleB
    exact formD_bindB _ (formD_sampleB fun c ↦ ha (acc ++ [c])) fun c _ ↦
      formD_bindB _ (formD_doomSampleNB ha n (acc ++ [c])) fun _ _ ↦ formD_noneB

end Keccak

end
end Recursion.Seg
