/-
  Recursion.Count.Doom.BusCost

  The counted bus phase and table sumcheck within their constants.
-/

module

public import Recursion.Count.Doom.Bus
public import Recursion.Count.Doom.Within

/-!
# The bus phase's steps

Over candidates within `Cl` steps and at most `M` (`CandsWithin`), the relation asked at the
history's first word is within `Λ = N + Cl + 2M + 3` (`hdoomB_le`), and each definition of
`RecursionStatement/Count/Doom/Bus.lean` is within `Λ + j·S`, `S = 3N + 4`, for a `j` read off
its nesting; a recursion through a sequence that reads an event keeps its constant
(`bindB_le_consumes`). The table sumcheck's terms carry a property that grows by a test per
table, at most `6` tables.
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open LeanVM.Protocol.LeanIsa CompPoly Recursion.Doom
open Recursion.Counted

@[expose] public section

variable {N Lw : ℕ}

theorem readNB_le {P : List Ev → Counted Bool} {Pc : ℕ} (hP : PredWithin N Lw Pc P) :
    ∀ n, Within N Lw (Pc + 2 * (3 * N + 4)) (Steps.readNB P n)
  | 0 => noneB_le (by omega)
  | n + 1 => by
    unfold Steps.readNB
    refine bindB_le_consumes consumes_readScalar
      (readB_le (fun _ ↦ hP) (le_refl _)) (fun _ ↦ bindB_le (C := Pc + 3 * (3 * N + 4))
        (readNB_le hP n) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) ?_ ?_
    · omega
    · unfold doomK; omega

section Sumcheck

variable {I : M3Instance} {cl : Word → Counted (List (∀ i, TheOracle I i))} {Cl M : ℕ}
  (hcl : CandsWithin Lw Cl M cl) {X : Type} (d : ℕ)
  (rel : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Bool)

include hcl

theorem wireRoundPolyB_le (j : ℕ) (s : SumcheckRound.Stmt X E j) (eq : Option E) :
    Within N Lw (N + Cl + 2 * M + 3 + 3 * (3 * N + 4)) (Steps.wireRoundPolyB cl d rel j s eq) := by
  have hd := hdoomB_le (N := N) hcl (rel j) s
  cases eq with
  | none =>
    refine bindB_le_consumes consumes_readScalar (readB_le (fun _ ↦ hd) (le_refl _))
      (fun _ ↦ bindB_le (C := N + Cl + 2 * M + 3 + 3 * (3 * N + 4)) (readNB_le hd _)
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) ?_
    unfold doomK; omega
  | some _ =>
    exact bindB_le (readNB_le hd _) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)

theorem roundChallengeB_le (j : ℕ) (s : SumcheckRound.Stmt X E j) (msg : List E) :
    Within N Lw (N + Cl + 2 * M + 3 + (3 * N + 4)) (Steps.roundChallengeB cl rel j s msg) :=
  sampleB_le (fun _ ↦ hdoomB_le (N := N) hcl _ _) (by omega)

theorem sumcheckPostB_le (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) :
    PredWithin N Lw (N + Cl + 2 * M + 5) (Steps.sumcheckPostB cl rel x m cv r) := fun h hg ↦ by
  have := hdoomB_le hcl (rel m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h hg
  have := andThen_steps_le 1 (decide (j + r.1.length = m))
    (Steps.hdoomB cl (rel m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h)
  unfold Steps.sumcheckPostB
  omega

theorem wireSumcheckB_le (x : X) (m : ℕ) :
    ∀ (eqs : List (Option E)) (j : ℕ) (cv : Vector E j) (claim : E),
      Within N Lw (N + Cl + 2 * M + 3 + 5 * (3 * N + 4))
        (Steps.wireSumcheckB cl d rel x m eqs j cv claim)
  | [], _, _, _ => noneB_le (by omega)
  | eq :: eqs, j, cv, claim => by
    unfold Steps.wireSumcheckB
    refine bindB_le (C₂ := N + Cl + 2 * M + 3 + 4 * (3 * N + 4))
      (wireRoundPolyB_le hcl d rel j _ eq) (fun msg ↦ ?_) (by omega) (by omega)
    refine bindB_le_consumes consumes_sampleChallenge (roundChallengeB_le hcl rel j _ msg)
      (fun c ↦ bindB_le (C := N + Cl + 2 * M + 3 + 6 * (3 * N + 4))
        (wireSumcheckB_le x m eqs (j + 1) (cv.push c) (polyEval msg c))
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) ?_
    unfold doomK; omega

end Sumcheck

section Gkr

variable {I : M3Instance} {cl : Word → Counted (List (∀ i, TheOracle I i))} {Cl M : ℕ}
  (hcl : CandsWithin Lw Cl M cl) {X : Type} {μ : ℕ}
  (leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ)
  (riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))

include hcl

section Track

variable {ρ m : ℕ} (T : Gkr.RiderTrack μ riders ρ m)

theorem interpB_le [∀ x o χ i u, Decidable (T.invU x o χ i u)]
    (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ))) :
    ∀ (n i : ℕ) (pre : Vector E i), Within N Lw (N + Cl + 2 * M + 3 + 2 * (3 * N + 4))
      (Steps.interpB cl leaves riders T base n i pre)
  | 0, _, _ => noneB_le (by omega)
  | n + 1, i, pre => by
    unfold Steps.interpB
    refine bindB_le_consumes consumes_sampleChallenge
      (sampleB_le (C := N + Cl + 2 * M + 3 + (3 * N + 4)) (fun _ ↦ hdoomB_le (N := N) hcl _ _)
        (by omega))
      (fun c ↦ bindB_le (C := N + Cl + 2 * M + 3 + 3 * (3 * N + 4))
        (interpB_le base n (i + 1) (pre.push c)) (fun _ ↦ noneB_le (le_refl 1))
        (by omega) (by omega)) (by omega) ?_
    unfold doomK; omega

variable [∀ x o j v, Decidable (T.inv x o j v)] [∀ x o χ i u, Decidable (T.invU x o χ i u)]
  (data : X)

theorem stepB_le (s : GkrState) :
    Within N Lw (N + Cl + 2 * M + 3 + 10 * (3 * N + 4))
      (Steps.stepB cl leaves riders T data s) := by
  unfold Steps.stepB
  refine iteD_le 1 _ (C₁ := N + Cl + 2 * M + 3 + 9 * (3 * N + 4) + 2) ?_ (by omega)
  refine bindB_le (C₂ := N + Cl + 2 * M + 3 + 8 * (3 * N + 4) + 2)
    (sampleB_le (fun _ ↦ hdoomB_le (N := N) hcl _ _) (le_refl _)) (fun comb ↦ ?_) (by omega)
        (by omega)
  refine bindB_le (C₂ := N + Cl + 2 * M + 3 + 7 * (3 * N + 4) + 2)
    (wireSumcheckB_le hcl _ _ _ _ _ _ _ _) (fun r ↦ ?_) (by omega) (by omega)
  have hP0 := sumcheckPostB_le (N := N) hcl
    (fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
    (layerStmtOf data m s, comb) m #v[] r
  refine bindB_le (C₂ := N + Cl + 2 * M + 3 + 6 * (3 * N + 4) + 2)
    (readNB_le hP0 _) (fun child0 ↦ ?_) (by omega) (by omega)
  have hP1 : PredWithin N Lw (N + Cl + 2 * M + 7) (fun h ↦ Steps.andThen 1
      (decide (child0.length = 2 ^ ρ - 1 + 1)) (Steps.sumcheckPostB cl
        (fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
        (layerStmtOf data m s, comb) m #v[] r h)) := fun h hg ↦ by
    dsimp only
    have := hP0 h hg
    have := andThen_steps_le 1 (decide (child0.length = 2 ^ ρ - 1 + 1)) (Steps.sumcheckPostB cl
        (fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
        (layerStmtOf data m s, comb) m #v[] r h)
    omega
  refine bindB_le (C₂ := N + Cl + 2 * M + 3 + 5 * (3 * N + 4) + 2)
    (readNB_le hP1 _) (fun child1 ↦ ?_) (by omega) (by omega)
  have hP2 : PredWithin N Lw (N + Cl + 2 * M + 9) (fun h ↦ Steps.andThen 1
      (decide (child1.length = 2 ^ ρ - 1 + 1)) (Steps.andThen 1
      (decide (child0.length = 2 ^ ρ - 1 + 1)) (Steps.sumcheckPostB cl
        (fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
        (layerStmtOf data m s, comb) m #v[] r h))) := fun h hg ↦ by
    dsimp only
    have h1 := hP1 h hg
    dsimp only at h1
    have := andThen_steps_le 1 (decide (child1.length = 2 ^ ρ - 1 + 1)) (Steps.andThen 1
      (decide (child0.length = 2 ^ ρ - 1 + 1)) (Steps.sumcheckPostB cl
        (fun j ↦ memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders ρ m T) j))
        (layerStmtOf data m s, comb) m #v[] r h))
    omega
  refine bindB_le (C₂ := N + Cl + 2 * M + 3 + 4 * (3 * N + 4) + 2)
    (readNB_le hP2 _) (fun child2 ↦ ?_) (by omega) (by omega)
  refine iteD_le 1 _ (C₁ := N + Cl + 2 * M + 3 + 4 * (3 * N + 4)) ?_ (by omega)
  refine bindB_le (C₂ := N + Cl + 2 * M + 3 + 3 * (3 * N + 4)) (noneB_le (le_refl 1))
    (fun _ ↦ ?_) (by omega) (by omega)
  exact bindB_le (interpB_le hcl leaves riders T _ _ _ _) (fun _ ↦ noneB_le (le_refl 1))
    (by omega) (by omega)

end Track

variable (data : X)

theorem gkrLayersB_le : ∀ (n m : ℕ) (h : m + n = μ) (s : GkrState),
    Within N Lw (N + Cl + 2 * M + 3 + 11 * (3 * N + 4))
      (Steps.gkrLayersB cl leaves riders data n m h s)
  | 0, _, _, _ => noneB_le (by omega)
  | 1, m, h, s => by
    unfold Steps.gkrLayersB
    refine bindB_le_consumes (C₂ := 1) (consumes_gkrStep _ _)
      (stepB_le hcl leaves riders _ data s) (fun _ ↦ noneB_le (le_refl 1)) (by omega) ?_
    unfold doomK; omega
  | n + 2, m, h, s => by
    unfold Steps.gkrLayersB
    split
    · refine bindB_le_consumes (consumes_gkrStep _ _) (stepB_le hcl leaves riders _ data s)
        (fun s' ↦ gkrLayersB_le (n + 1) (m + 1) (by omega) s') (by omega) ?_
      unfold doomK; omega
    · refine bindB_le_consumes (consumes_gkrStep _ _) (stepB_le hcl leaves riders _ data s)
        (fun s' ↦ gkrLayersB_le n (m + 2) (by omega) s') (by omega) ?_
      unfold doomK; omega

end Gkr

section Phase

variable (I : M3Instance) (hI : Bus.Conditions I) {cl : Word → Counted (List (∀ i, TheOracle I i))}
  {Cl M : ℕ} (hcl : CandsWithin Lw Cl M cl) (input : I.Stmt) (layout : Verifier.Layout)

include hcl

theorem abB4_le : Within N Lw (N + Cl + 2 * M + 3 + 2 * (3 * N + 4)) (Steps.abB4 I cl input) :=
  bindB_le (noMoveB_le (fun _ ↦ hdoomB_le (N := N) hcl _ _) (le_refl _)) (fun _ ↦ noneB_le (le_refl
      1))
    (by omega) (by omega)

theorem gkrB_le (data : Bus.Data I) :
    Within N Lw (N + Cl + 2 * M + 3 + 15 * (3 * N + 4)) (Steps.gkrB I cl data) := by
  unfold Steps.gkrB
  refine bindB_le (C₂ := N + Cl + 2 * M + 3 + 14 * (3 * N + 4))
    (readB_le (fun _ ↦ hdoomB_le (N := N) hcl _ _) (le_refl _)) (fun shared ↦ ?_) (by omega)
        (by omega)
  have hc : ∀ count, PredWithin N Lw (N + Cl + 2 * M + 6) (fun h ↦ Steps.orC
      (step (decide (count = 0))) (Steps.hdoomB cl
        (memB (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I))) (data, ![shared, shared, count])
        h)) := fun count h hg ↦ by
    dsimp only
    have := hdoomB_le (N := N) hcl (memB (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)))
      (data, ![shared, shared, count]) h hg
    have := orC_steps_le (step (decide (count = 0))) (Steps.hdoomB cl
        (memB (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I))) (data, ![shared, shared, count])
        h)
    simp only [step_steps] at this
    omega
  refine bindB_le (C₂ := N + Cl + 2 * M + 3 + 12 * (3 * N + 4) + 1)
    (readB_le hc (le_refl _)) (fun count ↦ ?_) (by omega) (by omega)
  exact iteE_le 1 _ (C₁ := 2 * (3 * N + 4)) (C₂ := N + Cl + 2 * M + 3 + 12 * (3 * N + 4))
    (bindB_le (trueB_le (le_refl 1)) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega))
    (bindB_le (gkrLayersB_le hcl _ _ data _ _ _ _) (fun _ ↦ noneB_le (le_refl 1)) (by omega)
      (by omega)) (by omega) (by omega)

theorem busAtB_le (w : BusWit) :
    PredWithin N Lw (N + Cl + 2 * M + 5) (Steps.busAtB I hI cl input w) := fun h hg ↦ by
  have := hdoomB_le (N := N) hcl (memB (Seam.bus I))
    (input, Bus.busOut hI (w.layer I input) (w.vals I)) h hg
  have := andThen_steps_le 1 (decide (w.point.length = I.μBus) && decide (w.values.length = 3) &&
    decide (w.memory.length = 3)) (Steps.hdoomB cl (memB (Seam.bus I))
      (input, Bus.busOut hI (w.layer I input) (w.vals I)) h)
  unfold Steps.busAtB
  omega

theorem busTailB4_le {dK : BusWit → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ w, Within N Lw CK (dK w)) (hCK : N + Cl + 2 * M + 3 + 3 * (3 * N + 4) ≤ CK)
    (alphas : List E) (beta : E) (x : E × List E × List E) :
    Within N Lw (CK + 4 * (3 * N + 4)) (Steps.busTailB4 I hI cl input dK alphas beta x) := by
  obtain ⟨countRoot, point, values⟩ := x
  unfold Steps.busTailB4
  have hP : PredWithin N Lw (N + Cl + 2 * M + 5) (fun h ↦ Steps.andThen 1
      (decide (point.length = I.μBus) && decide (values.length = 3))
      (Steps.hdoomB cl (memB (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)))
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h)) := fun h hg ↦ by
    dsimp only
    have h1 := hdoomB_le (N := N) hcl (memB (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)))
      (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h hg
    have h2 := andThen_steps_le 1 (decide (point.length = I.μBus) && decide (values.length = 3))
      (Steps.hdoomB cl (memB (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)))
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h)
    omega
  refine bindB_le (C₂ := CK + 3 * (3 * N + 4)) (noneB_le (le_refl 1)) (fun _ ↦ ?_)
    (by omega) (by omega)
  refine bindB_le (C₂ := CK + 2 * (3 * N + 4)) (readNB_le hP _) (fun memory ↦ ?_)
    (by omega) (by omega)
  have hm : PredWithin N Lw (N + Cl + 2 * M + 7) (fun h ↦ Steps.andThen 1
      (decide (memory.length = 3)) (Steps.andThen 1
      (decide (point.length = I.μBus) && decide (values.length = 3))
      (Steps.hdoomB cl (memB (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)))
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h))) := fun h hg ↦ by
    dsimp only
    have h1 := hP h hg
    dsimp only at h1
    have h2 := andThen_steps_le 1 (decide (memory.length = 3)) (Steps.andThen 1
      (decide (point.length = I.μBus) && decide (values.length = 3))
      (Steps.hdoomB cl (memB (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)))
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h))
    omega
  refine bindB_le (C₂ := CK + (3 * N + 4)) (readB_le (fun _ ↦ hm) (le_refl _)) (fun mf ↦ ?_)
    (by omega) (by omega)
  exact bindB_le (readB_le (fun _ ↦ busAtB_le I hI hcl input _) (le_refl _)) (fun bf ↦ hK _)
    (by omega) (by omega)

theorem busThenB4_le {dK : BusWit → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ w, Within N Lw CK (dK w)) (hCK : N + Cl + 2 * M + 3 + 11 * (3 * N + 4) ≤ CK) :
    Within N Lw (CK + 7 * (3 * N + 4)) (Steps.busThenB4 I hI cl input layout dK) := by
  unfold Steps.busThenB4
  refine bindB_le (C₂ := CK + 5 * (3 * N + 4) + 2) (abB4_le I hcl input) (fun ab ↦ ?_)
    (by omega) (by omega)
  refine iteD_le 1 _ (C₁ := CK + 5 * (3 * N + 4)) ?_ (by omega)
  exact bindB_le (gkrB_le I hcl _) (busTailB4_le I hI hcl input hK (by omega) _ _) (by omega)
    (by omega)

omit hcl in
theorem tableTermsB_le : ∀ (rows : List (Table × ℕ × List Form × E)) (P : List Ev → Counted Bool)
    (Pc : ℕ), PredWithin N Lw Pc P →
      Within N Lw (Pc + 2 * rows.length + 3 * (3 * N + 4)) (Steps.tableTermsB P rows)
  | [], _, _, _ => noneB_le (by omega)
  | (table, _, _, _) :: rest, P, Pc, hP => by
    unfold Steps.tableTermsB
    refine bindB_le_consumes (consumes_readScalars (by omega)) (readNB_le hP _)
      (fun evaluations ↦ tableTermsB_le rest _ (Pc + 2) fun h hg ↦ ?_) (by omega) ?_
    · have := hP h hg
      have := andThen_steps_le 1 (decide (evaluations.length = table.width - 1 + 1)) (P h)
      omega
    · simp only [List.length_cons]; unfold doomK; omega

omit hcl in
theorem length_rowsOf (layout : Verifier.Layout) (bus : BusResult) (point : List E) :
    (EndToEnd.Front.rowsOf layout bus point).length ≤ 6 := by
  unfold EndToEnd.Front.rowsOf
  rw [List.length_zip]
  exact (Nat.min_le_left _ _).trans (le_of_eq rfl)

theorem tableSumcheckB_le (w : BusWit) (ξ : E) :
    Within N Lw (N + Cl + 2 * M + 19 + 7 * (3 * N + 4))
      (Steps.tableSumcheckB I hI cl input layout w ξ) := by
  unfold Steps.tableSumcheckB
  refine bindB_le (C₂ := N + Cl + 2 * M + 19 + 6 * (3 * N + 4))
    (wireSumcheckB_le hcl _ _ _ _ _ _ _ _) (fun r ↦ ?_) (by omega) (by omega)
  have hrows := length_rowsOf layout (w.result layout) r.1.reverse
  have := tableTermsB_le (N := N) (EndToEnd.Front.rowsOf layout (w.result layout) r.1.reverse)
    _ _
    (sumcheckPostB_le hcl (tableRelB I) (busStmt I hI input w, ξ) I.τmax #v[] r)
  exact bindB_le (this.mono (C' := N + Cl + 2 * M + 19 + 5 * (3 * N + 4)) (by omega))
    (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)

theorem tablePhaseB_le (w : BusWit) :
    Within N Lw (N + Cl + 2 * M + 19 + 9 * (3 * N + 4))
      (Steps.tablePhaseB I hI cl input layout w) :=
  bindB_le (C₂ := N + Cl + 2 * M + 19 + 8 * (3 * N + 4))
    (sampleB_le (fun _ ↦ hdoomB_le (N := N) hcl _ _) (le_refl _))
    (fun ξ ↦ bindB_le (tableSumcheckB_le I hI hcl input layout w ξ) (fun _ ↦ noneB_le (le_refl 1))
      (by omega) (by omega)) (by omega) (by omega)

end Phase

/-- **The bus phase and the table sumcheck**, within `Λ + 18 + 18·S`. -/
theorem busTableB_le (prog : LeanIsaProgram) (s : Sizes) (fl : Option (KeccakRegion (shape prog s)))
    {cl : Word → Counted (List (∀ i, TheOracle (leanIsaWith prog s fl) i))} {Cl M : ℕ}
    (hcl : CandsWithin Lw Cl M cl) (input : PublicInput) :
    Within N Lw (N + Cl + 2 * M + 21 + 18 * (3 * N + 4)) (Steps.busTableB prog s fl cl input) := by
  unfold Steps.busTableB
  refine (busThenB4_le (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) hcl input
    (verifierLayout prog s) (CK := N + Cl + 2 * M + 21 + 11 * (3 * N + 4)) (fun w ↦ ?_)
    (by omega)).mono (by omega)
  exact iteD_le 1 _ (tablePhaseB_le _ _ hcl input _ w) (by omega)

end
end Recursion.Steps
