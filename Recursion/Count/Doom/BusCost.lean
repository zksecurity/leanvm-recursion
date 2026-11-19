/-
  Recursion.Count.Doom.BusCost

  The counted bus phase and table sumcheck within their constants.
-/

module

public import Recursion.Count.Doom.Bus
public import Recursion.Count.Doom.Walks

/-!
# The bus phase's steps

Over candidates within `Cl` steps and at most `M` (`CandsWithin`), a relation of at most `R`
steps a candidate asked at the history's first word is within `Λ = N + Cl + M·(R + 2) + 3`
(`hdoomB_le`), and each definition of
`RecursionStatement/Count/Doom/Bus.lean` is within `Λ + j·S`, `S = 3N + 4`, for a `j` read off
its nesting, and its length tests: a GKR layer's within `2m + 4·2^ρ + 3ρ + 50`, at most
`2·μBus + 72` (`ρ ≤ 2`), the bus phase's against `μBus`; a recursion through a sequence that reads
an event keeps its constant (`bindB_le_consumes`). The table sumcheck's terms carry a property
that grows by a length test per table, at most `6` tables of at most `200` columns.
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
    refine bindB_le_consumes walk_readScalar consumes_readScalar
      (readB_le (fun _ ↦ hP) (le_refl _)) (fun _ ↦ bindB_le (walk_readScalars n)
        (C := Pc + 3 * (3 * N + 4))
        (readNB_le hP n) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) ?_ ?_
    · omega
    · unfold doomK; omega

section Sumcheck

variable {I : M3Instance} {cl : Word → Counted (List (∀ i, TheOracle I i))} {Cl M : ℕ}
  (hcl : CandsWithin Lw Cl M cl) {X : Type} (d : ℕ)
  {rel : (j : ℕ) → SumcheckRound.Stmt X E j → (∀ i, TheOracle I i) → Counted Bool} {R : ℕ}

include hcl

theorem wireRoundPolyB_le (j : ℕ) (s : SumcheckRound.Stmt X E j) (hs : ∀ o, (rel j s o).steps ≤ R)
    (eq : Option E) :
    Within N Lw (N + Cl + M * (R + 2) + 3 + 3 * (3 * N + 4))
      (Steps.wireRoundPolyB cl d rel j s eq) := by
  have hd := hdoomB_le (N := N) hcl (rel j) s hs
  cases eq with
  | none =>
    refine bindB_le_consumes walk_readScalar consumes_readScalar (readB_le (fun _ ↦ hd) (le_refl _))
      (fun _ ↦ bindB_le (walk_readScalars _) (C := N + Cl + M * (R + 2) + 3 + 3 * (3 * N + 4))
        (readNB_le hd _) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) ?_
    unfold doomK; omega
  | some _ =>
    exact bindB_le (walk_readScalars _) (readNB_le hd _) (fun _ ↦ noneB_le (le_refl 1)) (by omega)
      (by omega)

theorem roundChallengeB_le (j : ℕ) (s : SumcheckRound.Stmt X E j) (msg : List E)
    (hs : ∀ c o, (rel (j + 1) (s.1, (s.2.1.push c, polyEval msg c)) o).steps ≤ R) :
    Within N Lw (N + Cl + M * (R + 2) + 3 + (3 * N + 4)) (Steps.roundChallengeB cl rel j s msg) :=
  sampleB_le (fun c ↦ hdoomB_le (N := N) hcl _ _ (hs c)) (by omega)

theorem sumcheckPostB_le (x : X) (m : ℕ) (hs : ∀ v o, (rel m (x, v) o).steps ≤ R) {j : ℕ}
    (cv : Vector E j) (r : List E × E) :
    PredWithin N Lw (N + Cl + M * (R + 2) + m + 8) (Steps.sumcheckPostB cl rel x m cv r) :=
  fun h hg ↦ by
  have := hdoomB_le hcl (rel m) (x, (vecOf m (cv.toList ++ r.1), r.2)) (hs _) h hg
  have := andThen_steps_le (lenTest r.1 m + 2) (decide (j + r.1.length = m))
    (Steps.hdoomB cl (rel m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h)
  have := lenTest_le r.1 m
  unfold Steps.sumcheckPostB
  omega

theorem wireSumcheckB_le (hdd : d ≤ 2 ^ 19) (x : X) (m J : ℕ)
    (hrel : ∀ j, j ≤ J → ∀ v o, (rel j (x, v) o).steps ≤ R) :
    ∀ (eqs : List (Option E)) (j : ℕ), j + eqs.length ≤ J → ∀ (cv : Vector E j) (claim : E),
      Within N Lw (N + Cl + M * (R + 2) + 3 + 5 * (3 * N + 4))
        (Steps.wireSumcheckB cl d rel x m eqs j cv claim)
  | [], _, _, _, _ => noneB_le (by omega)
  | eq :: eqs, j, hj, cv, claim => by
    simp only [List.length_cons] at hj
    unfold Steps.wireSumcheckB
    refine bindB_le (walk_sumcheckRoundPolyC (by omega) _ _)
      (C₂ := N + Cl + M * (R + 2) + 3 + 4 * (3 * N + 4))
      (wireRoundPolyB_le hcl d j _ (hrel j (by omega) _) eq) (fun msg ↦ ?_) (by omega) (by omega)
    refine bindB_le_consumes walk_sampleChallenge consumes_sampleChallenge
      (roundChallengeB_le hcl j _ msg fun c ↦ hrel (j + 1) (by omega) _)
      (fun c ↦ bindB_le (walk_sumcheckC (by omega) _ _)
        (C := N + Cl + M * (R + 2) + 3 + 6 * (3 * N + 4))
        (wireSumcheckB_le hdd x m J hrel eqs (j + 1) (by omega) (cv.push c) (polyEval msg c))
        (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) ?_
    unfold doomK; omega

end Sumcheck

section Gkr

variable {I : M3Instance} {cl : Word → Counted (List (∀ i, TheOracle I i))} {Cl M : ℕ}
  (hcl : CandsWithin Lw Cl M cl) {X : Type} {R : ℕ}

include hcl

section Track

variable {ρ m : ℕ}
  {fr : (j : ℕ) → SumcheckRound.Stmt (Gkr.LayerX X E 3 m) E j → (∀ i, TheOracle I i) →
    Counted Bool}
  {cr : (i : ℕ) → Gkr.InterpStmt X E 3 m ρ i → (∀ i, TheOracle I i) → Counted Bool}
  (hf : ∀ j s o, (fr j s o).steps ≤ R) (hc : ∀ i p o, (cr i p o).steps ≤ R)

include hc in
theorem interpB_le (base : X × (Vector E m × (Fin 3 → CMlPolynomialEval E ρ))) :
    ∀ (n i : ℕ) (pre : Vector E i), Within N Lw (N + Cl + M * (R + 2) + 3 + 2 * (3 * N + 4))
      (Steps.interpB cl cr base n i pre)
  | 0, _, _ => noneB_le (by omega)
  | n + 1, i, pre => by
    unfold Steps.interpB
    refine bindB_le_consumes walk_sampleChallenge consumes_sampleChallenge
      (sampleB_le (C := N + Cl + M * (R + 2) + 3 + (3 * N + 4))
        (fun _ ↦ hdoomB_le (N := N) hcl _ _ (hc _ _)) (by omega))
      (fun c ↦ bindB_le (walk_sampleChallenges _) (C := N + Cl + M * (R + 2) + 3 + 3 * (3 * N + 4))
        (interpB_le base n (i + 1) (pre.push c)) (fun _ ↦ noneB_le (le_refl 1))
        (by omega) (by omega)) (by omega) ?_
    unfold doomK; omega

variable (data : X)

include hf hc in
theorem stepB_le (hρ : ρ ≤ 2) (s : GkrState) :
    Within N Lw (N + Cl + M * (R + 2) + 3 + 10 * (3 * N + 4) + (2 * m + 4 * 2 ^ ρ + 3 * ρ + 50))
      (Steps.stepB cl fr cr data s) := by
  unfold Steps.stepB
  have hρ1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
  have hρ4 : 2 ^ ρ ≤ 4 := (Nat.pow_le_pow_right (by omega) hρ).trans (by norm_num)
  have hD := lenTest_le s.point m
  have hD' := lenTest_le s.values 3
  refine iteD_le' _ _ (C₁ := N + Cl + M * (R + 2) + 3 + 9 * (3 * N + 4) + (m + 4 * 2 ^ ρ + 3 * ρ +
    40)) (fun hs ↦ ?_) (by omega)
  refine bindB_le walk_sampleChallenge
    (C₂ := N + Cl + M * (R + 2) + 3 + 8 * (3 * N + 4) + (m + 4 * 2 ^ ρ + 3 * ρ + 40))
    (sampleB_le (fun _ ↦ hdoomB_le (N := N) hcl _ _ (hf _ _)) (le_refl _)) (fun comb ↦ ?_)
      (by omega) (by omega)
  refine bindB_le (walk_sumcheckC (by omega) _ _)
    (C₂ := N + Cl + M * (R + 2) + 3 + 7 * (3 * N + 4) + (m + 4 * 2 ^ ρ + 3 * ρ + 40))
    (wireSumcheckB_le hcl _ (by omega) _ _ m (fun j _ _ o ↦ hf j _ o) _ 0 (by simp [hs.1]) _ _)
      (fun r ↦ ?_) (by omega) (by omega)
  have hP0 := sumcheckPostB_le (N := N) hcl (layerStmtOf data m s, comb) m (fun _ o ↦ hf m _ o)
    #v[] r
  refine bindB_le (walk_readScalars _)
    (C₂ := N + Cl + M * (R + 2) + 3 + 6 * (3 * N + 4) + (m + 4 * 2 ^ ρ + 3 * ρ + 40))
    (readNB_le hP0 _) (fun child0 ↦ ?_) (by omega) (by omega)
  have hP1 : PredWithin N Lw (N + Cl + M * (R + 2) + m + 2 ^ ρ + ρ + 16) (fun h ↦ Steps.andThen
      (lenTest child0 (2 ^ ρ - 1 + 1) + ρ + 3) (decide (child0.length = 2 ^ ρ - 1 + 1))
        (Steps.sumcheckPostB cl fr (layerStmtOf data m s, comb) m #v[] r h)) := fun h hg ↦ by
    dsimp only
    have := hP0 h hg
    have := andThen_steps_le (lenTest child0 (2 ^ ρ - 1 + 1) + ρ + 3)
      (decide (child0.length = 2 ^ ρ - 1 + 1)) (Steps.sumcheckPostB cl fr
        (layerStmtOf data m s, comb) m #v[] r h)
    have := lenTest_le child0 (2 ^ ρ - 1 + 1)
    omega
  refine bindB_le (walk_readScalars _)
    (C₂ := N + Cl + M * (R + 2) + 3 + 5 * (3 * N + 4) + (m + 4 * 2 ^ ρ + 3 * ρ + 40))
    (readNB_le hP1 _) (fun child1 ↦ ?_) (by omega) (by omega)
  have hP2 : PredWithin N Lw (N + Cl + M * (R + 2) + m + 2 * 2 ^ ρ + 2 * ρ + 24) (fun h ↦
      Steps.andThen (lenTest child1 (2 ^ ρ - 1 + 1) + ρ + 3)
      (decide (child1.length = 2 ^ ρ - 1 + 1)) (Steps.andThen
        (lenTest child0 (2 ^ ρ - 1 + 1) + ρ + 3)
      (decide (child0.length = 2 ^ ρ - 1 + 1)) (Steps.sumcheckPostB cl fr
        (layerStmtOf data m s, comb) m #v[] r h))) := fun h hg ↦ by
    dsimp only
    have h1 := hP1 h hg
    dsimp only at h1
    have := andThen_steps_le (lenTest child1 (2 ^ ρ - 1 + 1) + ρ + 3)
      (decide (child1.length = 2 ^ ρ - 1 + 1)) (Steps.andThen
        (lenTest child0 (2 ^ ρ - 1 + 1) + ρ + 3)
      (decide (child0.length = 2 ^ ρ - 1 + 1)) (Steps.sumcheckPostB cl fr
        (layerStmtOf data m s, comb) m #v[] r h))
    have := lenTest_le child1 (2 ^ ρ - 1 + 1)
    omega
  refine bindB_le (walk_readScalars _)
    (C₂ := N + Cl + M * (R + 2) + 3 + 4 * (3 * N + 4) + (m + 4 * 2 ^ ρ + 3 * ρ + 40))
    (readNB_le hP2 _) (fun child2 ↦ ?_) (by omega) (by omega)
  have := lenTest_le r.1 m
  have := lenTest_le child0 (2 ^ ρ)
  have := lenTest_le child1 (2 ^ ρ)
  have := lenTest_le child2 (2 ^ ρ)
  refine iteD_le' _ _ (C₁ := N + Cl + M * (R + 2) + 3 + 4 * (3 * N + 4)) (fun hcc ↦ ?_) (by omega)
  refine bindB_le (walk_require _ (by omega)) (C₂ := N + Cl + M * (R + 2) + 3 + 3 * (3 * N + 4))
    (noneB_le (le_refl 1)) (fun _ ↦ ?_) (by omega) (by omega)
  exact bindB_le (walk_sampleChallenges _) (interpB_le hcl hc _ _ _ _)
    (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)

end Track

variable {μ : ℕ}
  {famR : (n m j : ℕ) → SumcheckRound.Stmt (Gkr.LayerX X E 3 m) E j → (∀ i, TheOracle I i) →
    Counted Bool}
  {childR : (n m i : ℕ) → Gkr.InterpStmt X E 3 m (ρOf n) i → (∀ i, TheOracle I i) → Counted Bool}
  (hF : ∀ n m, m + n = μ → n ≠ 0 → ∀ j s o, (famR n m j s o).steps ≤ R)
  (hC : ∀ n m, m + n = μ → n ≠ 0 → ∀ i p o, (childR n m i p o).steps ≤ R) (data : X)

include hF hC

omit hcl hF hC in
theorem ρOf_le_two (n : ℕ) : ρOf n ≤ 2 := by unfold ρOf; split_ifs <;> omega

omit hcl hF hC in
theorem stepB_extra_le {m μ n : ℕ} (h : m + n = μ) :
    2 * m + 4 * 2 ^ ρOf n + 3 * ρOf n + 50 ≤ 2 * μ + 72 := by
  have h1 := ρOf_le_two n
  have h2 : 2 ^ ρOf n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) h1
  omega

omit hcl hF hC in
theorem one_le_ρOf (n : ℕ) : 1 ≤ ρOf n := by unfold ρOf; split_ifs <;> omega

theorem gkrLayersB_le (hμ : μ ≤ 36) : ∀ (n m : ℕ) (_h : m + n = μ) (s : GkrState),
    s.values.length ≤ 3 → s.point.length = m →
    Within N Lw (N + Cl + M * (R + 2) + 3 + 11 * (3 * N + 4) + (2 * μ + 72))
      (Steps.gkrLayersB cl famR childR data n m s)
  | 0, _, _, _, _, _ => noneB_le (by omega)
  | 1, m, h, s, hv, hp => by
    unfold Steps.gkrLayersB
    have := stepB_extra_le h
    refine bindB_le_consumes (walk_gkrStepC (one_le_ρOf 1) (ρOf_le_two 1) hv (by omega))
      (C₁ := N + Cl + M * (R + 2) + 3 + 10 * (3 * N + 4) + (2 * μ + 72))
      (C₂ := 1) (consumes_gkrStep _ _)
      ((stepB_le hcl (hF 1 m h one_ne_zero) (hC 1 m h one_ne_zero) data (ρOf_le_two 1) s).mono
        (by omega))
      (fun _ ↦ noneB_le (le_refl 1)) (by omega) ?_
    unfold doomK; omega
  | n + 2, m, h, s, hv, hp => by
    unfold Steps.gkrLayersB
    have := stepB_extra_le h
    have hpay := CV.pays_gkrStepC (one_le_ρOf (n + 2)) (ρOf_le_two (n + 2)) s hv (by omega)
    split
    · rename_i hn
      have hρ : ρOf (n + 2) = 1 := by unfold ρOf; split_ifs <;> omega
      refine bindB_le_consumes_ret (walk_gkrStepC (one_le_ρOf _) (ρOf_le_two _) hv (by omega))
        (C₁ := N + Cl + M * (R + 2) + 3 + 10 * (3 * N + 4) + (2 * μ + 72)) (consumes_gkrStep _ _)
        ((stepB_le hcl (hF (n + 2) m h (by omega)) (hC (n + 2) m h (by omega)) data
          (ρOf_le_two _) s).mono (by omega))
        (fun s' l₁ hl₁ ha ↦ gkrLayersB_le hμ (n + 1) (m + 1) (by omega) s'
          (by have := (hpay.ret_of_after hl₁ ha).1; omega)
          (by have := (hpay.ret_of_after hl₁ ha).2; omega)) (by omega) ?_
      unfold doomK; omega
    · rename_i hn
      have hρ : ρOf (n + 2) = 2 := by unfold ρOf; split_ifs <;> omega
      refine bindB_le_consumes_ret (walk_gkrStepC (one_le_ρOf _) (ρOf_le_two _) hv (by omega))
        (C₁ := N + Cl + M * (R + 2) + 3 + 10 * (3 * N + 4) + (2 * μ + 72)) (consumes_gkrStep _ _)
        ((stepB_le hcl (hF (n + 2) m h (by omega)) (hC (n + 2) m h (by omega)) data
          (ρOf_le_two _) s).mono (by omega))
        (fun s' l₁ hl₁ ha ↦ gkrLayersB_le hμ n (m + 2) (by omega) s'
          (by have := (hpay.ret_of_after hl₁ ha).1; omega)
          (by have := (hpay.ret_of_after hl₁ ha).2; omega)) (by omega) ?_
      unfold doomK; omega

end Gkr

/-- **The bus phase's relations within `R` steps a candidate**, the table sumcheck's at stages of
at most `J` challenges. -/
structure BusRelsWithin (I : M3Instance) (hI : Bus.Conditions I)
    (rd : (∀ i, TheOracle I i) → Counted (CellReader I)) (input : I.Stmt) (R J : ℕ) : Prop where
  after : ∀ x o, (afterR I rd x o).steps ≤ R
  relIn : ∀ x o, (relInR I rd x o).steps ≤ R
  relOut : ∀ x o, (relOutR I rd x o).steps ≤ R
  fam : ∀ n m, m + n = I.μBus → n ≠ 0 → ∀ j x o, (famR I rd n m j x o).steps ≤ R
  child : ∀ n m, m + n = I.μBus → n ≠ 0 → ∀ i x o, (childR I rd n m i x o).steps ≤ R
  seam : ∀ (w : BusWit) o,
    (seamR I rd (input, Bus.busOut hI (w.layer I input) (w.vals I)) o).steps ≤ R
  table : ∀ j, j ≤ J → ∀ (w : BusWit) ξ v o,
    (tableR I rd j ((busStmt I hI input w, ξ), v) o).steps ≤ R
  τmax_le : I.τmax ≤ J
  μBus_le : I.μBus ≤ 36

section Phase

variable (I : M3Instance) (hI : Bus.Conditions I) {cl : Word → Counted (List (∀ i, TheOracle I i))}
  {Cl M : ℕ} (hcl : CandsWithin Lw Cl M cl) {rd : (∀ i, TheOracle I i) → Counted (CellReader I)}
  (input : I.Stmt) {R J : ℕ} (hB : BusRelsWithin I hI rd input R J) (layout : Verifier.Layout)

include hcl hB

theorem abB4_le :
    Within N Lw (N + Cl + M * (R + 2) + 3 + 2 * (3 * N + 4)) (Steps.abB4 I cl rd input) :=
  bindB_le walk_abProgC (noMoveB_le walk_abProgC
    (fun _ ↦ hdoomB_le (N := N) hcl _ _ (hB.after _)) (le_refl _))
    (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)

theorem gkrB_le (data : Bus.Data I) :
    Within N Lw (N + Cl + M * (R + 2) + 3 + 15 * (3 * N + 4) + (2 * I.μBus + 72))
      (Steps.gkrB I cl rd data) := by
  unfold Steps.gkrB
  have hMB := hB.μBus_le
  refine bindB_le walk_readScalar
    (C₂ := N + Cl + M * (R + 2) + 3 + 14 * (3 * N + 4) + (2 * I.μBus + 72))
    (readB_le (fun _ ↦ hdoomB_le (N := N) hcl _ _ (hB.after _)) (le_refl _)) (fun shared ↦ ?_)
      (by omega) (by omega)
  have hc : ∀ count, PredWithin N Lw (N + Cl + M * (R + 2) + 6) (fun h ↦ Steps.orC
      (step (decide (count = 0))) (Steps.hdoomB cl (relInR I rd) (data, ![shared, shared, count])
        h)) := fun count h hg ↦ by
    dsimp only
    have := hdoomB_le (N := N) hcl (relInR I rd) (data, ![shared, shared, count]) (hB.relIn _) h hg
    have := orC_steps_le (step (decide (count = 0))) (Steps.hdoomB cl (relInR I rd)
      (data, ![shared, shared, count]) h)
    simp only [step_steps] at this
    omega
  refine bindB_le walk_readScalar
    (C₂ := N + Cl + M * (R + 2) + 3 + 12 * (3 * N + 4) + 1 + (2 * I.μBus + 72))
    (readB_le hc (le_refl _)) (fun count ↦ ?_) (by omega) (by omega)
  have hW : Walk (CV.gkrLayersC I.μBus ⟨[shared, shared, count], []⟩) :=
    walk_gkrLayersC (by simp) (by simp; omega)
  exact iteE_le 1 _ (C₁ := 2 * (3 * N + 4))
    (C₂ := N + Cl + M * (R + 2) + 3 + 12 * (3 * N + 4) + (2 * I.μBus + 72))
    (bindB_le hW (trueB_le (le_refl 1)) (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega))
    (bindB_le hW (gkrLayersB_le hcl hB.fam hB.child data hMB _ _ (by simp) _ (by simp) rfl)
      (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by omega)

theorem busAtB_le (w : BusWit) :
    PredWithin N Lw (N + Cl + M * (R + 2) + I.μBus + 18) (Steps.busAtB I hI cl rd input w) :=
  fun h hg ↦ by
  have := hdoomB_le (N := N) hcl (seamR I rd)
    (input, Bus.busOut hI (w.layer I input) (w.vals I)) (hB.seam w) h hg
  have := andThen_steps_le (lenTest w.point I.μBus + lenTest w.values 3 + lenTest w.memory 3 + 2)
    (decide (w.point.length = I.μBus) && decide (w.values.length = 3) &&
    decide (w.memory.length = 3)) (Steps.hdoomB cl (seamR I rd)
      (input, Bus.busOut hI (w.layer I input) (w.vals I)) h)
  have := lenTest_le w.point I.μBus
  have := lenTest_le w.values 3
  have := lenTest_le w.memory 3
  unfold Steps.busAtB
  omega

theorem busTailB4_le {dK : BusWit → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ w, Within N Lw CK (dK w))
    (hCK : N + Cl + M * (R + 2) + I.μBus + 18 + 3 * (3 * N + 4) ≤ CK)
    (alphas : List E) (beta : E) (x : E × List E × List E) :
    Within N Lw (CK + 4 * (3 * N + 4)) (Steps.busTailB4 I hI cl rd input dK alphas beta x) := by
  obtain ⟨countRoot, point, values⟩ := x
  unfold Steps.busTailB4
  have hP : PredWithin N Lw (N + Cl + M * (R + 2) + I.μBus + 12) (fun h ↦ Steps.andThen
      (lenTest point I.μBus + lenTest values 3 + 1)
      (decide (point.length = I.μBus) && decide (values.length = 3))
      (Steps.hdoomB cl (relOutR I rd)
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h)) := fun h hg ↦ by
    dsimp only
    have h1 := hdoomB_le (N := N) hcl (relOutR I rd)
      (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) (hB.relOut _) h hg
    have h2 := andThen_steps_le (lenTest point I.μBus + lenTest values 3 + 1)
      (decide (point.length = I.μBus) && decide (values.length = 3))
      (Steps.hdoomB cl (relOutR I rd)
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h)
    have := lenTest_le point I.μBus
    have := lenTest_le values 3
    omega
  refine bindB_le (walk_require _ (by norm_num)) (C₂ := CK + 3 * (3 * N + 4))
    (noneB_le (le_refl 1)) (fun _ ↦ ?_) (by omega) (by omega)
  refine bindB_le (walk_readScalars _) (C₂ := CK + 2 * (3 * N + 4)) (readNB_le hP _)
    (fun memory ↦ ?_) (by omega) (by omega)
  have hm : PredWithin N Lw (N + Cl + M * (R + 2) + I.μBus + 18) (fun h ↦ Steps.andThen
      (lenTest memory 3) (decide (memory.length = 3)) (Steps.andThen
      (lenTest point I.μBus + lenTest values 3 + 1)
      (decide (point.length = I.μBus) && decide (values.length = 3))
      (Steps.hdoomB cl (relOutR I rd)
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h))) := fun h hg ↦ by
    dsimp only
    have h1 := hP h hg
    dsimp only at h1
    have h2 := andThen_steps_le (lenTest memory 3) (decide (memory.length = 3)) (Steps.andThen
      (lenTest point I.μBus + lenTest values 3 + 1)
      (decide (point.length = I.μBus) && decide (values.length = 3))
      (Steps.hdoomB cl (relOutR I rd)
        (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩) h))
    have := lenTest_le memory 3
    omega
  refine bindB_le walk_readScalar (C₂ := CK + (3 * N + 4)) (readB_le (fun _ ↦ hm) (le_refl _))
    (fun mf ↦ ?_) (by omega) (by omega)
  exact bindB_le walk_readScalar (readB_le (fun _ ↦ busAtB_le I hI hcl input hB _) (le_refl _))
    (fun bf ↦ hK _) (by omega) (by omega)

theorem busThenB4_le (hdepth : (busLayout [0, layout.logMemory, layout.logBytecode]
      layout.push).depth ≤ 64) {dK : BusWit → List Ev → List Ev → Counted Bool} {CK : ℕ}
    (hK : ∀ w, Within N Lw CK (dK w))
    (hCK : N + Cl + M * (R + 2) + 3 + 11 * (3 * N + 4) + (2 * I.μBus + 72) ≤ CK) :
    Within N Lw (CK + 7 * (3 * N + 4) + 4) (Steps.busThenB4 I hI cl rd input layout dK) := by
  unfold Steps.busThenB4
  refine bindB_le walk_abProgC (C₂ := CK + 5 * (3 * N + 4) + 7) (abB4_le I hI hcl input hB)
    (fun ab ↦ ?_) (by omega) (by omega)
  have := lenTest_le ab.1 4
  refine iteD_le _ _ (C₁ := CK + 5 * (3 * N + 4)) ?_ (by omega)
  exact bindB_le (walk_verifyGkrGrandProductsC hdepth) (gkrB_le I hI hcl input hB _)
    (fun x ↦ busTailB4_le I hI hcl input hB hK (by omega) _ _ x) (by omega) (by omega)

omit hcl hB in
theorem tableTermsB_le {TW : ℕ} : ∀ (rows : List (Table × ℕ × List Form × E)),
    (∀ r ∈ rows, r.1.width ≤ TW) → ∀ (P : List Ev → Counted Bool) (Pc : ℕ),
    PredWithin N Lw Pc P →
      Within N Lw (Pc + (TW + 6) * rows.length + 3 * (3 * N + 4)) (Steps.tableTermsB P rows)
  | [], _, _, _, _ => noneB_le (by omega)
  | (table, _, _, _) :: rest, hw, P, Pc, hP => by
    unfold Steps.tableTermsB
    have hw' : table.width ≤ TW := hw _ (List.mem_cons_self ..)
    refine bindB_le_consumes (walk_readScalars _)
      (C₂ := Pc + (TW + 6) + (TW + 6) * rest.length + 3 * (3 * N + 4))
      (consumes_readScalars (by omega)) (readNB_le hP _)
      (fun evaluations ↦ (tableTermsB_le rest (fun r hr ↦ hw r (List.mem_cons_of_mem _ hr)) _
        (Pc + (TW + 6)) fun h hg ↦ ?_).mono ?_) (by omega) ?_
    · have := hP h hg
      have := andThen_steps_le (lenTest evaluations (table.width - 1 + 1) + 2)
        (decide (evaluations.length = table.width - 1 + 1)) (P h)
      have := lenTest_le evaluations (table.width - 1 + 1)
      omega
    · omega
    · simp only [List.length_cons, Nat.mul_succ]; unfold doomK; omega

omit hcl hB in
theorem length_rowsOf (layout : Verifier.Layout) (bus : BusResult) (point : List E) :
    (EndToEnd.Front.rowsOf layout bus point).length ≤ 6 := by
  unfold EndToEnd.Front.rowsOf
  rw [List.length_zip]
  exact (Nat.min_le_left _ _).trans (le_of_eq rfl)

omit hcl hB in
theorem tables_width_le : ∀ t ∈ tables, t.width ≤ 200 := by decide

omit hcl hB in
theorem width_rowsOf (layout : Verifier.Layout) (bus : BusResult) (point : List E) :
    ∀ r ∈ EndToEnd.Front.rowsOf layout bus point, r.1.width ≤ 200 := fun _ hr ↦
  tables_width_le _ (List.of_mem_zip hr).1

omit hcl hB in
theorem rowsOf_ok (hlay : CV.LayoutShape layout) (w : BusWit) (point : List E) :
    (∀ r ∈ EndToEnd.Front.rowsOf layout (w.result layout) point, CV.RowOK r) ∧
      ((EndToEnd.Front.rowsOf layout (w.result layout) point).map (·.1.nConstraints)).sum ≤ 12 ∧
      ((EndToEnd.Front.rowsOf layout (w.result layout) point).map (·.1.width)).sum ≤ 200 := by
  obtain ⟨hf, hrl, -⟩ := busResult_shape hlay w
  refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
  · obtain ⟨⟨t, h, forms, wt⟩, rfl⟩ : ∃ x, r = x := ⟨r, rfl⟩
    have ht := (List.of_mem_zip hr).1
    have hf' := (List.of_mem_zip (List.of_mem_zip (List.of_mem_zip hr).2).2).1
    exact ⟨ht, (CV.row_le_formsSize hf').trans hf, (hrl _ hf').le⟩
  · have := CV.zip_tables_sum_le Table.nConstraints tables (List.zip layout.tableLogHeights
      (List.zip (w.result layout).forms (Verifier.tableWeights layout.tableLogHeights
        (w.result layout).point point)))
    rw [CV.nConstraints_sum] at this
    exact this.trans (by norm_num)
  · have := CV.zip_tables_sum_le Table.width tables (List.zip layout.tableLogHeights
      (List.zip (w.result layout).forms (Verifier.tableWeights layout.tableLogHeights
        (w.result layout).point point)))
    rw [CV.widths_sum] at this
    exact this.trans (by norm_num)

theorem tableSumcheckB_le (hlay : CV.LayoutShape layout)
    (hn : layout.tableLogHeights.foldl max 0 ≤ J)
    (w : BusWit) (ξ : E) :
    Within N Lw (N + Cl + M * (R + 2) + J + 1270 + 7 * (3 * N + 4))
      (Steps.tableSumcheckB I hI cl rd input layout w ξ) := by
  unfold Steps.tableSumcheckB
  have hn30 : layout.tableLogHeights.foldl max 0 ≤ 30 :=
    CV.foldl_max_le _ _ (Nat.zero_le _) hlay.heights_le
  refine bindB_le_ret (walk_sumcheckC (by norm_num) _ _)
    (C₂ := N + Cl + M * (R + 2) + J + 1270 + 6 * (3 * N + 4))
    (wireSumcheckB_le hcl _ (by norm_num) _ _ J (fun j hj v o ↦ hB.table j hj w ξ v o) _ 0
      (by simpa using hn) _ _) (fun r l₁ hl₁ ha ↦ ?_) (by omega) (by omega)
  have hr := (CV.pays_sumcheckC (count := 3 + 1) (by norm_num) _ _).ret_of_after hl₁ ha
  simp only [List.length_replicate] at hr
  obtain ⟨hok, hcur, hcl'⟩ := rowsOf_ok layout hlay w r.1.reverse
  have hrows := length_rowsOf layout (w.result layout) r.1.reverse
  have := tableTermsB_le (N := N) (EndToEnd.Front.rowsOf layout (w.result layout) r.1.reverse)
    (width_rowsOf layout (w.result layout) r.1.reverse) _ _
    (sumcheckPostB_le hcl (busStmt I hI input w, ξ) I.τmax
      (fun v o ↦ hB.table _ hB.τmax_le w ξ v o) #v[] r)
  have hτ := hB.τmax_le
  have h6 : (200 + 6) * (EndToEnd.Front.rowsOf layout (w.result layout) r.1.reverse).length ≤
      206 * 6 := Nat.mul_le_mul_left _ hrows
  exact bindB_le (walk_tableTermsClaimsC _ _ _ (by simp only [List.length_reverse]; omega) _ hok
    hcur hcl') (this.mono (C' := N + Cl + M * (R + 2) + J + 1270 + 5 * (3 * N + 4)) (by omega))
    (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)

theorem tablePhaseB_le (hlay : CV.LayoutShape layout) (hn : layout.tableLogHeights.foldl max 0 ≤ J)
    (w : BusWit) (hw : w.point.length ≤ 36) :
    Within N Lw (N + Cl + M * (R + 2) + J + 1270 + 9 * (3 * N + 4))
      (Steps.tablePhaseB I hI cl rd input layout w) :=
  bindB_le walk_sampleChallenge (C₂ := N + Cl + M * (R + 2) + J + 1270 + 8 * (3 * N + 4))
    (sampleB_le (fun _ ↦ hdoomB_le (N := N) hcl _ _ (hB.table 0 (Nat.zero_le _) w _ _))
      (le_refl _))
    (fun ξ ↦ bindB_le (walk_tableSumcheckClaimsC hlay.heights_le hlay.heights_length
      (busResult_shape hlay w).1 (busResult_shape hlay w).2.1 _ _
      (by rw [(busResult_shape hlay w).2.2]; exact hw) _)
      (tableSumcheckB_le I hI hcl input hB layout hlay hn w ξ)
      (fun _ ↦ noneB_le (le_refl 1)) (by omega) (by omega)) (by omega) (by omega)

end Phase

/-- **The bus phase and the table sumcheck**, within `Λ + 2·μBus + J + 1410 + 18·S`. -/
theorem busTableB_le (prog : LeanIsaProgram) (s : Sizes) (fl : Option (KeccakRegion (shape prog s)))
    {cl : Word → Counted (List (∀ i, TheOracle (leanIsaWith prog s fl) i))} {Cl M : ℕ}
    (hcl : CandsWithin Lw Cl M cl) (input : PublicInput) {R J : ℕ}
    (hB : BusRelsWithin (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl)
      (leanIsaRd prog s fl) input R J)
    (hn : (verifierLayout prog s).tableLogHeights.foldl max 0 ≤ J)
    (hlay : CV.LayoutShape (verifierLayout prog s)) :
    Within N Lw (N + Cl + M * (R + 2) + 2 * (leanIsaWith prog s fl).μBus + J + 1410 +
      18 * (3 * N + 4)) (Steps.busTableB prog s fl cl input) := by
  unfold Steps.busTableB
  have hMB := hB.μBus_le
  refine (busThenB4_le (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) hcl input hB
    (verifierLayout prog s) ((pushDepth_le hlay.bounds).trans (by norm_num))
    (CK := N + Cl + M * (R + 2) + 2 * (leanIsaWith prog s fl).μBus + J +
      1400 + 11 * (3 * N + 4)) (fun w ↦ ?_) (by omega)).mono (by omega)
  have := lenTest_le w.point (leanIsaWith prog s fl).μBus
  have := lenTest_le w.values 3
  have := lenTest_le w.memory 3
  exact iteD_le' _ _ (fun hw ↦ tablePhaseB_le _ _ hcl input hB _ hlay hn w (by
    have := hw.1; omega)) (by omega)

end
end Recursion.Steps
