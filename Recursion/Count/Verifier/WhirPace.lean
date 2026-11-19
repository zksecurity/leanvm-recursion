/-
  Recursion.Count.Verifier.WhirPace

  The counted WHIR opening pays for its computation.
-/

module

public import Recursion.Count.Verifier.Whir
public import Recursion.Count.Verifier.KeccakPace

/-!
# The WHIR opening, paced

Every admissible ladder has at most `8` levels, each folding at most `6` variables and querying at
most `256` positions at a depth of `1` to `64` bits (`ladder_pace`, decided over the `60`
admissible pairs). A level's state keeps a quadratic of at most five coefficients, at most `30`
folds and at most `16` glued claims, each of an equality or an induced shape on at most `30`
message coordinates and `256` queries (`WhirOK`).
-/

namespace Recursion.CV

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Recursion.Counted Recursion.CProgram

@[expose] public section

/-! ## The ladder -/

/-- The levels' bounds: each folds at most `6` of the remaining variables, queries `1` to `256`
positions at a depth of `1` to `64` bits. -/
def levelsPaceB : ℕ → List Whir.Level → Bool
  | _, [] => true
  | μ, level :: rest =>
    decide (level.fold ≤ 6 ∧ level.fold ≤ μ ∧ 1 ≤ level.queries ∧ level.queries ≤ 256 ∧
      1 ≤ μ - level.fold + level.logInvRate ∧ μ - level.fold + level.logInvRate ≤ 64) &&
      levelsPaceB (μ - level.fold) rest

/-- **Every admissible ladder is within the pacing bounds.** -/
theorem ladder_pace {μ R : ℕ} {levels : List Whir.Level} (h : Whir.ladder μ R = some levels) :
    μ ≤ 30 ∧ levels.length ≤ 8 ∧ levelsPaceB μ levels = true := by
  by_cases hadm : Whir.Admissible μ R
  · have key : ∀ μ < Whir.maxLogStack + 1, ∀ r < 5, Whir.Admissible μ r →
        ∀ levels, Whir.ladder μ r = some levels →
          (decide (levels.length ≤ 8) && levelsPaceB μ levels) = true := by
      decide +kernel
    have hk := key μ (Nat.lt_succ_of_le hadm.2.1) R (Nat.lt_succ_of_le hadm.2.2.2) hadm levels h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨hadm.2.1, hk.1, hk.2⟩
  · simp [Whir.ladder, hadm] at h

/-! ## Fold and tail rounds -/

theorem pays_foldRoundsTC : ∀ (n : ℕ) (s : WhirStateT) (lf : List E), s.quad.length ≤ 5 →
    s.folds.length + n ≤ 64 → lf.length + n ≤ 64 →
    Pays 0 0 (foldRoundsTC n s lf) fun r ↦ r.1.quad.length ≤ 5 ∧
      r.1.folds.length = s.folds.length + n ∧ r.2.length = lf.length + n
  | 0, s, lf, hq, _, _ => Pays.ret (Q := fun r : WhirStateT × List E ↦ r.1.quad.length ≤ 5 ∧
      r.1.folds.length = s.folds.length + 0 ∧ r.2.length = lf.length + 0) ⟨hq, rfl, rfl⟩
  | n + 1, s, lf, hq, hf, hl => by
    intro c
    rw [foldRoundsTC]
    cexec
    intro ch
    refine ⟨by parith, Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame
      200).at_ (by parith)) fun quad d ⟨hquad, hd⟩ ↦ ?_⟩
    cexec
    refine ⟨by parith, ((pays_foldRoundsTC n _ _ (by simpa using hquad) (by simp; omega)
      (by simp; omega)).at_ (Nat.zero_le _)).mono le_rfl fun _ _ _ h hd' ↦
        ⟨⟨h.1.1, by rw [h.1.2.1]; simp; omega, by rw [h.1.2.2]; simp; omega⟩, by parith⟩⟩

theorem pays_tailRoundsTC : ∀ (n : ℕ) (target : E) (quad : List E), quad.length ≤ 5 →
    Pays 0 0 (tailRoundsTC n target quad) fun r ↦ r.1.length = n
  | 0, _, _, _ => Pays.ret (Q := fun r : List E × E ↦ r.1.length = 0) rfl
  | n + 1, _, quad, hq => by
    intro c
    rw [tailRoundsTC]
    cexec
    intro ch
    refine ⟨by parith, ?_⟩
    split
    · cexec; exact ⟨by simp_all, by parith⟩
    · refine Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame 0).at_
        (by parith)) fun q d ⟨hqd, hd⟩ ↦ ?_
      refine Paced.bind ((pays_tailRoundsTC n _ q (by omega)).at_ (Nat.zero_le _))
        fun r d' ⟨hr, hd'⟩ ↦ ?_
      obtain ⟨rest, t⟩ := r
      cexec
      exact ⟨by simpa using hr, by parith⟩

theorem pays_foldRoundsC : ∀ (n : ℕ) (s : WhirState) (lf : List E), s.runningQuad.length ≤ 5 →
    s.folds.length + n ≤ 64 → lf.length + n ≤ 64 →
    Pays 0 0 (foldRoundsC n s lf) fun r ↦ r.1.runningQuad.length ≤ 5 ∧
      r.1.folds.length = s.folds.length + n ∧ r.2.length = lf.length + n ∧ r.1.glued = s.glued
  | 0, s, lf, hq, _, _ => Pays.ret (Q := fun r : WhirState × List E ↦ r.1.runningQuad.length ≤ 5 ∧
      r.1.folds.length = s.folds.length + 0 ∧ r.2.length = lf.length + 0 ∧ r.1.glued = s.glued)
      ⟨hq, rfl, rfl, rfl⟩
  | n + 1, s, lf, hq, hf, hl => by
    intro c
    rw [foldRoundsC]
    cexec
    intro ch
    refine ⟨by parith, Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame
      200).at_ (by parith)) fun quad d ⟨hquad, hd⟩ ↦ ?_⟩
    cexec
    refine ⟨by parith, ((pays_foldRoundsC n _ _ (by simpa using hquad) (by simp; omega)
      (by simp; omega)).at_ (Nat.zero_le _)).mono le_rfl fun _ _ _ h hd' ↦
        ⟨⟨h.1.1, by rw [h.1.2.1]; simp; omega, by rw [h.1.2.2.1]; simp; omega, h.1.2.2.2⟩,
          by parith⟩⟩

theorem pays_tailRoundsC : ∀ (n : ℕ) (quad : List E), quad.length ≤ 5 →
    Pays 0 0 (tailRoundsC n quad) fun r ↦ r.1.length = n
  | 0, _, _ => Pays.fail
  | n + 1, quad, hq => by
    intro c
    rw [tailRoundsC]
    cexec
    intro ch
    refine ⟨by parith, ?_⟩
    split
    · cexec; exact ⟨by simp_all, by parith⟩
    · refine Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame 0).at_
        (by parith)) fun q d ⟨hqd, hd⟩ ↦ ?_
      refine Paced.bind ((pays_tailRoundsC n q (by omega)).at_ (Nat.zero_le _))
        fun r d' ⟨hr, hd'⟩ ↦ ?_
      obtain ⟨rest, t⟩ := r
      cexec
      exact ⟨by simpa using hr, by parith⟩

/-! ## The levels -/

theorem glue_glued (lam : E) (s : WhirState) (pending : List (List E × (List E → E))) :
    (glue lam s pending).glued.length = s.glued.length + pending.length := by
  unfold glue
  generalize (1 : E) = x
  induction pending generalizing s x with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem glue_quad (lam : E) (s : WhirState) (pending : List (List E × (List E → E))) :
    (glue lam s pending).runningQuad.length ≤ s.runningQuad.length := by
  unfold glue
  generalize (1 : E) = x
  induction pending generalizing s x with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    refine (ih _ _).trans ?_
    simp only [List.length_zipWith]
    omega

theorem glue_folds' (lam : E) (s : WhirState) (pending : List (List E × (List E → E))) :
    (glue lam s pending).folds = s.folds := by
  unfold glue
  generalize (1 : E) = x
  induction pending generalizing s x with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih _ _

/-- A glued claim's shape within the bounds: an equality, or induced on at most `30` message
coordinates and `256` queries. -/
def ShapeOK (sh : WShape) : Prop := ∀ P, sh.price P ≤ inducedEvalPrice 30 256 P

theorem shapeOK_eq : ShapeOK .eq := fun P ↦ by
  simp only [WShape.price, inducedEvalPrice]; nlinarith

theorem shapeOK_induced {n Q : ℕ} (hn : n ≤ 30) (hQ : Q ≤ 256) : ShapeOK (.induced n Q) := fun P ↦ by
  simp only [WShape.price, inducedEvalPrice]
  have : 4 * n * n ≤ 4 * 30 * 30 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hn
  have : Q * (12 * P + 8) ≤ 256 * (12 * P + 8) := Nat.mul_le_mul hQ le_rfl
  omega

theorem inducedEvalPrice_le {P : ℕ} (hP : P ≤ 64) : inducedEvalPrice 30 256 P ≤ 209088 := by
  unfold inducedEvalPrice
  omega

theorem finalPrice_le {bp : ℕ → ℕ} {s : WhirState} {shapes : List WShape} {tail residual : List E}
    (hbp : bp (s.folds.length + tail.length) ≤ 2 ^ 30) (hP : s.folds.length + tail.length ≤ 64)
    (hsh : ∀ sh ∈ shapes, ShapeOK sh) (hl : shapes.length ≤ 16) (hr : residual.length ≤ 2 ^ 30) :
    finalPrice bp s shapes tail residual ≤ 2 ^ 34 := by
  unfold finalPrice
  have hS : (shapes.map fun sh ↦ sh.price (s.folds.length + tail.length) + s.folds.length +
      tail.length + 5).sum ≤ shapes.length * 209157 := by
    refine list_sum_le fun sh hsh' ↦ ?_
    have := (hsh sh hsh' (s.folds.length + tail.length)).trans (inducedEvalPrice_le hP)
    omega
  have : shapes.length * 209157 ≤ 16 * 209157 := Nat.mul_le_mul_right _ hl
  omega

theorem enforcedPrice_le {words : List (List K)} {lf : List E} {Q : ℕ} (hw : RowsShaped words)
    (hlf : lf.length ≤ 6) (hQ : Q ≤ 256) : enforcedPrice words lf Q ≤ 2 ^ 18 := by
  unfold enforcedPrice eqKPrice
  have h2 : 2 ^ lf.length ≤ 64 := (Nat.pow_le_pow_right (by omega) hlf).trans (by norm_num)
  have hS : (words.map fun w ↦ 3 * w.length + 2 * 2 ^ lf.length + 20).sum ≤ words.length * 916 :=
    list_sum_le fun w hw' ↦ by have := hw.2 w hw'; omega
  have : words.length * 916 ≤ 256 * 916 := Nat.mul_le_mul_right _ hw.1
  omega

theorem gluePrice_le {s : WhirState} {n : ℕ} (hn : n ≤ 2) (hg : s.glued.length ≤ 16)
    (hf : s.folds.length ≤ 30) (hq : s.runningQuad.length ≤ 5) : gluePrice s n ≤ 300 := by
  unfold gluePrice
  have : (n + 1) * (s.glued.length + s.folds.length + 3 * s.runningQuad.length + 20) ≤ 3 * 81 :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **The WHIR levels** of an admissible ladder. -/
theorem pays_whirLevelsC (logN laneFolds : ℕ) (eb : List E → E) {bp : ℕ → ℕ}
    (hbp : ∀ P ≤ 64, bp P ≤ 2 ^ 30) (hN : logN ≤ 30) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirState) (shapes : List WShape),
      levelsPaceB (logN - s.folds.length) levels = true → s.folds.length ≤ logN →
      s.runningQuad.length ≤ 5 → s.glued.length + 2 * levels.length ≤ 16 →
      shapes.length + 2 * levels.length ≤ 16 → (∀ sh ∈ shapes, ShapeOK sh) →
      Pays 200 0 (whirLevelsC logN laneFolds eb bp index levels s shapes) fun _ ↦ True
  | [], _, _, _, _, _, _, _, _, _ => Pays.fail
  | level :: rest, index, s, shapes, hlv, hf, hq, hg, hs, hsh => by
    simp only [levelsPaceB, Bool.and_eq_true, decide_eq_true_eq] at hlv
    obtain ⟨⟨hf6, hfμ, hq1, hq256, hd1, hd64⟩, hrest⟩ := hlv
    simp only [List.length_cons] at hg hs
    intro c
    rw [whirLevelsC]
    simp only [bind_eq]
    refine Paced.bind ((pays_foldRoundsC level.fold s [] hq (by omega) (by simp; omega)).at_
      (by omega)) fun r d ⟨⟨hq', hf', hlf, hgl⟩, hd⟩ ↦ ?_
    obtain ⟨s1, lf⟩ := r
    simp only at hq' hf' hlf hgl
    simp only [List.length_nil, Nat.zero_add] at hlf
    have hgl' : s1.glued.length = s.glued.length := by rw [hgl]
    have hml : logN - s1.folds.length ≤ 30 := by omega
    have hdepth : 1 ≤ logN - s1.folds.length + level.logInvRate := by omega
    cases rest with
    | nil =>
      simp only [List.length_nil] at hg hs
      cexec
      refine ⟨by parith, by parith, Paced.bind ((Pays.readScalars_pos
        (n := 2 ^ (logN - s1.folds.length)) Nat.one_le_two_pow).at_ (Nat.zero_le _))
        fun res d1 ⟨hres, hd1⟩ ↦ ?_⟩
      cexec
      refine ⟨by parith, Paced.bind ((Pays.grindProofOfWork _).at_ (by parith))
        fun _ d2 ⟨_, hd2⟩ ↦ ?_⟩
      simp only [sampleQueriesC]
      refine Paced.bind ((pays_sampleQueriesAuxC hdepth level.queries level.queries).at_
        (by parith)) fun qs d3 ⟨hqs, hd3⟩ ↦ ?_
      cexec
      intro lam
      refine ⟨by omega, fun words hw ↦ ?_⟩
      have hE := enforcedPrice_le (lf := lf) (Q := qs.length) hw (by omega) (by omega)
      refine ⟨by parith, Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame
        400).at_ (by parith)) fun intro d4 ⟨_, hd4⟩ ↦ ?_⟩
      have hG := gluePrice_le (s := s1) (n := ([] ++ [(intro, fun x ↦ inducedWeight
        (logN - s1.folds.length) qs (powers lam qs.length) x)]).length) (by simp) (by omega)
        (by omega) hq'
      cexec
      set g := glue lam s1 ([] ++ [(intro, fun x ↦ inducedWeight (logN - s1.folds.length) qs
        (powers lam qs.length) x)]) with hg'
      have hgq : g.runningQuad.length ≤ 5 := (glue_quad _ _ _).trans hq'
      have hgf : g.folds = s1.folds := glue_folds' _ _ _
      refine ⟨by parith, Paced.bind (((pays_tailRoundsC _ _ hgq).frame (2 ^ 34)).at_ (by parith))
        fun r d5 ⟨hr, hd5⟩ ↦ ?_⟩
      have hF : finalPrice bp g (shapes ++ levelShapes [] (logN - s1.folds.length) qs.length) r.1
          res ≤ 2 ^ 34 := by
        refine finalPrice_le (hbp _ (by rw [hgf, hr]; omega)) (by rw [hgf, hr]; omega) ?_ ?_
          (by rw [hres]; exact Nat.pow_le_pow_right (by omega) hml)
        · intro sh hsh'
          simp only [levelShapes, List.nil_append, List.mem_append, List.mem_singleton] at hsh'
          rcases hsh' with hsh' | rfl
          · exact hsh sh hsh'
          · exact shapeOK_induced hml (by omega)
        · simp only [levelShapes, List.length_append, List.length_singleton, List.nil_append]
          omega
      cexec
      exact ⟨by parith, fun _ ↦ ⟨trivial, by parith⟩⟩
    | cons next rest' =>
      have hnext := hrest
      simp only [levelsPaceB, Bool.and_eq_true, decide_eq_true_eq] at hnext
      have hn6 : next.fold ≤ 6 := hnext.1.1
      simp only [List.length_cons] at hg hs
      cexec
      refine ⟨by parith, by parith, ?_, Paced.bind ((Pays.sampleChallenges _).at_ (Nat.zero_le _))
        fun z d1 ⟨hz, hd1⟩ ↦ ?_⟩
      · simp only [levelShape]
        have : 2 ^ next.fold ≤ 64 := (Nat.pow_le_pow_right (by omega) hn6).trans (by norm_num)
        omega
      cexec
      intro y
      refine Paced.bind ((pays_sumcheckRoundPolyC (count := 3) (by omega) y none).at_ (by parith))
        fun hy d2 ⟨_, hd2⟩ ↦ ?_
      cexec
      refine ⟨by parith, Paced.bind ((Pays.grindProofOfWork _).at_ (by parith))
        fun _ d3 ⟨_, hd3⟩ ↦ ?_⟩
      simp only [sampleQueriesC]
      refine Paced.bind ((pays_sampleQueriesAuxC hdepth level.queries level.queries).at_
        (by parith)) fun qs d4 ⟨hqs, hd4⟩ ↦ ?_
      cexec
      intro lam
      refine ⟨by omega, fun words hw ↦ ?_⟩
      have hE := enforcedPrice_le (lf := lf) (Q := qs.length) hw (by omega) (by omega)
      refine ⟨by parith, Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) _ none).frame
        400).at_ (by parith)) fun intro d5 ⟨_, hd5⟩ ↦ ?_⟩
      have hG := gluePrice_le (s := s1) (n := ([(hy, fun x ↦ eqEval z x)] ++ [(intro, fun x ↦
        inducedWeight (logN - s1.folds.length) qs (powers lam qs.length) x)]).length) (by simp)
        (by omega) (by omega) hq'
      cexec
      refine ⟨by parith, ((pays_whirLevelsC logN laneFolds eb hbp hN (next :: rest') (index + 1) _ _
        ?_ ?_ ?_ ?_ ?_ ?_).at_ (by parith)).mono le_rfl fun _ _ _ h hd' ↦ ⟨trivial, by parith⟩⟩
      · have : logN - (s.folds.length + level.fold) = logN - s.folds.length - level.fold := by
          omega
        rw [glue_folds', hf', this]
        exact hrest
      · rw [glue_folds']; omega
      · exact (glue_quad _ _ _).trans hq'
      · rw [glue_glued, hgl]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [levelShapes, List.length_append, List.length_cons, List.length_nil]; omega
      · intro sh hsh'
        simp only [levelShapes, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hsh'
        rcases hsh' with hsh' | (rfl | rfl)
        · exact hsh sh hsh'
        · exact shapeOK_eq
        · exact shapeOK_induced hml (by omega)

/-! ## The opening and the verifier -/

theorem pays_verifyWhirC (logN logInvRate : ℕ) (target : E) (eb : List E → E) {bp : ℕ → ℕ}
    (hbp : ∀ P ≤ 64, bp P ≤ 2 ^ 30) :
    Pays 1300 0 (verifyWhirC logN logInvRate target eb bp) fun _ ↦ True := by
  intro c
  rw [verifyWhirC]
  cexec
  refine ⟨by omega, by omega, fun config hc ↦ ?_⟩
  obtain ⟨hN, hlen, hpace⟩ := ladder_pace hc
  refine Paced.bind (((pays_sumcheckRoundPolyC (count := 3) (by omega) target none).frame
    200).at_ (by omega)) fun quad d ⟨hq, hd⟩ ↦ ?_
  exact ((pays_whirLevelsC logN _ eb hbp hN config 0 ⟨quad, [], []⟩ []
    (by simpa using hpace) (by simp) (by simpa using hq) (by simp; omega) (by simp; omega)
    (by simp)).at_ (by omega)).mono le_rfl fun _ _ _ h _ ↦ ⟨trivial, by have := h.2; omega⟩

theorem pays_verifyStackedOpeningC (stackLog logInvRate : ℕ) {claims : List StackClaim}
    (hl : claims.length ≤ 2 ^ 20) {bp : ℕ → ℕ} (hbp : ∀ P ≤ 64, bp P ≤ 2 ^ 30) :
    Pays 0 0 (verifyStackedOpeningC stackLog logInvRate claims bp) fun _ ↦ True := by
  intro c
  rw [verifyStackedOpeningC]
  cexec
  intro x
  exact ⟨by parith, by parith, ((pays_verifyWhirC stackLog logInvRate _ _ hbp).at_
    (by parith)).mono le_rfl fun _ _ _ h _ ↦ ⟨trivial, by have := h.2; parith⟩⟩

theorem basisPrice_le {n : ℕ} {r cf : List E} (hn : n ≤ 209) (hr : r.length ≤ 43)
    (hcf : cf.length = 64) : ∀ P ≤ 64, basisPrice n r cf P ≤ 2 ^ 30 := fun P hP ↦ by
  unfold basisPrice
  rw [hcf]
  have : n * (3 * P + 2) ≤ 209 * 194 := Nat.mul_le_mul hn (by omega)
  omega

/-- **The verifier's lead**: the bus phase's layouts, and the claims' lists built. -/
def verifierLead : ℕ := 2 ^ 29

/-- **The verifier pays for its computation** on a bytecode of at most `2^35` words. -/
theorem pays_verifyExecutionClaimsC {bytecode : List K} (hb : bytecode.length ≤ 2 ^ 35)
    (pi : Digest) :
    Pays verifierLead 0 (verifyExecutionClaimsC bytecode pi) fun _ ↦ True := by
  intro c
  rw [verifyExecutionClaimsC, verifierLead]
  simp only [bind_eq]
  refine Paced.bind ((pays_readAnnouncedSizesC hb).at_ (Nat.zero_le _)) fun a d ⟨ha, hd⟩ ↦ ?_
  obtain ⟨layout, R⟩ := a
  obtain ⟨hl, hs16, hs30, hR1, hR4⟩ := ha
  simp only at hl hs16 hs30 hR1 hR4 ⊢
  refine Paced.bind ((pays_commitStackC _ _).at_ (by omega)) fun _ d1 ⟨_, hd1⟩ ↦ ?_
  refine Paced.bind ((pays_verifyBusBalanceC hl).at_ (by omega)) fun bus d2 ⟨hbus, hd2⟩ ↦ ?_
  refine Paced.bind ((pays_tablePhaseClaimsC hl hbus).at_ (Nat.zero_le _))
    fun cl d3 ⟨hcl, hd3⟩ ↦ ?_
  refine Paced.bind ((pays_publicInputPhaseC hl pi).at_ (Nat.zero_le _))
    fun pc d4 ⟨hpc, hd4⟩ ↦ ?_
  cexec
  refine ⟨by omega, ?_⟩
  have hcl' : (cl ++ pc).length ≤ 208 := by simp only [List.length_append]; omega
  have hpt' : ∀ x ∈ cl ++ pc, x.point.length ≤ 36 := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · exact hcl.2 x hx
    · exact hpc.2 x hx
  refine Paced.bind ((pays_keccakPhaseClaimsC layout hcl' hpt').at_ (by omega))
    fun r d5 ⟨hr, hd5⟩ ↦ ?_
  obtain ⟨claims, kp, ks⟩ := r
  obtain ⟨hc1, -, hkp, hks⟩ := hr
  simp only at hc1 hkp hks
  refine Paced.bind ((pays_ringSwitchDC (sv := ks) (by omega)).at_ (Nat.zero_le _))
    fun y d6 ⟨hy, hd6⟩ ↦ ?_
  obtain ⟨t, cf⟩ := y
  simp only at hy
  have hst : claims.length * 240 + 200 ≤ 209 * 240 + 200 := by omega
  have hsl : ((ringSwitchClaim layout t fun r' ↦ ringWeight kp r' cf) ::
      claims.map (·.stackClaim layout)).length ≤ 2 ^ 20 := by
    simp only [List.length_cons, List.length_map]; omega
  have hSO := (pays_verifyStackedOpeningC layout.stackLog R hsl
    (basisPrice_le hc1 hkp hy)).at_ (c := d6 - (claims.length * 240 + 200)) (Nat.zero_le _)
  cexec
  exact ⟨by omega, hSO.mono le_rfl fun _ _ _ h _ ↦ ⟨trivial, by have := h.2; omega⟩⟩

/-- **The leanVM verifier program pays for its computation.** -/
theorem pays_leanVmVerifierProgramC {bytecode : List K} (hb : bytecode.length ≤ 2 ^ 35)
    (pi : Digest) : Pays verifierLead 0 (leanVmVerifierProgramC bytecode pi) fun _ ↦ True := by
  rw [leanVmVerifierProgramC]
  exact Pays.bind0 (D₁ := 0) (D₂ := 0) (pays_verifyExecutionClaimsC hb pi)
    fun _ _ ↦ Pays.ret trivial

end
end Recursion.CV