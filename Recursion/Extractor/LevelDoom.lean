/-
  Recursion.Extractor.LevelDoom

  The runs of a WHIR level after its fold rounds, and the doom of leanVM's level specifications at
  the boundaries and group ends of a level.
-/

module

public import Recursion.Extractor.SpecDoom

/-!
# The doom along a level

**The runs.** After the fold rounds of a level with a next commitment, a run of `midStep` is the
commitment `ec`, the out-of-domain point's samples `lz`, the answer's read `ly`, its intro
polynomial `lhy`, the proof of work `eg`, the query group `lq` and the query intro polynomial `lhq`
(`MidRun`, `midRun_of_retSplit`). After the fold rounds of the last level, a run of `finStep` is the
residual's reads `lres`, the proof of work `eg` and the query group `lq` (`FinRun`).

**The doom of a level with a next commitment** (`midSpec`), from the level's start:

* at the end of the fold rounds (`b`), it gives `AfterFold` (`midSpec_D_b`);
* after the next commitment (`m`), it is `MidC` (`midTail_D_m`);
* after the out-of-domain point (`o`), it is `OodC` (`midTail_D_o`);
* after the proof of work (`g`), it is the answer's sum and `OodC` (`midTail_D_g`);
* at the end of the query group (`e`), it is `GlueC` (`midTail_D_e`);
* past the query intro polynomial, it is the next level's (`midTail_D_next`).

**The doom of the last level** (`finSpec`): `AfterFold` at the end of the fold rounds
(`finSpec_D_b`), the residual's length and `AfterFold` after the proof of work (`finTail_D_g`), and
`GlueFinC` at the end of the query group (`finTail_D_e`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open VerifierProgram

@[expose] public section

/-! ## Programs that are no return -/

theorem sampleChallenges_ne_ret {n : ℕ} (hn : 1 ≤ n) (a : List E) :
    sampleChallenges n ≠ .ret a := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  simp only [sampleChallenges, bind_eq, sampleChallenge] at h
  cases h

theorem readScalars_ne_ret {n : ℕ} (hn : 0 < n) (a : List E) : readScalars n ≠ .ret a := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  simp only [readScalars, bind_eq, readScalar] at h
  cases h

theorem queryFrag_ne_ret (d t i : ℕ) (a : List ℕ × E × List (List K)) :
    queryFrag d t i ≠ .ret a := by
  intro h
  obtain ⟨qs, -, h2⟩ := EndToEnd.Sound.bind_eq_ret_iff h
  simp only [bind_eq, sampleChallenge] at h2
  cases h2

theorem after_nil {α : Type} (p : VerifierProgram α) : p.after [] = some p := by
  cases p <;> rfl

theorem retSplit_nil_eq_none {α : Type} {p : VerifierProgram α} (hp : ∀ a, p ≠ .ret a) :
    p.retSplit [] = none :=
  EndToEnd.Sound.retSplit_eq_none_of_after (by cases p <;> rfl) hp

/-- A program of one move returns after one event. -/
theorem after_eq_ret_single {α : Type} {p : VerifierProgram α} {l : List Ev} {a : α}
    (h : p.after l = some (.ret a)) (hp : ∀ e es b, p.after (e :: es) = some (.ret b) → es = [])
    (h0 : ∀ b, p ≠ .ret b) : ∃ e, l = [e] := by
  rcases l with _ | ⟨e, es⟩
  · simp only [after, Option.some.injEq] at h
    exact absurd h (h0 a)
  · exact ⟨e, by rw [hp e es a h]⟩

theorem readCommitment_after_ret {ht w : ℕ} {l : List Ev} (h : (readCommitment ht w).after l = some (.ret ())) :
    ∃ e, l = [e] := by
  refine after_eq_ret_single h (fun e es b hb ↦ ?_) (fun b hb ↦ by cases hb)
  cases e <;> simp only [readCommitment, after, reduceCtorEq] at hb
  split at hb
  · cases es with
    | nil => rfl
    | cons e es => cases e <;> simp [after] at hb
  · simp at hb

theorem grind_after_ret {l : List Ev} (h : (grindProofOfWork Whir.queryGrindingBits).after l = some (.ret ())) :
    ∃ e, l = [e] := by
  have hb : Whir.queryGrindingBits ≠ 0 := by decide
  refine after_eq_ret_single h (fun e es b he ↦ ?_) (fun b he ↦ ?_)
  · simp only [grindProofOfWork, hb, ↓reduceIte] at he
    cases e <;> simp only [after, reduceCtorEq] at he
    split at he
    · cases es with
      | nil => rfl
      | cons e es => cases e <;> simp [after] at he
    · simp at he
  · simp only [grindProofOfWork, hb, ↓reduceIte] at he
    cases he

/-! ## The runs after the fold rounds -/

/-- **A run of a level with a next commitment, after its fold rounds**, with the values `m`. -/
structure MidRun (μ i : ℕ) (level next : Whir.Level) (r : WhirStateT × List E) (m : MidValues) where
  /-- The next commitment. -/
  ec : Ev
  /-- The out-of-domain point's samples. -/
  lz : List Ev
  /-- The out-of-domain answer's read. -/
  ly : List Ev
  /-- The answer's intro polynomial. -/
  lhy : List Ev
  /-- The proof of work. -/
  eg : Ev
  /-- The query group. -/
  lq : List Ev
  /-- The query intro polynomial. -/
  lhq : List Ev
  hc : (readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate)
    (3 * 2 ^ next.fold)).after [ec] = some (.ret ())
  hz : (sampleChallenges (μ - r.1.folds.length)).after lz = some (.ret m.z)
  hy : readScalar.after ly = some (.ret m.y)
  hhy : (sumcheckRoundPoly 3 m.y none).after lhy = some (.ret m.hy)
  hg : (grindProofOfWork Whir.queryGrindingBits).after [eg] = some (.ret ())
  hq : (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).after lq =
    some (.ret (m.qs, m.lam, m.rows))
  hhq : (sumcheckRoundPoly 3 (enfOf i r.2 m.qs m.lam m.rows) none).after lhq = some (.ret m.hq)

/-- The events of a run of a level after its fold rounds. -/
def MidRun.events {μ i : ℕ} {level next : Whir.Level} {r : WhirStateT × List E} {m : MidValues}
    (run : MidRun μ i level next r m) : List Ev :=
  [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg] ++ run.lq ++ run.lhq

/-- **A run of the last level, after its fold rounds**, up to its query group, with the values
`f`. -/
structure FinRun (μ i : ℕ) (level : Whir.Level) (r : WhirStateT × List E) (f : FinValues) where
  /-- The residual's reads. -/
  lres : List Ev
  /-- The proof of work. -/
  eg : Ev
  /-- The query group. -/
  lq : List Ev
  hres : (readScalars (2 ^ (μ - r.1.folds.length))).after lres = some (.ret f.residual)
  hg : (grindProofOfWork Whir.queryGrindingBits).after [eg] = some (.ret ())
  hq : (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).after lq =
    some (.ret (f.qs, f.lam, f.rows))

/-- The events of a run of the last level after its fold rounds, up to its query group. -/
def FinRun.events {μ i : ℕ} {level : Whir.Level} {r : WhirStateT × List E} {f : FinValues}
    (run : FinRun μ i level r f) : List Ev :=
  run.lres ++ [run.eg] ++ run.lq

/-- `ret a` returns `b` only at the empty history, with `a = b`. -/
theorem ret_after_ret {α : Type} {a b : α} {l : List Ev} (h : (VerifierProgram.ret a).after l =
    some (.ret b)) : l = [] ∧ a = b := by
  rcases l with _ | ⟨e, es⟩
  · simp only [after, Option.some.injEq, VerifierProgram.ret.injEq] at h
    exact ⟨rfl, h⟩
  · cases e <;> simp [after] at h

/-- **`midStep` returns along a run of the level after its fold rounds.** -/
theorem midRun_of_retSplit {μ i : ℕ} {level next : Whir.Level} {r : WhirStateT × List E}
    {l l₃ l₄ : List Ev} {m : MidValues} (h : (midStep μ i level next r).retSplit l = some (m, l₃, l₄)) :
    ∃ run : MidRun μ i level next r m, l₃ = run.events := by
  obtain ⟨-, ha⟩ := retSplit_eq_some_iff.1 h
  simp only [midStep, bind_eq, pure_eq] at ha
  obtain ⟨_, l1, n1, rfl, hc, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨z, l2, n2, rfl, hz, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨y, l3, n3, rfl, hy, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨hy', l4, n4, rfl, hhy, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨_, l5, n5, rfl, hg, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨qs, l6, n6, rfl, hqs, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨lam, l7, n7, rfl, hlam, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨rows, l8, n8, rfl, hrows, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨hq, l9, n9, rfl, hhq, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨rfl, rfl⟩ := ret_after_ret ha
  obtain ⟨ec, rfl⟩ := readCommitment_after_ret hc
  obtain ⟨eg, rfl⟩ := grind_after_ret hg
  have hq' : (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).after
      (l6 ++ l7 ++ l8) = some (.ret (qs, lam, rows)) := by
    unfold queryFrag
    simp only [bind_eq]
    rw [List.append_assoc, after_bind_append _ hqs, after_bind_append _ hlam,
      ← List.append_nil l8, after_bind_append _ hrows]
    rfl
  exact ⟨⟨ec, l2, l3, l4, eg, l6 ++ l7 ++ l8, l9, hc, hz, hy, hhy, hg, hq', hhq⟩,
    by simp [MidRun.events]⟩

/-- **`finStep` returns along a run of the last level after its fold rounds.** -/
theorem finRun_of_retSplit {μ i : ℕ} {level : Whir.Level} {r : WhirStateT × List E}
    {l l₃ l₄ : List Ev} {f : FinValues} (h : (finStep μ i level r).retSplit l = some (f, l₃, l₄)) :
    ∃ run : FinRun μ i level r f, l₃ = run.events := by
  obtain ⟨-, ha⟩ := retSplit_eq_some_iff.1 h
  simp only [finStep, bind_eq, pure_eq] at ha
  obtain ⟨res, l1, n1, rfl, hres, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨_, l5, n5, rfl, hg, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨qs, l6, n6, rfl, hqs, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨lam, l7, n7, rfl, hlam, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨rows, l8, n8, rfl, hrows, ha⟩ := after_bind_eq_ret _ _ _ ha
  obtain ⟨rfl, rfl⟩ := ret_after_ret ha
  obtain ⟨eg, rfl⟩ := grind_after_ret hg
  have hq' : (queryFrag (μ - r.1.folds.length + level.logInvRate) level.queries i).after
      (l6 ++ l7 ++ l8) = some (.ret (qs, lam, rows)) := by
    unfold queryFrag
    simp only [bind_eq]
    rw [List.append_assoc, after_bind_append _ hqs, after_bind_append _ hlam,
      ← List.append_nil l8, after_bind_append _ hrows]
    rfl
  exact ⟨⟨l1, eg, l6 ++ l7 ++ l8, hres, hg, hq'⟩, by simp [FinRun.events]⟩

/-! ## The doom of a level with a next commitment -/

/-- A program that is no return returns only after events. -/
theorem ne_nil_of_after_ret {α : Type} {p : VerifierProgram α} {l : List Ev} {a : α}
    (h : p.after l = some (.ret a)) (hp : ∀ b, p ≠ .ret b) : l ≠ [] := by
  rintro rfl
  simp only [after, Option.some.injEq] at h
  exact hp a h

section Mid

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {level next : Whir.Level}
  {rest : List Whir.Level} {pre : ℕ} {εmax : ENNReal}
  (H : MidHyp μ ℓ₀ w P P' level next pre) (hεF : eFold P level.fold ≤ εmax)
  (hεO : eOod P' P.κ ≤ εmax) (hOlt : eOod P' P.κ < 1) (hQlt : eQuery P P' level.queries < 1)
  (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQuery P P' level.queries ≤ εmax)
  (K : ∀ s', Spec (whirLevelsT μ ℓ₀ w (i + 1) (next :: rest) s')
    (fun h ↦ LevelPre μ ℓ₀ w (i + 1) P' next.fold (pre + level.fold) s' (commits h))
    (fun _ _ ↦ False) εmax εmax 0)

include H hεF hεO hOlt hQlt hεQ K in
/-- **Past the fold rounds**, the doom of a level is that of its moves after them. -/
theorem midSpec_D_past (s : WhirStateT) {h₀ l₁ l₂ : List Ev} {r : WhirStateT × List E}
    (hf : (foldRoundsT level.fold s []).after l₁ = some (.ret r)) (hne : l₂ ≠ []) :
    (midSpec H hεF hεO hOlt hQlt hεQ K s).D h₀ (l₁ ++ l₂) ↔
      (midTailSpec H hεO hOlt hQlt hεQ K r).D (h₀ ++ l₁) l₂ := by
  simp only [midSpec]
  exact bind'_D_after hf hne

include H hεF hεO hOlt hQlt hεQ K in
/-- **At the end of the fold rounds** (`b`), the doom of a level gives `AfterFold`. -/
theorem midSpec_D_b (s : WhirStateT) {h₀ l₁ : List Ev} {r : WhirStateT × List E}
    (hf : (foldRoundsT level.fold s []).after l₁ = some (.ret r))
    (hD : (midSpec H hεF hεO hOlt hQlt hεQ K s).D h₀ l₁) :
    AfterFold μ ℓ₀ w i P level.fold pre r (commits (h₀ ++ l₁)) := by
  simp only [midSpec] at hD
  have h2 := ((bind'_D_ret hf).1 hD).2
  simp only [midTailSpec] at h2
  exact (bind'_D_inside (retSplit_nil_eq_none fun _ h ↦ by cases h)).1 h2

include H hεO hOlt hQlt hεQ K in
/-- **After the next commitment** (`m`), the doom of a level's moves is `MidC`. -/
theorem midTail_D_m {r : WhirStateT × List E} {m : MidValues}
    (run : MidRun μ i level next r m) (hκ : 1 ≤ μ - r.1.folds.length) (h : List Ev) :
    (midTailSpec H hεO hOlt hQlt hεQ K r).D h [run.ec] ↔
      MidC μ ℓ₀ w i P P' level.fold next.fold pre r (commits (h ++ [run.ec])) := by
  rw [midTailSpec]
  refine (bind'_D_ret run.hc).trans ⟨fun hD ↦ hD.1, fun hD ↦ ⟨hD, ?_⟩⟩
  refine (bind'_D_inside (retSplit_nil_eq_none (sampleChallenges_ne_ret hκ))).2 ?_
  simp only [mono_D]
  show Spec.noMoveD (sampleChallenges (μ - r.1.folds.length))
    (fun z h ↦ OodC μ ℓ₀ w i P P' level.fold next.fold pre r z (commits h)) _ _
  exact noMoveD_of_not_ret (after_nil _) (sampleChallenges_ne_ret hκ)

include H hεO hOlt hQlt hεQ K in
/-- **After the out-of-domain point** (`o`), the doom of a level's moves is `OodC`. -/
theorem midTail_D_o {r : WhirStateT × List E} {m : MidValues}
    (run : MidRun μ i level next r m) (hκ : 1 ≤ μ - r.1.folds.length) (h : List Ev) :
    (midTailSpec H hεO hOlt hQlt hεQ K r).D h ([run.ec] ++ run.lz) ↔
      OodC μ ℓ₀ w i P P' level.fold next.fold pre r m.z (commits (h ++ [run.ec] ++ run.lz)) := by
  rw [midTailSpec]
  refine (bind'_D_after run.hc (ne_nil_of_after_ret run.hz (sampleChallenges_ne_ret hκ))).trans ?_
  refine (bind'_D_ret run.hz).trans ?_
  simp only [mono_D]
  show Spec.noMoveD (sampleChallenges (μ - r.1.folds.length))
    (fun z h ↦ OodC μ ℓ₀ w i P P' level.fold next.fold pre r z (commits h)) _ _ ∧ _ ↔ _
  rw [noMoveD_ret run.hz, List.append_assoc]
  refine ⟨fun hD ↦ hD.1, fun hD ↦ ⟨hD, ?_⟩⟩
  refine (bind'_D_inside (retSplit_nil_eq_none fun _ h ↦ by cases h)).2 ?_
  exact (readInv_D_nil _ _ _).2 hD

include H hεO hOlt hQlt hεQ K in
/-- **After the proof of work** (`g`), the doom of a level's moves is the answer's sum and
`OodC`. -/
theorem midTail_D_g {r : WhirStateT × List E} {m : MidValues}
    (run : MidRun μ i level next r m) (h : List Ev) :
    (midTailSpec H hεO hOlt hQlt hεQ K r).D h
        ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++ [run.eg])))) ↔
      QuadOK m.hy m.y ∧ OodC μ ℓ₀ w i P P' level.fold next.fold pre r m.z
        (commits (h ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg])) := by
  rw [midTailSpec]
  refine (bind'_D_after run.hc (by simp)).trans ?_
  refine (bind'_D_after run.hz (by simp)).trans ?_
  refine (bind'_D_after run.hy (by simp)).trans ?_
  refine (bind'_D_after run.hhy (by simp)).trans ?_
  refine (bind'_D_ret run.hg).trans ⟨fun hD ↦ hD.1, fun hD ↦ ⟨hD, ?_⟩⟩
  simp only [EndToEnd.Sound.Spec.congr_D]
  rw [midQuerySpec]
  refine (bind'_D_inside (retSplit_nil_eq_none (queryFrag_ne_ret _ _ _))).2 ?_
  simp only [mono_D]
  show Spec.noMoveD (queryFrag _ _ _)
    (fun g h ↦ GlueC μ ℓ₀ w i P P' level.fold next.fold pre r m.z m.y m.hy g (commits h)) _ _
  exact noMoveD_of_not_ret (after_nil _) (queryFrag_ne_ret _ _ _)

include H hεO hOlt hQlt hεQ K in
/-- **At the end of the query group** (`e`), the doom of a level's moves is `GlueC`. -/
theorem midTail_D_e {r : WhirStateT × List E} {m : MidValues}
    (run : MidRun μ i level next r m) (h : List Ev) :
    (midTailSpec H hεO hOlt hQlt hεQ K r).D h
        ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++ ([run.eg] ++ run.lq))))) ↔
      GlueC μ ℓ₀ w i P P' level.fold next.fold pre r m.z m.y m.hy (m.qs, m.lam, m.rows)
        (commits (h ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg] ++ run.lq)) := by
  have hq : run.lq ≠ [] := ne_nil_of_after_ret run.hq (queryFrag_ne_ret _ _ _)
  rw [midTailSpec]
  refine (bind'_D_after run.hc (by simp)).trans ?_
  refine (bind'_D_after run.hz (by simp)).trans ?_
  refine (bind'_D_after run.hy (by simp)).trans ?_
  refine (bind'_D_after run.hhy (by simp)).trans ?_
  refine (bind'_D_after run.hg hq).trans ?_
  simp only [EndToEnd.Sound.Spec.congr_D]
  rw [midQuerySpec]
  refine (bind'_D_ret run.hq).trans ?_
  simp only [mono_D]
  show Spec.noMoveD (queryFrag _ _ _)
    (fun g h ↦ GlueC μ ℓ₀ w i P P' level.fold next.fold pre r m.z m.y m.hy g (commits h)) _ _ ∧
      _ ↔ _
  rw [noMoveD_ret run.hq]
  refine ⟨fun hD ↦ hD.1, fun hD ↦ ⟨hD, ?_⟩⟩
  rw [bind'_D_inside (retSplit_nil_eq_none fun _ h ↦ by
    simp only [sumcheckRoundPoly, bind_eq, readScalar] at h; cases h)]
  exact (roundPolyInv_D_nil _ _ _ _).2 hD

include H hεO hOlt hQlt hεQ K in
/-- **Past the query intro polynomial**, the doom of a level's moves is the next level's. -/
theorem midTail_D_next {r : WhirStateT × List E} {m : MidValues}
    (run : MidRun μ i level next r m) (h : List Ev) {l' : List Ev} (hne : l' ≠ []) :
    (midTailSpec H hεO hOlt hQlt hεQ K r).D h
        ([run.ec] ++ (run.lz ++ (run.ly ++ (run.lhy ++ ([run.eg] ++ (run.lq ++ (run.lhq ++ l'))))))) ↔
      (K (glueMid μ i r m.z m.y m.hy m.qs m.lam m.rows m.hq)).D
        (h ++ [run.ec] ++ run.lz ++ run.ly ++ run.lhy ++ [run.eg] ++ run.lq ++ run.lhq) l' := by
  rw [midTailSpec]
  refine (bind'_D_after run.hc (by simp)).trans ?_
  refine (bind'_D_after run.hz (by simp)).trans ?_
  refine (bind'_D_after run.hy (by simp)).trans ?_
  refine (bind'_D_after run.hhy (by simp)).trans ?_
  refine (bind'_D_after run.hg fun he ↦
    hne (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 he).2).2).trans ?_
  simp only [EndToEnd.Sound.Spec.congr_D]
  rw [midQuerySpec]
  refine (bind'_D_after run.hq fun he ↦ hne (List.append_eq_nil_iff.1 he).2).trans ?_
  exact bind'_D_after run.hhq hne

end Mid

/-! ## The doom of the last level -/

section Fin

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {level : Whir.Level} {pre : ℕ}
  {εmax : ENNReal} (H : FinHyp μ ℓ₀ w P level pre) (hεF : eFold P level.fold ≤ εmax)
  (hQlt : eQueryFinal P level.queries < 1)
  (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQueryFinal P level.queries ≤ εmax)
  (hεT : eTail ≤ εmax)

include H hεF hQlt hεQ hεT in
/-- **Past the fold rounds**, the doom of the last level is that of its moves after them. -/
theorem finSpec_D_past (s : WhirStateT) {h₀ l₁ l₂ : List Ev} {r : WhirStateT × List E}
    (hf : (foldRoundsT level.fold s []).after l₁ = some (.ret r)) (hne : l₂ ≠ []) :
    (finSpec (i := i) H hεF hQlt hεQ hεT s).D h₀ (l₁ ++ l₂) ↔
      (finTailSpec (i := i) H hQlt hεQ hεT r).D (h₀ ++ l₁) l₂ := by
  simp only [finSpec]
  exact bind'_D_after hf hne

include H hεF hQlt hεQ hεT in
/-- **At the end of the fold rounds** (`b`), the doom of the last level gives `AfterFold`. -/
theorem finSpec_D_b (s : WhirStateT) {h₀ l₁ : List Ev} {r : WhirStateT × List E}
    (hf : (foldRoundsT level.fold s []).after l₁ = some (.ret r))
    (hD : (finSpec (i := i) H hεF hQlt hεQ hεT s).D h₀ l₁) :
    AfterFold μ ℓ₀ w i P level.fold pre r (commits (h₀ ++ l₁)) := by
  simp only [finSpec] at hD
  have h2 := ((bind'_D_ret hf).1 hD).2
  simp only [finTailSpec] at h2
  rw [bind'_D_inside (retSplit_nil_eq_none (readScalars_ne_ret (Nat.two_pow_pos _)))] at h2
  exact (readNInv_D_nil _ _ _ _).1 h2

include H hQlt hεQ hεT in
/-- **After the proof of work** (`g`), the doom of the last level's moves is the residual's
length and `AfterFold`. -/
theorem finTail_D_g {r : WhirStateT × List E} {f : FinValues} (run : FinRun μ i level r f)
    (h : List Ev) :
    (finTailSpec (i := i) H hQlt hεQ hεT r).D h (run.lres ++ [run.eg]) ↔
      f.residual.length = 2 ^ (μ - r.1.folds.length) ∧
        AfterFold μ ℓ₀ w i P level.fold pre r (commits (h ++ run.lres ++ [run.eg])) := by
  rw [finTailSpec]
  refine (bind'_D_after run.hres (by simp)).trans ?_
  refine (bind'_D_ret run.hg).trans ⟨fun hD ↦ hD.1, fun hD ↦ ⟨hD, ?_⟩⟩
  simp only [EndToEnd.Sound.Spec.congr_D]
  rw [finQuerySpec]
  refine (bind'_D_inside (retSplit_nil_eq_none (queryFrag_ne_ret _ _ _))).2 ?_
  simp only [mono_D]
  show Spec.noMoveD (queryFrag _ _ _)
    (fun g h ↦ GlueFinC μ ℓ₀ w i P level.fold pre r f.residual g (commits h)) _ _
  exact noMoveD_of_not_ret (after_nil _) (queryFrag_ne_ret _ _ _)

include H hQlt hεQ hεT in
/-- **At the end of the query group** (`e`), the doom of the last level's moves is
`GlueFinC`. -/
theorem finTail_D_e {r : WhirStateT × List E} {f : FinValues} (run : FinRun μ i level r f)
    (h : List Ev) :
    (finTailSpec (i := i) H hQlt hεQ hεT r).D h (run.lres ++ ([run.eg] ++ run.lq)) ↔
      GlueFinC μ ℓ₀ w i P level.fold pre r f.residual (f.qs, f.lam, f.rows)
        (commits (h ++ run.lres ++ [run.eg] ++ run.lq)) := by
  have hq : run.lq ≠ [] := ne_nil_of_after_ret run.hq (queryFrag_ne_ret _ _ _)
  rw [finTailSpec]
  refine (bind'_D_after run.hres (by simp)).trans ?_
  refine (bind'_D_after run.hg hq).trans ?_
  simp only [EndToEnd.Sound.Spec.congr_D]
  rw [finQuerySpec]
  refine (bind'_D_ret run.hq).trans ?_
  simp only [mono_D]
  show Spec.noMoveD (queryFrag _ _ _)
    (fun g h ↦ GlueFinC μ ℓ₀ w i P level.fold pre r f.residual g (commits h)) _ _ ∧ _ ↔ _
  rw [noMoveD_ret run.hq]
  refine ⟨fun hD ↦ hD.1, fun hD ↦ ⟨hD, ?_⟩⟩
  rw [bind'_D_inside (retSplit_nil_eq_none fun _ h ↦ by
    simp only [sumcheckRoundPoly, bind_eq, readScalar] at h; cases h)]
  exact (roundPolyInv_D_nil _ _ _ _).2 hD

end Fin

end
end Recursion
