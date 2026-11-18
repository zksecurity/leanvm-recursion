/-
  Recursion.Density.Whir

  The bad groups of leanVM's WHIR opening, read with fewer columns, have probability at most the
  opening's `εmax` at every local boundary: the union bound over readings at each group without
  openings.
-/

module

public import Recursion.Density.Rules
public import Recursion.Density.Lists
public import LeanVM.Protocol.Whir.Sound.Spec

/-!
# The union bound over readings inside the WHIR opening

Along `whirSpec` (`LeanVM.Protocol.Whir.Sound.whirSpec`) the groups of challenges that open no
column are the fold challenges, the out-of-domain point and the tail challenges; the query group
opens a column on every run. At each, the bad challenges over all readings of the history with
fewer listed columns are counted by leanVM's count for the history itself:

* a fold challenge (`foldRoundsSpec_ok`): `card_foldBad_union_le`, `2·listMax + 2^(ℓ-1)·mcaMax`,
  i.e. `eFold`;
* the out-of-domain point (`retExp_badRet_ood_le`): the history's next list separated at the point
  separates the list of every reading, so `escRet_sampleN_le` at the history's list gives `eOod`;
* a tail challenge (`tailSpec_ok`): the tail invariant does not read words, `card_tailBad_le` gives
  `eTail`;
* the query group: no bad end (`retExp_badRet_eq_zero`).

**`whirSpec_localBad`**: at every local boundary of `verifyWhirT` from which a group starts, the
probability of a bad end, read with fewer columns, is at most the opening's `εmax`.
-/

namespace Recursion.Density

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd VerifierProgram Finset

@[expose] public section

/-- A specification that never returns in doom, with any follower's allowance. -/
theorem ok_anyT {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {εmax L T ε : ENNReal}
    {S : Spec p Pre (fun _ _ ↦ False) εmax L T} (hS : OK S ε) (T' : ENNReal) :
    OK (anyT S T') ε := hS

/-- An average over an empty set of challenges. -/
theorem avg_card_le_of_forall_false {s : Finset E} (h : ∀ c ∈ s, False) (ε : ENNReal) :
    (Fintype.card E : ENNReal)⁻¹ * (s.card : ENNReal) ≤ ε := by
  have : s = ∅ := Finset.ext fun c ↦ ⟨fun hc ↦ (h c hc).elim, fun hc ↦ by simp at hc⟩
  subst this
  simp

/-! ## The fold rounds -/

section Fold

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {ℓ pre : ℕ} {εmax : ENNReal}

open Classical in
/-- **The fold rounds**: each fold challenge's bad ends over the readings are at most `eFold`. -/
theorem foldRoundsSpec_ok (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (hε : eFold P ℓ ≤ εmax) :
    ∀ n s lf, OK (foldRoundsSpec μ ℓ₀ w i P ℓ pre (ShapeOK i P ℓ) hw hℓ₀ hε n s lf) εmax
  | 0, s, lf => ok_of_noChal (.ret _) _ _
  | n + 1, s, lf => by
    rw [foldRoundsSpec]
    refine ok_mono (ok_bind' (ok_sampleE fun h₀ ↦ ?_) (fun c ↦ ?_)
      (join_of_stops fun c ↦ not_isChal_of_isMove (isMove_bind (isMove_sumcheckRoundPoly _ _))))
    · by_cases hn : lf.length + (n + 1) = ℓ
      · refine le_trans ?_ hε
        rw [eFold, ENNReal.div_eq_inv_mul]
        gcongr
        have hsub : (univ.filter fun c ↦ ∃ h₀', ReadsFewer h₀' h₀ ∧
            ((FoldInv μ ℓ₀ w i P ℓ pre s lf (commits h₀') ∧ ShapeOK i P ℓ (commits h₀')) ∧
              lf.length + (n + 1) = ℓ) ∧
            ¬ ((FoldMid μ ℓ₀ w i P ℓ pre s lf c (commits (h₀' ++ [Ev.sample c])) ∧
              ShapeOK i P ℓ (commits (h₀' ++ [Ev.sample c]))) ∧ lf.length + (n + 1) = ℓ)) ⊆
            univ.filter fun c ↦ ∃ cs', CommitsFewer cs' (commits h₀) ∧
              FoldInv μ ℓ₀ w i P ℓ pre s lf cs' ∧ ShapeOK i P ℓ cs' ∧
              ¬ FoldMid μ ℓ₀ w i P ℓ pre s lf c cs' := by
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, commits_sample] at hc ⊢
          obtain ⟨h₀', hh, ⟨⟨hI, hX⟩, -⟩, hP⟩ := hc
          exact ⟨commits h₀', commitsFewer_of_readsFewer hh, hI, hX, fun hm ↦ hP ⟨⟨hm, hX⟩, hn⟩⟩
        exact_mod_cast (Finset.card_le_card hsub).trans
          (card_foldBad_union_le hw hℓ₀ s lf (by omega) (commits h₀))
      · refine avg_card_le_of_forall_false (fun c hc ↦ ?_) _
        simp only [Finset.mem_filter] at hc
        obtain ⟨-, h₀', -, ⟨-, h⟩, -⟩ := hc
        exact hn h
    · exact ok_bind' (ok_of_noChal (noChal_sumcheckRoundPoly _ _) _ _)
        (fun quad ↦ ok_mono (foldRoundsSpec_ok hw hℓ₀ hε n _ _))
        (join_of_noChal (noChal_sumcheckRoundPoly _ _) _)

end Fold

/-! ## The tail rounds -/

open Classical in
/-- **The tail rounds**: the tail invariant does not read words, each tail challenge's bad ends
over the readings are at most `eTail`. -/
theorem tailSpec_ok (ℓ₀ : ℕ) (w : List E → E) (s : WhirStateT) (res : List E) {εmax : ENNReal}
    (hεT : eTail ≤ εmax) :
    ∀ n τ target quad, OK (tailSpec ℓ₀ w s res hεT n τ target quad) εmax
  | 0, τ, target, quad => ok_of_noChal (.ret _) _ _
  | n + 1, τ, target, quad => by
    rw [tailSpec]
    refine ok_mono (ok_bind' (ok_sampleE fun h₀ ↦ ?_) (fun c ↦ ?_) (join_of_stops fun c ↦ ?_))
    · by_cases hI : TailInv ℓ₀ w s res τ (n + 1) target quad
      · refine le_trans ?_ hεT
        rw [eTail, ENNReal.div_eq_inv_mul]
        gcongr
        have hsub : (univ.filter fun c ↦ ∃ h₀', ReadsFewer h₀' h₀ ∧
            TailInv ℓ₀ w s res τ (n + 1) target quad ∧ ¬ TailMid ℓ₀ w s res τ n c quad) ⊆
            univ.filter fun c ↦ ¬ TailMid ℓ₀ w s res τ n c quad := by
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          obtain ⟨-, -, -, h⟩ := hc
          exact h
        exact_mod_cast (Finset.card_le_card hsub).trans (card_tailBad_le τ n target quad hI)
      · refine avg_card_le_of_forall_false (fun c hc ↦ ?_) _
        simp only [Finset.mem_filter] at hc
        obtain ⟨-, -, -, h, -⟩ := hc
        exact hI h
    · refine ok_ite (fun _ ↦ ok_of_noChal (.ret _) _ _) fun _ ↦ ?_
      exact ok_bind' (ok_of_noChal (noChal_sumcheckRoundPoly _ _) _ _)
        (fun quad' ↦ ok_bind' (ok_mono (tailSpec_ok ℓ₀ w s res hεT n _ _ _))
          (fun x ↦ ok_of_noChal (.ret _) _ _) (join_of_stops fun _ ↦ id))
        (join_of_noChal (noChal_sumcheckRoundPoly _ _) _)
    · split
      · exact id
      · exact not_isChal_of_isMove (isMove_bind (isMove_sumcheckRoundPoly _ _))

/-! ## The levels -/

section Levels

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {level next : Whir.Level}
  {rest : List Whir.Level} {pre : ℕ} {εmax : ENNReal}

open Classical in
/-- **The out-of-domain point**: the bad ends over the readings are at most `eOod`. A reading
lists fewer columns of the next commitment with the same lanes, so its next list is part of the
history's, and separation at the point of the history's list gives it for the reading's. -/
theorem retExp_badRet_ood_le (H : MidHyp μ ℓ₀ w P P' level next pre) (hεO : eOod P' P.κ ≤ εmax)
    (r : WhirStateT × List E) (h₀ : List Ev) :
    retExp (badRet (fun h ↦ MidC μ ℓ₀ w i P P' level.fold next.fold pre r (commits h))
        (fun z h ↦ OodC μ ℓ₀ w i P P' level.fold next.fold pre r z (commits h)) h₀) h₀ []
      (sampleChallenges (μ - r.1.folds.length)) ≤ εmax := by
  set J : List E → List (ℕ × ℕ × Word) → Prop := fun z cs ↦ ∀ cs', CommitsFewer cs' cs →
    MidC μ ℓ₀ w i P P' level.fold next.fold pre r cs' →
      OodC μ ℓ₀ w i P P' level.fold next.fold pre r z cs'
  have h1 : retExp (badRet (fun h ↦ MidC μ ℓ₀ w i P P' level.fold next.fold pre r (commits h))
      (fun z h ↦ OodC μ ℓ₀ w i P P' level.fold next.fold pre r z (commits h)) h₀) h₀ []
      (sampleChallenges (μ - r.1.folds.length)) ≤
      escRet (fun z h ↦ J z (commits h)) h₀ [] (sampleChallenges (μ - r.1.folds.length)) := by
    refine retExp_le_of_rets (p := sampleChallenges (μ - r.1.folds.length)) ?_ _ []
      (by simp [VerifierProgram.after])
    intro z l ha
    have hcl := commits_of_chalOnly (chalOnly_of_noMoves (noMoves_sampleN _) ha)
    unfold badRet
    split_ifs with hb hJ
    · exfalso
      obtain ⟨-, h₀', hh, hpre, hpost⟩ := hb
      beta_reduce at hJ hpost
      rw [LeanVM.Protocol.Compile.commits_append, hcl, List.append_nil] at hJ
      apply hpost
      rw [List.drop_left, LeanVM.Protocol.Compile.commits_append, hcl, List.append_nil]
      exact hJ (commits h₀') (commitsFewer_of_readsFewer hh) hpre
    · exact le_rfl
    · exact zero_le
    · exact zero_le
  by_cases hex : ∃ h₀', ReadsFewer h₀' h₀ ∧
      MidC μ ℓ₀ w i P P' level.fold next.fold pre r (commits h₀')
  · obtain ⟨h₀', -, hmid⟩ := hex
    obtain ⟨cs₀, -, -, -, haf⟩ := midC_word hmid
    have hκm := afterFold_κ haf
    have hκ : μ - r.1.folds.length = next.fold + P'.κ := by
      rw [hκm]; have := H.hP; have := H.hP'; omega
    have hκ1 : 1 ≤ μ - r.1.folds.length := by rw [hκm]; exact P.hκ
    refine h1.trans ((escRet_sampleN_le P' hκ hκ1 (listedO (i + 1) (commits h₀) P'.n)
      (rowsOf next.fold (laneO (i + 1) (commits h₀) P'.n)) J h₀ ?_).trans ?_)
    · intro z hz hsep cs' hcf hm'
      refine ⟨hm', ?_, ?_⟩
      · obtain ⟨_, -, -, -, haf'⟩ := midC_word hm'
        exact hz.trans (afterFold_κ haf')
      · obtain ⟨cs₀', W', rfl, -, haf'⟩ := hm'
        have hlen : cs₀'.length = i + 1 := haf'.1.2.1
        have hget : (cs₀' ++ [(P'.κ + P'.R, 3 * 2 ^ next.fold, W')])[i + 1]? =
            some (P'.κ + P'.R, 3 * 2 ^ next.fold, W') := by
          rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          rfl
        have hwd : 3 * 2 ^ next.fold ≠ 0 := by positivity
        exact oodSep_of_agree hsep (listedO_subset_of_commitsFewer hcf hget hwd _)
          fun u v hv ↦ laneO_eq_of_commitsFewer hcf hget hwd hv _
    · rw [hκm]
      exact hεO
  · refine ((retExp_le_of_rets (p := sampleChallenges (μ - r.1.folds.length)) (g' := fun _ _ ↦ 0)
      ?_ _ [] (by simp [VerifierProgram.after])).trans
      (retExp_zero _ _).le).trans zero_le
    intro z l _
    unfold badRet
    split_ifs with hb
    · obtain ⟨-, h₀', hh, hpre, -⟩ := hb
      exact absurd ⟨h₀', hh, hpre⟩ hex
    · exact le_rfl

/-- **The query group, the query intro polynomial and the next level** of a level with a next
level. -/
theorem midQuerySpec_ok (H : MidHyp μ ℓ₀ w P P' level next pre)
    (hQlt : eQuery P P' level.queries < 1)
    (K : ∀ s', Spec (whirLevelsT μ ℓ₀ w (i + 1) (next :: rest) s')
      (fun h ↦ LevelPre μ ℓ₀ w (i + 1) P' next.fold (pre + level.fold) s' (commits h))
      (fun _ _ ↦ False) εmax εmax 0)
    (hK : ∀ s', OK (K s') εmax) (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E) :
    OK (midQuerySpec H hQlt K r z y hy) εmax := by
  unfold midQuerySpec
  refine ok_bind' (ok_mono (ok_ofNoMove (hnm := (noMoves_queryFrag _ _ _).noMove)
      (noMoves_queryFrag _ _ _) fun h₀ ↦
      (retExp_badRet_eq_zero (mustOpen_queryFrag _ _ _) h₀).trans_le zero_le)) (fun g ↦ ?_)
    (join_of_stops fun g ↦ not_isChal_of_isMove (isMove_bind (isMove_sumcheckRoundPoly _ _)))
  exact ok_bind' (ok_of_noChal (noChal_sumcheckRoundPoly _ _) _ _) (fun hq ↦ ok_mono (hK _))
    (join_of_noChal (noChal_sumcheckRoundPoly _ _) _)

/-- **After the fold rounds** of a level with a next level. -/
theorem midTailSpec_ok (H : MidHyp μ ℓ₀ w P P' level next pre)
    (hεO : eOod P' P.κ ≤ εmax) (hOlt : eOod P' P.κ < 1) (hQlt : eQuery P P' level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQuery P P' level.queries ≤ εmax)
    (K : ∀ s', Spec (whirLevelsT μ ℓ₀ w (i + 1) (next :: rest) s')
      (fun h ↦ LevelPre μ ℓ₀ w (i + 1) P' next.fold (pre + level.fold) s' (commits h))
      (fun _ _ ↦ False) εmax εmax 0)
    (hK : ∀ s', OK (K s') εmax) (r : WhirStateT × List E) :
    OK (midTailSpec H hεO hOlt hQlt hεQ K r) εmax := by
  unfold midTailSpec
  refine ok_bind' (ok_of_noChal (noChal_readCommitment _ _) _ _) (fun _ ↦ ?_)
    (join_of_noChal (noChal_readCommitment _ _) _)
  refine ok_bind' (ok_mono (ok_ofNoMove (hnm := (noMoves_sampleN _).noMove) (noMoves_sampleN _)
      fun h₀ ↦
      retExp_badRet_ood_le H hεO r h₀)) (fun z ↦ ?_)
    (join_of_stops fun _ ↦ not_isChal_of_isMove (isMove_bind (q := readScalar) trivial))
  refine ok_bind' (ok_of_noChal noChal_readScalar _ _) (fun y ↦ ?_)
    (join_of_noChal noChal_readScalar _)
  refine ok_bind' (ok_of_noChal (noChal_sumcheckRoundPoly _ _) _ _) (fun hy ↦ ?_)
    (join_of_noChal (noChal_sumcheckRoundPoly _ _) _)
  refine ok_bind' (ok_of_noChal (noChal_grindProofOfWork _) _ _) (fun _ ↦ ?_)
    (join_of_noChal (noChal_grindProofOfWork _) _)
  exact ok_congr _ (midQuerySpec_ok H hQlt K hK r z y hy)

/-- **A level with a next level.** -/
theorem midSpec_ok (H : MidHyp μ ℓ₀ w P P' level next pre)
    (hεF : eFold P level.fold ≤ εmax)
    (hεO : eOod P' P.κ ≤ εmax) (hOlt : eOod P' P.κ < 1) (hQlt : eQuery P P' level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQuery P P' level.queries ≤ εmax)
    (K : ∀ s', Spec (whirLevelsT μ ℓ₀ w (i + 1) (next :: rest) s')
      (fun h ↦ LevelPre μ ℓ₀ w (i + 1) P' next.fold (pre + level.fold) s' (commits h))
      (fun _ _ ↦ False) εmax εmax 0)
    (s : WhirStateT) (hK : ∀ s', OK (K s') εmax) :
    OK (midSpec H hεF hεO hOlt hQlt hεQ K s) εmax := by
  unfold midSpec
  exact ok_congr _ (ok_mono (ok_bind' (foldRoundsSpec_ok _ _ _ _ _ _)
    (fun r ↦ midTailSpec_ok H hεO hOlt hQlt hεQ K hK r)
    (join_of_stops fun r ↦ not_isChal_of_isMove (by unfold midTail; exact isMove_bind trivial))))

/-- **The query group, the tail and the terminal check** of the final level. -/
theorem finQuerySpec_ok (H : FinHyp μ ℓ₀ w P level pre)
    (hQlt : eQueryFinal P level.queries < 1) (hεT : eTail ≤ εmax)
    (r : WhirStateT × List E) (res : List E) :
    OK (finQuerySpec (i := i) H hQlt hεT r res) εmax := by
  unfold finQuerySpec
  refine ok_bind' (ok_mono (ok_ofNoMove (hnm := (noMoves_queryFrag _ _ _).noMove)
      (noMoves_queryFrag _ _ _) fun h₀ ↦
      (retExp_badRet_eq_zero (mustOpen_queryFrag _ _ _) h₀).trans_le zero_le)) (fun g ↦ ?_)
    (join_of_stops fun g ↦ not_isChal_of_isMove (isMove_bind (isMove_sumcheckRoundPoly _ _)))
  refine ok_bind' (ok_of_noChal (noChal_sumcheckRoundPoly _ _) _ _) (fun hq ↦ ?_)
    (join_of_noChal (noChal_sumcheckRoundPoly _ _) _)
  exact ok_bind' (ok_mono (tailSpec_ok _ _ _ _ hεT _ _ _ _))
    (fun x ↦ ok_of_noChal (noChal_require _) _ _)
    (join_of_stops fun x ↦ (noChal_require _).not_isChal)

/-- **After the fold rounds** of the final level. -/
theorem finTailSpec_ok (H : FinHyp μ ℓ₀ w P level pre)
    (hQlt : eQueryFinal P level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQueryFinal P level.queries ≤ εmax)
    (hεT : eTail ≤ εmax) (r : WhirStateT × List E) :
    OK (finTailSpec (i := i) H hQlt hεQ hεT r) εmax := by
  unfold finTailSpec
  refine ok_bind' (ok_of_noChal (noChal_readScalars _) _ _) (fun res ↦ ?_)
    (join_of_noChal (noChal_readScalars _) _)
  refine ok_bind' (ok_of_noChal (noChal_grindProofOfWork _) _ _) (fun _ ↦ ?_)
    (join_of_noChal (noChal_grindProofOfWork _) _)
  exact ok_congr _ (finQuerySpec_ok H hQlt hεT r res)

/-- **The final level.** -/
theorem finSpec_ok (H : FinHyp μ ℓ₀ w P level pre)
    (hεF : eFold P level.fold ≤ εmax) (hQlt : eQueryFinal P level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQueryFinal P level.queries ≤ εmax)
    (hεT : eTail ≤ εmax) (s : WhirStateT) :
    OK (finSpec (i := i) H hεF hQlt hεQ hεT s) εmax := by
  unfold finSpec
  exact ok_congr _ (ok_mono (ok_bind' (foldRoundsSpec_ok _ _ _ _ _ _)
    (fun r ↦ finTailSpec_ok H hQlt hεQ hεT r)
    (join_of_stops fun r ↦ not_isChal_of_isMove (by
      unfold finTail
      exact isMove_bind (isMove_readScalars (by positivity))))))

end Levels

/-- **The levels.** -/
theorem levelsSpec_ok {μ ℓ₀ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}
    (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) :
    ∀ (levels : List Whir.Level) (i pre : ℕ) (hA : LadderArith μ codes i pre levels)
      (hε : levelEps codes i levels ≤ εmax) (s : WhirStateT),
      OK (levelsSpec hw hℓ₀ levels i pre hA hε s) εmax
  | [], _, _, _, _, _ => ok_of_noChal .fail _ _
  | [level], i, pre, hA, hε, s => by
    rw [levelsSpec]
    exact finSpec_ok _ _ _ _ _ _
  | level :: next :: rest, i, pre, hA, hε, s => by
    rw [levelsSpec]
    apply midSpec_ok
    intro s'
    exact levelsSpec_ok hw hℓ₀ (next :: rest) (i + 1) (pre + level.fold) _ _ s'

/-- **The WHIR opening**: every group's bad ends, read with fewer columns, are at most `εmax`. -/
theorem whirSpec_ok {μ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal} {R : ℕ}
    {t : E} {level : Whir.Level} {rest : List Whir.Level}
    (hc : Whir.ladder μ R = some (level :: rest)) (hℓ : level.fold = laneBits)
    (hμ : laneBits ≤ μ) (hκ₀ : (codes 0).κ = μ - laneBits) (hR₀ : (codes 0).R = R)
    (hw : IsMultiaffine μ w) (hA : LadderArith μ codes 0 0 (level :: rest))
    (hε : whirEps codes (level :: rest) ≤ εmax) (T : ENNReal) :
    OK (whirSpec (t := t) hc hℓ hμ hκ₀ hR₀ hw hA hε T) εmax := by
  unfold whirSpec
  exact ok_anyT (ok_congr _ (ok_bind' (ok_of_noChal (noChal_sumcheckRoundPoly _ _) _ _)
    (fun quad ↦ ok_mono (levelsSpec_ok _ _ _ _ _ _ _ _))
    (join_of_noChal (noChal_sumcheckRoundPoly _ _) _))) T

/-- **The union bound over readings inside leanVM's WHIR opening**: at every local boundary of
`verifyWhirT` at which a group of challenges starts, the probability that the group ends with bad
challenges (no opening, and a run read with fewer columns doomed before the group and not after
it) is at most the opening's `εmax`. -/
theorem whirSpec_localBad {μ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}
    {R : ℕ} {t : E} {level : Whir.Level} {rest : List Whir.Level}
    (hc : Whir.ladder μ R = some (level :: rest)) (hℓ : level.fold = laneBits)
    (hμ : laneBits ≤ μ) (hκ₀ : (codes 0).κ = μ - laneBits) (hR₀ : (codes 0).R = R)
    (hw : IsMultiaffine μ w) (hA : LadderArith μ codes 0 0 (level :: rest))
    (hε : whirEps codes (level :: rest) ≤ εmax) (T : ENNReal) :
    ∀ h₀ l, (verifyWhirT μ R t w).Reach h₀ l → l ≠ [] → EndsMove l → ∀ n,
      (verifyWhirT μ R t w).after l = some n →
      (∃ k, n = .sample k) ∨ (∃ i ps k, n = .query i ps k) →
      lesc (fun h' ↦ ¬ LocalBad (whirSpec (t := t) hc hℓ hμ hκ₀ hR₀ hw hA hε T) h₀ l h')
        (h₀ ++ l) n ≤ εmax := by
  intro h₀ l hl hne hm n hn hk
  refine (whirSpec_ok hc hℓ hμ hκ₀ hR₀ hw hA hε T).1 h₀ l hl hne hm n hn ?_
  rcases hk with ⟨k, rfl⟩ | ⟨i, ps, k, rfl⟩ <;> trivial

end
end Recursion.Density
