/-
  Recursion.Density.Lists

  Lists of the committed words of a reading with fewer columns: the commitments, the listed
  columns and lanes, the lists on fewer columns, the fold-list exceptional set independent of the
  columns, and the union count of a fold round over the readings.
-/

module

public import LeanVM.Protocol.Whir.Sound.LevelMid
public import Recursion.BadChallenges

/-!
# Lists of readings with fewer columns

A reading `h₀'` of `h₀` with fewer listed columns (`ReadsFewer h₀' h₀`) has the commitments of
`h₀` with the same shapes, each word leaving some columns of `h₀`'s word empty (`CommitsFewer`).
At a commitment of positive width, the listed columns of the reading are listed in `h₀`
(`listedO_subset_of_commitsFewer`) and its lanes there agree with `h₀`'s
(`laneO_eq_of_commitsFewer`). An interleaved list depends on the word only on its coordinates
(`iListOn_congr`), so the list of the reading is part of `h₀`'s (`iListOn_subset_of_agree`).

**The fold-list exceptional set** (`exists_foldBadOn_subset_of_lineExact`,
`exists_foldBadOn_subset_levelCode`): the challenges at which folding a list on some columns
differs from the list of the fold lie, for every set of columns, in one set of at most
`|ρ|·mcaMax` challenges chosen from the rows of the word (the proof of leanVM's
`card_foldBadOn_le_of_lineExact`).

**The union count of a fold round** (`card_foldBad_union_le`): the challenges at which some reading
in the fold invariant `A(i, j)` breaks it are at most `2·listMax + 2^(ℓ-1)·mcaMax`, leanVM's count
for one reading (`card_foldBad_le_eFold`): a bad challenge either is exceptional, or makes a
member of `h₀`'s list that violates the claim pass the round's sumcheck.
-/

namespace Recursion.Density

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound Finset Polynomial

@[expose] public section

/-! ## Commitments of readings -/

/-- **`cs'` lists fewer columns than `cs`**: commitment by commitment, the same shape and a word
listing fewer columns. -/
def CommitsFewer (cs' cs : List (ℕ × ℕ × Word)) : Prop :=
  List.Forall₂ (fun c' c ↦ c'.1 = c.1 ∧ c'.2.1 = c.2.1 ∧ ListsFewer c'.2.2 c.2.2) cs' cs

theorem listsFewer_refl (W : Word) : ListsFewer W W := fun _ ↦ .inr rfl

/-- The commitments of a reading with fewer columns. -/
theorem commitsFewer_of_readsFewer {h' h : List Ev} (hh : ReadsFewer h' h) :
    CommitsFewer (commits h') (commits h) := by
  induction hh with
  | nil => exact .nil
  | @cons e e' _ _ he _ ih =>
    rcases he with rfl | ⟨ht, w, W, W', rfl, rfl, hW⟩
    · cases e with
      | commit ht w W => exact .cons ⟨rfl, rfl, listsFewer_refl W⟩ ih
      | read x => exact ih
      | sample c => exact ih
      | grind b => exact ih
      | query rows => exact ih
    · exact .cons ⟨rfl, rfl, hW⟩ ih

/-- The `i`-th commitment of a reading with fewer columns. -/
theorem getElem?_of_commitsFewer {cs' cs : List (ℕ × ℕ × Word)} (hcf : CommitsFewer cs' cs) :
    ∀ {i : ℕ} {ht wd : ℕ} {W' : Word}, cs'[i]? = some (ht, wd, W') →
      ∃ W, cs[i]? = some (ht, wd, W) ∧ ListsFewer W' W := by
  induction hcf with
  | nil => intro i _ _ _ h; simp at h
  | @cons c' c _ _ hc _ ih =>
    intro i ht wd W' h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢
      subst h
      obtain ⟨h1, h2, h3⟩ := hc
      exact ⟨c.2.2, Prod.ext h1.symm (Prod.ext h2.symm rfl), h3⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact ih h

/-- At a commitment of positive width, the columns a reading lists are listed in the history. -/
theorem listedO_subset_of_commitsFewer {cs' cs : List (ℕ × ℕ × Word)} (hcf : CommitsFewer cs' cs)
    {i ht wd : ℕ} {W' : Word} (hc : cs'[i]? = some (ht, wd, W')) (hwd : wd ≠ 0) (n : ℕ) :
    listedO i cs' n ⊆ listedO i cs n := by
  obtain ⟨W, hcW, hW⟩ := getElem?_of_commitsFewer hcf hc
  intro v hv
  rw [mem_listedO hc] at hv
  rw [mem_listedO hcW]
  rcases hW v with h0 | heq
  · rw [h0] at hv
    exact absurd hv.symm hwd
  · rwa [← heq]

/-- At a commitment of positive width, a reading's lanes agree with the history's on the columns
the reading lists. -/
theorem laneO_eq_of_commitsFewer {cs' cs : List (ℕ × ℕ × Word)} (hcf : CommitsFewer cs' cs)
    {i ht wd : ℕ} {W' : Word} (hc : cs'[i]? = some (ht, wd, W')) (hwd : wd ≠ 0) {n : ℕ}
    {v : Fin n} (hv : v ∈ listedO i cs' n) (j : ℕ) : laneO i cs' n j v = laneO i cs n j v := by
  obtain ⟨W, hcW, hW⟩ := getElem?_of_commitsFewer hcf hc
  rw [mem_listedO hc] at hv
  have heq : W' v = W v := by
    rcases hW v with h0 | heq
    · rw [h0] at hv
      exact absurd hv.symm hwd
    · exact heq
  simp only [laneO, wordOf_eq hc, wordOf_eq hcW, heq]

theorem wdOf_ne_zero (i ℓ : ℕ) : wdOf i ℓ ≠ 0 := by
  unfold wdOf
  split_ifs <;> positivity

/-! ## Lists on fewer columns -/

section Lists

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- The list on `Λ` reads the word on `Λ` only. -/
theorem iListOn_congr (C : Submodule F (ι → F)) (A : ℕ) (Λ : Finset ι) {O O' : ρ → ι → F}
    (h : ∀ u, ∀ v ∈ Λ, O' u v = O u v) : iListOn C A Λ O' = iListOn C A Λ O := by
  ext U
  simp only [mem_iListOn, IsCloseOn, AgreeOn]
  constructor
  · rintro ⟨hcw, S, hSΛ, hS, hag⟩
    exact ⟨hcw, S, hSΛ, hS, fun r x hx ↦ (h r x (hSΛ hx)).symm.trans (hag r x hx)⟩
  · rintro ⟨hcw, S, hSΛ, hS, hag⟩
    exact ⟨hcw, S, hSΛ, hS, fun r x hx ↦ (h r x (hSΛ hx)).trans (hag r x hx)⟩

/-- **The list of a reading is part of the history's list**: fewer columns, the same word on
them. -/
theorem iListOn_subset_of_agree (C : Submodule F (ι → F)) (A : ℕ) {Λ' Λ : Finset ι}
    (hΛ : Λ' ⊆ Λ) {O O' : ρ → ι → F} (h : ∀ u, ∀ v ∈ Λ', O' u v = O u v) :
    iListOn C A Λ' O' ⊆ iListOn C A Λ O := by
  rw [iListOn_congr C A Λ' h]
  exact iListOn_mono C A hΛ O

/-- The fold-list bad event on `Λ` reads the word on `Λ` only. -/
theorem foldBadOn_congr [DecidableEq F] [DecidableEq ι] (C : Submodule F (ι → F)) (A : ℕ)
    (Λ : Finset ι) {O O' : Bool × ρ → ι → F} (h : ∀ r, ∀ v ∈ Λ, O' r v = O r v) :
    foldBadOn C A Λ O' = foldBadOn C A Λ O := by
  ext s
  rw [mem_foldBadOn, mem_foldBadOn, iListOn_congr C A Λ h,
    iListOn_congr C A Λ (O := LeanVM.Protocol.Whir.fold s O)
      (O' := LeanVM.Protocol.Whir.fold s O') fun u v hv ↦ by
      simp only [LeanVM.Protocol.Whir.fold, h (false, u) v hv, h (true, u) v hv]]

/-- A union of per-row exceptional sets of at most `B` challenges each has at most `|R| ⌊B⌋₊`
elements. -/
theorem card_biUnion_le_floor {G R : Type*} [DecidableEq G] [Fintype R] (ex : R → Finset G)
    {B : ℝ} (hex : ∀ u, ((ex u).card : ℝ) ≤ B) : (univ.biUnion ex).card ≤ Fintype.card R * ⌊B⌋₊ :=
  (Finset.card_biUnion_le).trans <| by
    simpa using Finset.sum_le_card_nsmul univ (fun u ↦ (ex u).card) ⌊B⌋₊
      fun u _ ↦ Nat.le_floor (hex u)

/-- **The fold-list exceptional set, for every set of columns**: under uniform exact line
agreement, the challenges `s` with `Λ(fold s O) ≠ fold s '' Λ(O)` for the lists on any coordinates
`Λ` lie in one set of at most `|ρ| ⌊B⌋₊` challenges, chosen from the rows of `O`. -/
theorem exists_foldBadOn_subset_of_lineExact [DecidableEq F] [DecidableEq ι] (domain : ι ↪ F)
    {k A : ℕ} {B : ℝ} (hline : ReedSolomon.LineExactAgreementBound domain k A B)
    (O : Bool × ρ → ι → F) :
    ∃ X : Finset F, X.card ≤ Fintype.card ρ * ⌊B⌋₊ ∧
      ∀ Λ, foldBadOn (ReedSolomon.code domain k) A Λ O ⊆ X := by
  choose ex hexcard hex using fun u : ρ ↦
    hline (O (false, u)) (fun x ↦ O (true, u) x - O (false, u) x)
  refine ⟨univ.biUnion ex, card_biUnion_le_floor ex hexcard, fun Λ s hs ↦ ?_⟩
  by_contra hsex
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hsex
  refine not_mem_foldBadOn_of_subset _ A Λ O s (fun V hV ↦ ?_) hs
  obtain ⟨hVcw, S, hSΛ, hS, hagree⟩ := (mem_iListOn _ A Λ _ V).mp hV
  have hdec : ∀ u, ∃ P₀ P₁ : F[X], P₀.degree < k ∧ P₁.degree < k ∧
      (∀ x, V u x = P₀.eval (domain x) + s * P₁.eval (domain x)) ∧
      ∀ x ∈ S, P₀.eval (domain x) = O (false, u) x ∧
        P₁.eval (domain x) = O (true, u) x - O (false, u) x := by
    intro u
    obtain ⟨P, hP, hPV⟩ := ReedSolomon.mem_code_iff_eval.mp (hVcw u)
    have hA : A ≤ (ReedSolomon.polynomialAgreementSet domain
        (fun x ↦ O (false, u) x + s * (O (true, u) x - O (false, u) x)) P).card :=
      hS.trans (Finset.card_le_card fun x hx ↦ by
        rw [ReedSolomon.mem_polynomialAgreementSet, hPV, ← hagree u x hx, fold_apply_eq_line])
    obtain ⟨P₀, P₁, hP₀, hP₁, hPeq, hset⟩ := hex u s (hsex u) P hP hA
    refine ⟨P₀, P₁, hP₀, hP₁, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [← hPV, hPeq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    · have hmem : x ∈ ReedSolomon.polynomialAgreementSet domain
          (fun x ↦ O (false, u) x + s * (O (true, u) x - O (false, u) x)) P := by
        rw [ReedSolomon.mem_polynomialAgreementSet, hPV, ← hagree u x hx, fold_apply_eq_line]
      rw [hset, ReedSolomon.mem_commonPolynomialAgreementSet] at hmem
      exact hmem
  choose P₀ P₁ hP₀ hP₁ hVeq hP using hdec
  let W : Bool × ρ → ι → F := fun r x ↦
    (P₀ r.2).eval (domain x) + if r.1 then (P₁ r.2).eval (domain x) else 0
  have hcode (P : F[X]) (hP : P.degree < k) :
      (fun x ↦ P.eval (domain x)) ∈ ReedSolomon.code domain k :=
    ReedSolomon.mem_code_iff_eval.mpr ⟨P, hP, fun _ ↦ rfl⟩
  have hWcw : IsInterleavedCodeword (ReedSolomon.code domain k) W := by
    rintro ⟨b, u⟩
    cases b
    · simpa [W] using hcode _ (hP₀ u)
    · convert (ReedSolomon.code domain k).add_mem (hcode _ (hP₀ u)) (hcode _ (hP₁ u)) using 1
      funext x
      simp [W]
  have hWagree : AgreeOn O W S := by
    rintro ⟨b, u⟩ x hx
    cases b
    · simp [W, (hP u x hx).1]
    · simp [W, (hP u x hx).1, (hP u x hx).2]
  refine ⟨W, (mem_iListOn _ A Λ O W).mpr ⟨hWcw, S, hSΛ, hS, hWagree⟩, ?_⟩
  funext u x
  simp only [LeanVM.Protocol.Whir.fold, W, hVeq u x, ite_false, ite_true, Bool.false_eq_true]
  ring

end Lists

/-- **The fold-list exceptional set of a level's code, for every set of columns.** -/
theorem exists_foldBadOn_subset_levelCode (P : LevelCode) {ρ : Type*} [Fintype ρ]
    (O : Bool × ρ → Fin P.n → E) :
    ∃ X : Finset E, X.card ≤ Fintype.card ρ * P.mcaMax ∧ ∀ Λ, foldBadOn P.code P.thr Λ O ⊆ X := by
  rw [P.code_eq]
  exact exists_foldBadOn_subset_of_lineExact _
    (lineExactAgreementBound_johnson _ P.one_le_D P.D_le P.hη P.hagr) O

/-- Folds read a column only. -/
theorem foldsN_col {ι : Type*} (s : List E) {O O' : ℕ → ι → E} {v : ι}
    (h : ∀ j, O' j v = O j v) : ∀ j, foldsN s O' j v = foldsN s O j v := by
  induction s generalizing O O' with
  | nil => exact h
  | cons c s ih =>
    exact ih (O := foldN c O) (O' := foldN c O') fun j ↦ by simp only [foldN, h]

/-- Out-of-domain separation of a list gives it for the list of a reading. -/
theorem oodSep_of_agree {P : LevelCode} {m : ℕ} {Λ' Λ : Finset (Fin P.n)}
    {Q Q' : (Fin m → Bool) → Fin P.n → E} {z : List E} (h : OodSep P Λ Q z) (hΛ : Λ' ⊆ Λ)
    (hQ : ∀ u, ∀ v ∈ Λ', Q' u v = Q u v) : OodSep P Λ' Q' z :=
  fun V hV V' hV' hne ↦ h V (iListOn_subset_of_agree _ _ hΛ hQ hV) V'
    (iListOn_subset_of_agree _ _ hΛ hQ hV') hne

/-! ## The union count of a fold round -/

section Fold

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {ℓ pre : ℕ}

/-- The columns of commitment `i` of a shaped reading: listed in the history, with its lanes. -/
theorem shaped_agree {cs' cs : List (ℕ × ℕ × Word)} (hcf : CommitsFewer cs' cs)
    (hsh : ShapeOK i P ℓ cs') :
    listedO i cs' P.n ⊆ listedO i cs P.n ∧
      ∀ v ∈ listedO i cs' P.n, ∀ j, laneO i cs' P.n j v = laneO i cs P.n j v := by
  obtain ⟨-, W, hW, -⟩ := hsh
  exact ⟨listedO_subset_of_commitsFewer hcf hW (wdOf_ne_zero i ℓ) P.n,
    fun v hv j ↦ laneO_eq_of_commitsFewer hcf hW (wdOf_ne_zero i ℓ) hv j⟩

open Classical in
/-- **A fold round's bad challenges over all readings**: at most `2·listMax + 2^(ℓ-1)·mcaMax`
challenges break the fold invariant of some shaped reading with fewer columns that satisfies it. -/
theorem card_foldBad_union_le (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (s : WhirStateT)
    (lf : List E) (hlf : lf.length < ℓ) (cs : List (ℕ × ℕ × Word)) :
    (univ.filter fun c ↦ ∃ cs', CommitsFewer cs' cs ∧ FoldInv μ ℓ₀ w i P ℓ pre s lf cs' ∧
        ShapeOK i P ℓ cs' ∧ ¬ FoldMid μ ℓ₀ w i P ℓ pre s lf c cs').card ≤
      2 * P.listMax + 2 ^ (ℓ - 1) * P.mcaMax := by
  by_cases hex : ∃ cs', CommitsFewer cs' cs ∧ FoldInv μ ℓ₀ w i P ℓ pre s lf cs' ∧
      ShapeOK i P ℓ cs'
  swap
  · have h0 : (univ.filter fun c ↦ ∃ cs', CommitsFewer cs' cs ∧ FoldInv μ ℓ₀ w i P ℓ pre s lf cs' ∧
        ShapeOK i P ℓ cs' ∧ ¬ FoldMid μ ℓ₀ w i P ℓ pre s lf c cs') = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun c _ ⟨cs', h1, h2, h3, _⟩ ↦ hex ⟨cs', h1, h2, h3⟩
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨cs₁, -, hI₁, -⟩ := hex
  obtain ⟨hlen, -, hκ, hg, ⟨c₀, c₁, c₂, hq, hσ⟩, -⟩ := hI₁
  set m := ℓ - (lf.length + 1) with hm
  have hm1 : ℓ - lf.length = m + 1 := by omega
  have hma : IsMultiaffine (m + 1 + P.κ) (runW w ℓ₀ s) := by
    have := isMultiaffine_runW hw hℓ₀ s (by omega) hg
    rwa [show μ - s.folds.length = m + 1 + P.κ by omega] at this
  rw [hq] at hσ
  set Λ := listedO i cs P.n
  set Q := rowsOf (m + 1) (foldsN lf (laneO i cs P.n))
  set L := iListOn P.code P.thr Λ Q
  set B₁ : Finset E := univ.filter fun c ↦ ∃ V ∈ L, claimSum (runW w ℓ₀ s) (decode P V) ≠ s.target ∧
    polyEval [c₀, c₁, c₂] c = claimSum (fun r ↦ runW w ℓ₀ s (c :: r)) (foldRows c (decode P V))
  have hB₁ : B₁.card ≤ 2 * P.listMax := by
    refine (card_filter_exists_le L _ (N := 2) fun V _ ↦ ?_).trans ?_
    · by_cases hv : claimSum (runW w ℓ₀ s) (decode P V) ≠ s.target
      · refine (Finset.card_le_card fun c hc ↦ ?_).trans
          (card_sumcheck_bad_le _ hma (decode P V) s.target c₀ c₁ c₂ hσ hv)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc.2
      · refine le_trans (Finset.card_le_card (t := ∅) fun c hc ↦ ?_) (by simp)
        simp only [Finset.mem_filter] at hc
        exact absurd hc.2.1 hv
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ (P.card_iListOn_le Λ Q)
  obtain ⟨X, hX, hXsub⟩ := exists_foldBadOn_subset_levelCode P (consRows Q)
  have hXc : X.card ≤ 2 ^ m * P.mcaMax := by simpa using hX
  refine (Finset.card_le_card fun c hc ↦ ?_).trans ((Finset.card_union_le B₁ X).trans
    (Nat.add_le_add hB₁ (hXc.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (by omega))))))
  obtain ⟨cs', hcf, hI', hsh, hmid⟩ := (Finset.mem_filter.mp hc).2
  rw [Finset.mem_union]
  by_contra hgood
  push Not at hgood
  obtain ⟨hc₁, hc₂⟩ := hgood
  apply hmid
  obtain ⟨hlen', hlf', hκ', hg', -, hviol'⟩ := hI'
  refine ⟨hlen', by omega, hκ', hg', ?_⟩
  obtain ⟨hsub, hlane⟩ := shaped_agree hcf hsh
  set Λ' := listedO i cs' P.n
  have hQ : ∀ u, ∀ v ∈ Λ', rowsOf (m + 1) (foldsN lf (laneO i cs' P.n)) u v = Q u v :=
    fun u v hv ↦ foldsN_col lf (hlane v hv) _
  rw [hm1] at hviol'
  intro V' hV'
  rw [foldsN, List.foldl_append, List.foldl_cons, List.foldl_nil, ← foldsN, rowsOf_foldN] at hV'
  rw [iListOn_congr _ _ Λ' (O := LeanVM.Protocol.Whir.fold c (consRows Q)) fun u v hv ↦ by
    simp only [LeanVM.Protocol.Whir.fold, consRows]
    rw [hQ _ v hv, hQ _ v hv]] at hV'
  have hgoodc : c ∉ foldBadOn P.code P.thr Λ' (consRows Q) := fun h ↦ hc₂ (hXsub Λ' h)
  rw [mem_foldBadOn, not_not] at hgoodc
  rw [hgoodc] at hV'
  obtain ⟨W', hW', rfl⟩ := Finset.mem_image.mp hV'
  rw [← consRows_unconsRows W', consRows_mem_iListOn] at hW'
  have hWr : unconsRows W' ∈
      iListOn P.code P.thr Λ' (rowsOf (m + 1) (foldsN lf (laneO i cs' P.n))) := by
    rw [iListOn_congr _ _ Λ' hQ]
    exact hW'
  have hWL : unconsRows W' ∈ L := iListOn_mono _ _ hsub Q hW'
  have hviolW := hviol' _ hWr
  rw [← consRows_unconsRows W', decode_fold P ((mem_iListOn _ _ _ _ _).mp hWr).1, hq]
  intro heq
  exact hc₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hWL, hviolW, heq.symm⟩)

end Fold

end
end Recursion.Density
