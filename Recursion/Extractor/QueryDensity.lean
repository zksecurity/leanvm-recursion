/-
  Recursion.Extractor.QueryDensity

  Lemma Q: the query group of a level lets an unsupported member of the next list, or an
  unsupported residual, satisfy the glued claim with probability at most leanVM's query escape.
-/

module

public import RecursionStatement.Erasure
public import LeanVM.Protocol.Whir.Sound.GroupEscape
public import Recursion.Density.Rules

/-!
# Lemma Q

leanVM's query rule (`escRet_queryFrag_le`, `exists_agreeSet`, `card_lambda_bad_le`) assumes that
every member of the list of the folded word violates the running claim, and uses it only to
conclude that the one member of the next list with the right out-of-domain value, if it satisfies
the running claim, agrees with the folded word on fewer than `A` listed columns. Here the
assumption is replaced by the member's being unsupported (`Supported`), and the conclusion is
about unsupported members:

* `exists_agreeSet_unsupported`: the listed positions at which an unsupported member with the
  running claim and the out-of-domain value agrees with the folded word lie in a set of at most
  `A - 1` columns (the members have distinct out-of-domain values, so there is at most one such
  member);
* `card_lambda_unsupported_le`: when every unsupported member breaks one of the claims at the
  positions, at most `(t + 1)·L'` challenges `λ` let one of them satisfy the glued claim;
* **`escRet_queryFrag_unsupported_le`**: over the uniform positions and `λ`, an unsupported member
  passes with probability at most `eQuery P P' t = ((A - 1)/n)^t + (t + 1)·L'/|E|`;
* **`escRet_queryFrag_unsupported_final_le`**: at the last level, an unsupported residual passes
  with probability at most `eQueryFinal P t = ((A - 1)/n)^t + t/|E|`.

**The densities** (`queryPassDensity`, `queryPassDensityLast`, the statements `QueryPassDensity`
and `QueryPassDensityLast`): every query group follows a proof of work of `17` bits, and the
discounted escapes are terms of leanVM's `whirEps` (`levelEps_query_le`, `levelEps_final_le`),
which is at most `2^-128` at every admissible shape (`deployed_spec_hyps`). A query group opens a
column at every end (`queryGroupNotBad`), so its challenges are never bad on its boundary, and the
density of R and the density of Q are never charged to the same group.

The rest of leanVM's argument is reused as it is: `retExp_queryFrag_le`, `card_glue_bad_le`,
`card_lambda_bad_le_final`, `pow_frac_le`, `card_filter_exists_le`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Finset VerifierProgram
open scoped ENNReal

@[expose] public section

open Classical

section Mid

variable (P P' : LevelCode) {ℓ' : ℕ} (hκ : P.κ = ℓ' + P'.κ)

/-- After the positions `qs`, every unsupported member of the next list breaks the running claim,
the out-of-domain claim, or the consistency claim at a queried column of the folded word. -/
def QueryGoodUnsupported (Λ : Finset (Fin P.n)) (Λ' : Finset (Fin P'.n))
    (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (z : List E) (y : E) (qs : List ℕ) : Prop :=
  ∀ V ∈ iListOn P'.code P'.thr Λ' Q', ¬ Supported P Λ C Φ σ (joinMsg hκ (decode P' V)) →
    claimSum Φ (decode P' V) ≠ σ ∨ oodVal z (decode P' V) ≠ y ∨
      ∃ q ∈ qs, encAt P.κ P.R (joinMsg hκ (decode P' V)) q ≠ wordAt C q

/-- **The positions that let an unsupported member pass lie in fewer than `A` columns.** -/
theorem exists_agreeSet_unsupported (Λ : Finset (Fin P.n)) (Λ' : Finset (Fin P'.n))
    (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (z : List E) (y : E) (hsep : OodSep P' Λ' Q' z) :
    ∃ A : Finset (Fin P.n), A.card + 1 ≤ P.thr ∧ ∀ qs : List ℕ,
      ¬ QueryGoodUnsupported P P' hκ Λ Λ' Q' C Φ σ z y qs → ∀ q ∈ qs, ∀ h : q < P.n,
        (⟨q, h⟩ : Fin P.n) ∈ Λ → (⟨q, h⟩ : Fin P.n) ∈ A := by
  by_cases hex : ∃ V ∈ iListOn P'.code P'.thr Λ' Q',
      ¬ Supported P Λ C Φ σ (joinMsg hκ (decode P' V)) ∧ claimSum Φ (decode P' V) = σ ∧
        oodVal z (decode P' V) = y
  · obtain ⟨V₀, hV₀, hns, hclaim, hood⟩ := hex
    set G := joinMsg hκ (decode P' V₀)
    refine ⟨Λ.filter fun x ↦ enc P.κ P.R G x = C x, ?_, fun qs hqs q hq ↦ ?_⟩
    · by_contra hlt
      exact hns ⟨by rw [sum_joinMsg]; exact hclaim, Nat.lt_succ_iff.mp (not_le.mp hlt)⟩
    · intro hlt hΛ
      simp only [QueryGoodUnsupported, not_forall, not_or, not_not, exists_prop, not_exists,
        not_and] at hqs
      obtain ⟨V, hV, -, hc, ho, hall⟩ := hqs
      have hVV : V = V₀ := by
        by_contra hne
        exact hsep V hV V₀ hV₀ hne (ho.trans hood.symm)
      subst hVV
      have h := hall q hq
      exact Finset.mem_filter.mpr ⟨hΛ, by
        simpa [encAt, wordAt, LevelCode.n, hlt] using h⟩
  · refine ⟨∅, by simpa using Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _)
      P.two_pow_le_thr), fun qs hqs ↦ absurd ?_ hqs⟩
    intro V hV hns
    by_contra h
    simp only [not_or, not_not] at h
    exact hex ⟨V, hV, hns, h.1, h.2.1⟩

/-- **The challenges `λ` that let an unsupported member pass**, when every unsupported member
breaks one of the claims at the positions. -/
theorem card_lambda_unsupported_le (Λ : Finset (Fin P.n)) (Λ' : Finset (Fin P'.n))
    (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (z : List E) (y : E) (qs : List ℕ) (hqs : ∀ q ∈ qs, q < P.n)
    (hgood : QueryGoodUnsupported P P' hκ Λ Λ' Q' C Φ σ z y qs) :
    (univ.filter fun lam : E ↦ ∃ V ∈ iListOn P'.code P'.thr Λ' Q',
        ¬ Supported P Λ C Φ σ (joinMsg hκ (decode P' V)) ∧
        claimSum (fun r ↦ Φ r + 1 * lam * eqEval z r +
          1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
          (decode P' V) =
        σ + 1 * lam * y + 1 * lam * lam *
          ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k]).card ≤
      (qs.length + 1) * P'.listMax := by
  set L := (iListOn P'.code P'.thr Λ' Q').filter fun V ↦
    ¬ Supported P Λ C Φ σ (joinMsg hκ (decode P' V))
  refine (Finset.card_le_card fun lam hlam ↦ ?_).trans
    ((card_filter_exists_le L (fun V lam ↦
        claimSum Φ (decode P' V) + lam * oodVal z (decode P' V) + lam * lam *
          ∑ k : Fin qs.length, lam ^ (k : ℕ) * encAt P.κ P.R (joinMsg hκ (decode P' V)) qs[k] =
        σ + lam * y + lam * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k])
      (N := qs.length + 1) fun V hV ↦ ?_).trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
    obtain ⟨V, hV, hns, heq⟩ := hlam
    refine ⟨V, Finset.mem_filter.mpr ⟨hV, hns⟩, ?_⟩
    rw [claimSum_glue2, claimSum_inducedWeight P hκ qs hqs lam] at heq
    rw [oodVal]
    simpa only [one_mul] using heq
  · obtain ⟨hV, hns⟩ := Finset.mem_filter.mp hV
    refine card_glue_bad_le _ σ _ y _ _ ?_
    rcases hgood V hV hns with h | h | ⟨q, hq, hne⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      exact Or.inr (Or.inr ⟨⟨k, hk⟩, hne⟩)
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans
      (P'.card_iListOn_le Λ' Q'))

/-- **Lemma Q: the query group of a level with a next commitment.** With the members of the next
list separated at the out-of-domain point, the probability over the group's positions and `λ` that
an unsupported member satisfies the glued claim is at most `eQuery P P' t`: an event `J` of the
group's end that holds whenever no unsupported member satisfies the glued claim fails with at most
that probability. -/
theorem escRet_queryFrag_unsupported_le (t i : ℕ) (h₀ : List Ev) {wd : ℕ} {W : Word}
    (hW : (commits h₀)[i]? = some (P.κ + P.R, wd, W))
    (Λ : Finset (Fin P.n)) (hΛ : ∀ v : Fin P.n, (W v).length = wd → v ∈ Λ)
    (Λ' : Finset (Fin P'.n)) (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E)
    (Φ : List E → E) (σ : E) (z : List E) (y : E) (hsep : OodSep P' Λ' Q' z)
    (J : List ℕ × E × List (List K) → List (ℕ × ℕ × Word) → Prop)
    (hJ : ∀ (qs : List ℕ) (lam : E), (∀ q ∈ qs, q < P.n) → qs.length = t →
      (∀ q ∈ qs, (W q).length = wd) →
      (∀ V ∈ iListOn P'.code P'.thr Λ' Q', ¬ Supported P Λ C Φ σ (joinMsg hκ (decode P' V)) →
        claimSum (fun r ↦ Φ r + 1 * lam * eqEval z r +
          1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
          (decode P' V) ≠
        σ + 1 * lam * y + 1 * lam * lam *
          ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k]) →
      J (qs, lam, qs.map W) (commits h₀)) :
    escRet (fun g h ↦ J g (commits h)) h₀ [] (queryFrag (P.κ + P.R) t i) ≤ eQuery P P' t := by
  unfold escRet
  rw [retExp_commits (fun g cs ↦ if J g cs then 0 else 1), List.append_nil]
  obtain ⟨A, hA, hcatch⟩ := exists_agreeSet_unsupported P P' hκ Λ Λ' Q' C Φ σ z y hsep
  have hd1 : 1 ≤ P.κ + P.R := by have := P.hκ; omega
  have hd2 : P.κ + P.R ≤ 192 := by have := P.h64; omega
  refine (retExp_queryFrag_le (P.κ + P.R) t i hd1 hd2 h₀ hW _
    (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A)
    ((((t + 1) * P'.listMax : ℕ) : ENNReal) / Fintype.card E) ?_).trans ?_
  · intro qs hr hlen hl
    by_cases hall : ∀ q ∈ qs, ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A
    · have : allIn (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A) qs = 1 := by
        unfold allIn
        split_ifs with h
        · rfl
        · exact absurd hall h
      rw [this]
      exact (avg_le_one _ fun _ ↦ by split_ifs <;> simp).trans le_self_add
    · have hgood : QueryGoodUnsupported P P' hκ Λ Λ' Q' C Φ σ z y qs := by
        by_contra hng
        exact hall fun q hq h ↦ hcatch qs hng q hq h (hΛ _ (hl q hq))
      have hcard := card_lambda_unsupported_le P P' hκ Λ Λ' Q' C Φ σ z y qs hr hgood
      refine le_trans ?_ le_add_self
      rw [avg_ite_le, ENNReal.div_eq_inv_mul]
      gcongr
      have hsub := Finset.card_le_card (s := univ.filter fun lam ↦ ¬ J (qs, lam, qs.map W)
          (commits h₀)) (t := univ.filter fun lam : E ↦ ∃ V ∈ iListOn P'.code P'.thr Λ' Q',
            ¬ Supported P Λ C Φ σ (joinMsg hκ (decode P' V)) ∧
            claimSum (fun r ↦ Φ r + 1 * lam * eqEval z r +
              1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
              (decode P' V) =
            σ + 1 * lam * y + 1 * lam * lam *
              ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k]) fun lam hlam ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        by_contra hno
        refine hlam (hJ qs lam hr hlen hl fun V hV hns heq ↦ hno ⟨V, hV, hns, heq⟩)
      rw [← hlen]
      exact_mod_cast hsub.trans hcard
  · rw [card_filter_mem, eQuery]
    exact add_le_add (pow_frac_le P A hA t) le_rfl

end Mid

/-- **The positions that let an unsupported residual pass lie in fewer than `A` columns.** -/
theorem exists_agreeSet_unsupported_final (P : LevelCode) (Λ : Finset (Fin P.n)) (C : Fin P.n → E)
    (Φ : List E → E) (σ : E) (G : (Fin P.κ → Bool) → E) (hns : ¬ Supported P Λ C Φ σ G) :
    ∃ A : Finset (Fin P.n), A.card + 1 ≤ P.thr ∧ ∀ qs : List ℕ,
      ¬ QueryGoodFinal P C Φ σ G qs → ∀ q ∈ qs, ∀ h : q < P.n,
        (⟨q, h⟩ : Fin P.n) ∈ Λ → (⟨q, h⟩ : Fin P.n) ∈ A := by
  by_cases hc : ∑ x, Φ (bitsL x) * G x = σ
  · refine ⟨Λ.filter fun x ↦ enc P.κ P.R G x = C x, ?_, fun qs hqs q hq ↦ ?_⟩
    · by_contra hlt
      exact hns ⟨hc, Nat.lt_succ_iff.mp (not_le.mp hlt)⟩
    · simp only [QueryGoodFinal, not_or, not_not, not_exists, not_and] at hqs
      intro hlt hΛ
      have h := hqs.2 q hq
      exact Finset.mem_filter.mpr ⟨hΛ, by
        simpa [encAt, wordAt, LevelCode.n, hlt] using h⟩
  · refine ⟨∅, by simpa using Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _)
      P.two_pow_le_thr), fun qs hqs ↦ absurd (Or.inl hc) hqs⟩

/-- **Lemma Q at the last level**: an unsupported residual satisfies the glued claim with
probability at most `eQueryFinal P t` over the group's positions and `λ`. -/
theorem escRet_queryFrag_unsupported_final_le (P : LevelCode) (t i : ℕ) (h₀ : List Ev) {wd : ℕ} {W : Word}
    (hW : (commits h₀)[i]? = some (P.κ + P.R, wd, W))
    (Λ : Finset (Fin P.n)) (hΛ : ∀ v : Fin P.n, (W v).length = wd → v ∈ Λ)
    (C : Fin P.n → E) (Φ : List E → E) (σ : E) (G : (Fin P.κ → Bool) → E)
    (hns : ¬ Supported P Λ C Φ σ G)
    (J : List ℕ × E × List (List K) → List (ℕ × ℕ × Word) → Prop)
    (hJ : ∀ (qs : List ℕ) (lam : E), (∀ q ∈ qs, q < P.n) → qs.length = t →
      (∀ q ∈ qs, (W q).length = wd) →
      ∑ x, (Φ (bitsL x) + 1 * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length)
          (bitsL x)) * G x ≠
        σ + 1 * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k] →
      J (qs, lam, qs.map W) (commits h₀)) :
    escRet (fun g h ↦ J g (commits h)) h₀ [] (queryFrag (P.κ + P.R) t i) ≤
      eQueryFinal P t := by
  unfold escRet
  rw [retExp_commits (fun g cs ↦ if J g cs then 0 else 1), List.append_nil]
  obtain ⟨A, hA, hcatch⟩ := exists_agreeSet_unsupported_final P Λ C Φ σ G hns
  have hd1 : 1 ≤ P.κ + P.R := by have := P.hκ; omega
  have hd2 : P.κ + P.R ≤ 192 := by have := P.h64; omega
  refine (retExp_queryFrag_le (P.κ + P.R) t i hd1 hd2 h₀ hW _
    (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A) ((t : ENNReal) / Fintype.card E) ?_).trans ?_
  · intro qs hr hlen hl
    by_cases hall : ∀ q ∈ qs, ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A
    · have : allIn (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A) qs = 1 := by
        unfold allIn
        split_ifs with h
        · rfl
        · exact absurd hall h
      rw [this]
      exact (avg_le_one _ fun _ ↦ by split_ifs <;> simp).trans le_self_add
    · have hgood : QueryGoodFinal P C Φ σ G qs := by
        by_contra hng
        exact hall fun q hq h ↦ hcatch qs hng q hq h (hΛ _ (hl q hq))
      have hcard := card_lambda_bad_le_final P C Φ σ G qs hr hgood
      refine le_trans ?_ le_add_self
      rw [avg_ite_le, ENNReal.div_eq_inv_mul]
      gcongr
      have hsub := Finset.card_le_card (s := univ.filter fun lam ↦ ¬ J (qs, lam, qs.map W)
          (commits h₀)) (t := univ.filter fun lam : E ↦
          ∑ x, (Φ (bitsL x) + 1 * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length)
            (bitsL x)) * G x =
          σ + 1 * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k]) fun lam hlam ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        by_contra hne
        exact hlam (hJ qs lam hr hlen hl hne)
      rw [← hlen]
      exact_mod_cast hsub.trans hcard
  · rw [card_filter_mem, eQueryFinal]
    exact add_le_add (pow_frac_le P A hA t) le_rfl

/-! ## The ladder's query terms -/

section Ladder

variable {μ : ℕ} {codes : ℕ → LevelCode}

/-- The arithmetic of the ladder at a level with a next level. -/
theorem ladderArith_at : ∀ (levels : List Whir.Level) (j pre i : ℕ) {level next : Whir.Level},
    LadderArith μ codes j pre levels → levels[i]? = some level → levels[i + 1]? = some next →
    ∃ pre', (codes (j + i)).κ + pre' + level.fold = μ ∧
      (codes (j + i + 1)).κ + (pre' + level.fold) + next.fold = μ
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | [_], _, _, _, _, _, _, _, h => by simp at h
  | l₀ :: l₁ :: rest, j, pre, 0, _, _, hA, hi, hn => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hn
    subst hi hn
    refine ⟨pre, by simpa using hA.1, ?_⟩
    have h2 := hA.2.2.2.2
    cases rest <;> exact h2.1
  | l₀ :: l₁ :: rest, j, pre, i + 1, _, _, hA, hi, hn => by
    simp only [List.getElem?_cons_succ] at hi hn
    obtain ⟨pre', h1, h2⟩ := ladderArith_at (l₁ :: rest) (j + 1) (pre + l₀.fold) i hA.2.2.2.2 hi hn
    exact ⟨pre', by rw [show j + (i + 1) = j + 1 + i by omega]; exact h1,
      by rw [show j + (i + 1) + 1 = j + 1 + i + 1 by omega]; exact h2⟩

/-- **The discounted query escape of a level with a next level** is among the opening's group
escapes. -/
theorem levelEps_query_le : ∀ (levels : List Whir.Level) (j i : ℕ) {level next : Whir.Level},
    levels[i]? = some level → levels[i + 1]? = some next →
    (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits *
        eQuery (codes (j + i)) (codes (j + i + 1)) level.queries ≤ levelEps codes j levels
  | [], _, _, _, _, h, _ => by simp at h
  | [_], _, _, _, _, _, h => by simp at h
  | l₀ :: l₁ :: rest, j, 0, _, _, hi, hn => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hn
    subst hi hn
    rw [levelEps, Nat.add_zero]
    exact (le_max_left _ _).trans (le_max_right _ _)
  | l₀ :: l₁ :: rest, j, i + 1, _, _, hi, hn => by
    simp only [List.getElem?_cons_succ] at hi hn
    rw [levelEps, show j + (i + 1) = j + 1 + i by omega]
    exact (levelEps_query_le (l₁ :: rest) (j + 1) i hi hn).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- **The discounted query escape of the last level** is among the opening's group escapes. -/
theorem levelEps_final_le : ∀ (levels : List Whir.Level) (j i : ℕ) {level : Whir.Level},
    levels[i]? = some level → levels.length = i + 1 →
    (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQueryFinal (codes (j + i)) level.queries ≤
      levelEps codes j levels
  | [], _, _, _, h, _ => by simp at h
  | [l₀], j, 0, _, hi, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rw [levelEps, Nat.add_zero]
    exact (le_max_left _ _).trans (le_max_right _ _)
  | [_], _, _ + 1, _, _, h => by simp at h
  | _ :: _ :: _, _, 0, _, _, h => by simp at h
  | l₀ :: l₁ :: rest, j, i + 1, _, hi, hl => by
    simp only [List.getElem?_cons_succ] at hi
    simp only [List.length_cons] at hl
    rw [levelEps, show j + (i + 1) = j + 1 + i by omega]
    exact (levelEps_final_le (l₁ :: rest) (j + 1) i hi (by simpa using hl)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Ladder

theorem admissible_of_ladder {μ R : ℕ} {levels : List Whir.Level}
    (h : Whir.ladder μ R = some levels) : Whir.Admissible μ R := by
  unfold Whir.ladder at h
  split at h
  · assumption
  · cases h

theorem retExp_zero {α : Type} (h₀ : List Ev) :
    ∀ (q : VerifierProgram α) (l : List Ev), retExp (fun _ _ ↦ 0) h₀ l q = 0
  | .ret _, _ => rfl
  | .fail, _ => rfl
  | .read _, _ => rfl
  | .grind _ _, _ => rfl
  | .commit _ _ _, _ => rfl
  | .sample k, l => by
    simp only [retExp, retExp_zero h₀ (k _), Finset.sum_const_zero, mul_zero]
  | .query i ps k, l => by
    simp only [retExp]
    split
    · exact retExp_zero h₀ _ _
    · rfl

/-! ## The densities -/

/-- **The density of Q at a level with a next commitment.** -/
theorem queryPassDensity : QueryPassDensity := by
  intro μ R levels hc i level next hi hn P P' h₀ wd W hW Λ hΛ Λ' Q' C Φ σ z y hsep
  obtain ⟨l₀, rest, rfl⟩ : ∃ l₀ rest, levels = l₀ :: rest := by
    cases levels with
    | nil => simp at hi
    | cons l₀ rest => exact ⟨l₀, rest, rfl⟩
  have hd := Whir.Params.deployed_spec_hyps (admissible_of_ladder hc) hc
  obtain ⟨pre', h1, h2⟩ := ladderArith_at (codes := Params.deployedCodes μ R) _ 0 0 i
    hd.2.2.2.2.2.1 hi hn
  simp only [zero_add] at h1 h2
  have hκ : P.κ = next.fold + P'.κ := by
    show (Params.deployedCodes μ R i).κ = next.fold + (Params.deployedCodes μ R (i + 1)).κ
    omega
  have hq := escRet_queryFrag_unsupported_le P P' hκ level.queries i h₀ hW Λ hΛ Λ' Q' C Φ σ z y
    hsep (fun g _ ↦ ¬ UnsupportedPasses P P' next.fold Λ Λ' Q' C Φ σ z y g)
    (fun qs lam _ _ _ hno ⟨V, hV, hns, heq⟩ ↦ hno V hV (fun hs ↦ hns ⟨hκ, hs⟩) heq)
  have hε := levelEps_query_le (codes := Params.deployedCodes μ R) (l₀ :: rest) 0 i hi hn
  simp only [zero_add] at hε
  calc (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
        escRet (fun g _ ↦ ¬ UnsupportedPasses P P' next.fold Λ Λ' Q' C Φ σ z y g) h₀ []
          (queryFrag (P.κ + P.R) level.queries i)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits * eQuery P P' level.queries := by gcongr
    _ ≤ whirEps (Params.deployedCodes μ R) (l₀ :: rest) := hε
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := hd.2.2.2.2.2.2

/-- **The density of Q at the last level.** -/
theorem queryPassDensityLast : QueryPassDensityLast := by
  intro μ R levels hc i level hi hl P h₀ wd W hW Λ hΛ C Φ σ G
  obtain ⟨l₀, rest, rfl⟩ : ∃ l₀ rest, levels = l₀ :: rest := by
    cases levels with
    | nil => simp at hi
    | cons l₀ rest => exact ⟨l₀, rest, rfl⟩
  have hd := Whir.Params.deployed_spec_hyps (admissible_of_ladder hc) hc
  have hε := levelEps_final_le (codes := Params.deployedCodes μ R) (l₀ :: rest) 0 i hi hl
  simp only [zero_add] at hε
  by_cases hns : Supported P Λ C Φ σ G
  · have h0 : escRet (fun g _ ↦ ¬ UnsupportedResidualPasses P Λ C Φ σ G g) h₀ []
        (queryFrag (P.κ + P.R) level.queries i) = 0 := by
      have hall : ∀ g, ¬ UnsupportedResidualPasses P Λ C Φ σ G g := fun g hp ↦ hp.1 hns
      unfold escRet
      simp only [hall, not_false_eq_true, ↓reduceIte]
      exact retExp_zero _ _ _
    rw [h0, mul_zero]
    exact zero_le
  · have hq := escRet_queryFrag_unsupported_final_le P level.queries i h₀ hW Λ hΛ C Φ σ G hns
      (fun g _ ↦ ¬ UnsupportedResidualPasses P Λ C Φ σ G g)
      (fun qs lam _ _ _ hne hp ↦ hne hp.2)
    calc (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits *
          escRet (fun g _ ↦ ¬ UnsupportedResidualPasses P Λ C Φ σ G g) h₀ []
            (queryFrag (P.κ + P.R) level.queries i)
        ≤ (2 : ℝ≥0∞)⁻¹ ^ Whir.queryGrindingBits * eQueryFinal P level.queries := by gcongr
      _ ≤ whirEps (Params.deployedCodes μ R) (l₀ :: rest) := hε
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := hd.2.2.2.2.2.2

/-- **A query group opens a column at every end**, so its challenges are never bad on its
boundary (`mustOpen_queryFrag`). -/
theorem queryGroupNotBad (prog : LeanVM.Semantics.LeanIsaProgram)
    (input : LeanVM.Semantics.PublicInput) : QueryGroupNotBad (seededLeanVm prog input) := by
  intro d t i h₀ l g hl hbad
  obtain ⟨rows, hr⟩ := Density.mustOpen_queryFrag d t i l g hl
  exact hbad.2.1 ⟨rows, by simpa using hr⟩

end
end Recursion
