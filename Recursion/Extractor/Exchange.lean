/-
  Recursion.Extractor.Exchange

  The exchange argument of lemma L, and lemma U for one lane and for interleaved words.
-/

module

public import Recursion.Extractor.LemmaS

/-!
# Exchange and uniqueness

**Lemma U** (`eq_of_agree_code`, `enc_eq_of_agree`): two interleaved codewords of a level's code
that agree on `2^κ` columns are equal, and so are two encodings.

**The exchange** (`exchange`): let every set `ρ` of `A` columns of `S` have a witness `x_ρ` that
agrees with the word on `ρ`, and let agreement on `k` common columns carry agreement from one
witness to another. If `k + 1 ≤ A ≤ |S|`, one witness agrees with the word on all of `S`: for a
column `v` of `S` outside a fixed `ρ₀`, the set `ρ₀` with one column exchanged for `v` shares
`A − 1 ≥ k` columns with `ρ₀`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

@[expose] public section

/-- **Lemma U for interleaved words.** -/
theorem eq_of_agree_code (P : LevelCode) {ι : Type} {U V : ι → Fin P.n → E}
    (hU : IsInterleavedCodeword P.code U) (hV : IsInterleavedCodeword P.code V)
    (T : Finset (Fin P.n)) (hT : 2 ^ P.κ ≤ T.card) (h : ∀ r, ∀ v ∈ T, U r v = V r v) : U = V :=
  eq_of_isInterleavedCodeword_of_agreeOn (domain P.κ P.R P.h64) hU hV T hT h

/-- **Lemma U for encodings.** -/
theorem enc_eq_of_agree {κ R : ℕ} (h64 : κ + R ≤ 64) (g g' : (Fin κ → Bool) → E)
    (T : Finset (Fin (2 ^ (κ + R)))) (hT : 2 ^ κ ≤ T.card)
    (h : ∀ v ∈ T, enc κ R g v = enc κ R g' v) : enc κ R g = enc κ R g' := by
  have hc : ∀ g₀ : (Fin κ → Bool) → E,
      IsInterleavedCodeword (ReedSolomon.code (domain κ R h64) (2 ^ κ))
        (fun _ : Unit ↦ enc κ R g₀) := fun g₀ _ ↦ by
    rw [← range_enc h64]; exact LinearMap.mem_range_self _ _
  have := eq_of_isInterleavedCodeword_of_agreeOn (domain κ R h64) (hc g) (hc g') T hT
    fun _ v hv ↦ h v hv
  exact congrFun this ()

/-- **The exchange.** -/
theorem exchange {n : ℕ} (S : Finset (Fin n)) {A k : ℕ} (hA : A ≤ S.card) (hk : k + 1 ≤ A)
    {X : Type} (good : Finset (Fin n) → X → Prop) (agreeW : X → Fin n → Prop)
    (hgood : ∀ ρ ⊆ S, ρ.card = A → ∃ x, good ρ x ∧ ∀ v ∈ ρ, agreeW x v)
    (transfer : ∀ ρ ρ' x y (T : Finset (Fin n)), good ρ x → good ρ' y → k ≤ T.card →
      (∀ v ∈ T, agreeW x v) → (∀ v ∈ T, agreeW y v) → ∀ v, agreeW y v → agreeW x v) :
    ∃ ρ₀ x, ρ₀ ⊆ S ∧ ρ₀.card = A ∧ good ρ₀ x ∧ ∀ v ∈ S, agreeW x v := by
  classical
  obtain ⟨ρ₀, hρ₀, hcard⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨x, hx, hxa⟩ := hgood ρ₀ hρ₀ hcard
  refine ⟨ρ₀, x, hρ₀, hcard, hx, fun v hv ↦ ?_⟩
  by_cases hvρ : v ∈ ρ₀
  · exact hxa v hvρ
  obtain ⟨y₀, hy₀⟩ : ρ₀.Nonempty := Finset.card_pos.1 (by omega)
  set ρ := insert v (ρ₀.erase y₀) with hρ
  have hρS : ρ ⊆ S := Finset.insert_subset hv ((Finset.erase_subset _ _).trans hρ₀)
  have hρc : ρ.card = A := by
    rw [hρ, Finset.card_insert_of_notMem (fun h ↦ hvρ (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hy₀, hcard]
    omega
  obtain ⟨y, hy, hya⟩ := hgood ρ hρS hρc
  refine transfer ρ₀ ρ x y (ρ₀.erase y₀) hx hy ?_ (fun w hw ↦ hxa w (Finset.mem_of_mem_erase hw))
    (fun w hw ↦ hya w (Finset.mem_insert_of_mem hw)) v (hya v (Finset.mem_insert_self _ _))
  rw [Finset.card_erase_of_mem hy₀, hcard]
  omega

end
end Recursion
