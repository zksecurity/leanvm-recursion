/-
  Recursion.Doom.WhirList

  The enumerations are exhaustive, and the enumerated violation is WHIR's.
-/

module

public import RecursionStatement.Doom.WhirList

/-!
# The WHIR lists, enumerated

`mem_allE`, `mem_allBits`, `mem_allMsgs`: every element and every message is listed. A member of a
level's list is the encoding of its message (`mem_iListOn_iff`, through leanVM's `range_enc` and
`decode_enc`), so **`violB_iff`**: `violB` is `Viol`.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir

@[expose] public section

theorem mem_allK (k : K) : k ∈ allK := by
  refine List.mem_map.2 ⟨k.toBitVec.toNat, List.mem_range.2 k.toBitVec.isLt, ?_⟩
  apply BF64.toBitVec_injective
  simp [K.ofBits]

theorem mem_allE (x : E) : x ∈ allE := by
  have hx : x = E.ofLimbs (x.limb 0) (x.limb 1) (x.limb 2) :=
    E.ext fun i ↦ by fin_cases i <;> simp
  simp only [allE, List.mem_flatMap, List.mem_map]
  exact ⟨_, mem_allK _, _, mem_allK _, _, mem_allK _, hx.symm⟩

theorem mem_allBits : ∀ (κ : ℕ) (f : Fin κ → Bool), f ∈ allBits κ
  | 0, f => by
    simp only [allBits, List.mem_singleton]
    funext i
    exact i.elim0
  | κ + 1, f => by
    simp only [allBits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail f, mem_allBits κ _, ?_⟩
    rw [← Fin.cons_self_tail f]
    cases f 0 <;> simp

theorem exists_mem_allFns {α : Type} [DecidableEq α] (f : α → E) :
    ∀ dom : List α, ∃ f' ∈ allFns dom, ∀ x ∈ dom, f' x = f x
  | [] => ⟨_, List.mem_singleton_self _, by simp⟩
  | a :: as => by
    obtain ⟨f₀, h₀, hf₀⟩ := exists_mem_allFns f as
    refine ⟨fun x ↦ if x = a then f a else f₀ x, ?_, fun x hx ↦ ?_⟩
    · simp only [allFns, List.mem_flatMap, List.mem_map]
      exact ⟨f₀, h₀, f a, mem_allE _, rfl⟩
    · by_cases hxa : x = a
      · simp [hxa]
      · simp only [hxa, ↓reduceIte]
        exact hf₀ x ((List.mem_cons.1 hx).resolve_left hxa)

theorem mem_allMsgs {m κ : ℕ} (g : (Fin m → Bool) → (Fin κ → Bool) → E) : g ∈ allMsgs m κ := by
  obtain ⟨f', hf', hf⟩ := exists_mem_allFns (fun p : (Fin m → Bool) × (Fin κ → Bool) ↦ g p.1 p.2)
    ((allBits m).flatMap fun u ↦ (allBits κ).map fun x ↦ (u, x))
  refine List.mem_map.2 ⟨f', hf', funext fun u ↦ funext fun x ↦ hf (u, x) ?_⟩
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨u, mem_allBits m u, x, mem_allBits κ x, rfl⟩

/-- Closeness on `Λ` is agreement on at least `A` coordinates of `Λ`. -/
theorem isCloseOn_iff {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] (A : ℕ)
    (Λ : Finset ι) (O U : ρ → ι → E) : IsCloseOn A Λ O U ↔ A ≤ (Λ ∩ agreeSet O U).card := by
  constructor
  · rintro ⟨S, hSΛ, hS, hag⟩
    exact hS.trans (Finset.card_le_card fun x hx ↦ Finset.mem_inter.mpr
      ⟨hSΛ hx, (agreeOn_iff_subset_agreeSet O U S).mp hag hx⟩)
  · intro h
    exact ⟨Λ ∩ agreeSet O U, Finset.inter_subset_left, h,
      (agreeOn_iff_subset_agreeSet O U _).mpr Finset.inter_subset_right⟩

/-- **A member of a level's list on `Λ` is the encoding of a close message.** -/
theorem mem_iListOn_iff (P : LevelCode) {m : ℕ} (Λ : Finset (Fin P.n))
    (O V : (Fin m → Bool) → Fin P.n → E) :
    V ∈ iListOn P.code P.thr Λ O ↔ ∃ g : (Fin m → Bool) → (Fin P.κ → Bool) → E,
      V = (fun u ↦ enc P.κ P.R (g u)) ∧ P.thr ≤ (Λ ∩ agreeSet O V).card := by
  classical
  rw [mem_iListOn, isCloseOn_iff]
  constructor
  · rintro ⟨hcw, hcl⟩
    have hex : ∀ u, ∃ g, enc P.κ P.R g = V u := fun u ↦ by
      have : V u ∈ ReedSolomon.code (domain P.κ P.R P.h64) (2 ^ P.κ) := hcw u
      rw [← range_enc P.h64] at this
      exact this
    refine ⟨fun u ↦ (hex u).choose, funext fun u ↦ (hex u).choose_spec.symm, hcl⟩
  · rintro ⟨g, rfl, hcl⟩
    refine ⟨fun u ↦ ?_, hcl⟩
    show _ ∈ ReedSolomon.code (domain P.κ P.R P.h64) (2 ^ P.κ)
    rw [← range_enc P.h64]
    exact LinearMap.mem_range_self _ _

/-- **`Viol`, decided.** -/
theorem violB_iff (P : LevelCode) {m : ℕ} (Λ : Finset (Fin P.n))
    (O : (Fin m → Bool) → Fin P.n → E) (Φ : List E → E) (σ : E) :
    violB P.κ P.R P.thr Λ O Φ σ = true ↔ Viol P Λ O Φ σ := by
  simp only [violB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', closeB,
    decide_eq_false_iff_not, Viol]
  constructor
  · intro H V hV
    obtain ⟨g, rfl, hcl⟩ := (mem_iListOn_iff P Λ O V).1 hV
    rw [decode_enc]
    rcases H g (mem_allMsgs g) with h | h
    · exact absurd hcl h
    · exact of_decide_eq_true h
  · intro H g _
    by_cases hc : P.thr ≤ (Λ ∩ agreeSet O fun u ↦ enc P.κ P.R (g u)).card
    · refine .inr (decide_eq_true ?_)
      have := H _ ((mem_iListOn_iff P Λ O _).2 ⟨g, rfl, hc⟩)
      rwa [decode_enc] at this
    · exact .inl hc

end
end Recursion.Doom
