/-
  Recursion.Doom.WhirList

  The enumerations are exhaustive, and the enumerated violation is WHIR's.
-/

module

public import RecursionStatement.Doom.WhirList

/-!
# The WHIR lists, enumerated

`mem_allE`, `mem_allBits`, `mem_allMsgs`: every element and every message is listed. A member of a
level's list is the encoding of its message (`mem_iList_iff`, through leanVM's `range_enc` and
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

/-- **A member of a level's list is the encoding of a close message.** -/
theorem mem_iList_iff (P : LevelCode) {m : ℕ} (O V : (Fin m → Bool) → Fin P.n → E) :
    V ∈ iList P.code P.thr O ↔ ∃ g : (Fin m → Bool) → (Fin P.κ → Bool) → E,
      V = (fun u ↦ enc P.κ P.R (g u)) ∧ P.thr ≤ (agreeSet O V).card := by
  classical
  rw [mem_iList, isClose_iff_le_card_agreeSet]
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
theorem violB_iff (P : LevelCode) {m : ℕ} (O : (Fin m → Bool) → Fin P.n → E) (Φ : List E → E)
    (σ : E) : violB P.κ P.R P.thr O Φ σ = true ↔ Viol P O Φ σ := by
  simp only [violB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', closeB,
    decide_eq_false_iff_not, Viol]
  constructor
  · intro H V hV
    obtain ⟨g, rfl, hcl⟩ := (mem_iList_iff P O V).1 hV
    rw [decode_enc]
    rcases H g (mem_allMsgs g) with h | h
    · exact absurd hcl h
    · exact of_decide_eq_true h
  · intro H g _
    by_cases hc : P.thr ≤ (agreeSet O fun u ↦ enc P.κ P.R (g u)).card
    · refine .inr (decide_eq_true ?_)
      have := H _ ((mem_iList_iff P O _).2 ⟨g, rfl, hc⟩)
      rwa [decode_enc] at this
    · exact .inl hc

end
end Recursion.Doom
