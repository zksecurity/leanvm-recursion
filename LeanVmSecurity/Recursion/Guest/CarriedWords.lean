/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.DeferredAdvice

/-! The carried reader retains the exact ordered words consumed by statement packing. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.CarriedWords
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The reader's alternating pair projection has the source packing's complete input order. -/
theorem values_order (pairs : Fin 12 → E × E) :
    List.ofFn (DeferredAdvice.values pairs) = StatementPacking.inputWords (List.ofFn pairs) := by
  rfl

/-- A full-width allocation decodes to the same point coordinates followed by the same value. -/
theorem array_claim (setup : Setup) (dimension : setup.variables = 23)
    (memory : Memory) (pointer : E) (values : Fin 24 → E)
    (accessed : memory.cellsAt pointer 0 24 = .ok (Array.ofFn values)) :
    ∃ claim : Claim setup, readClaimAt setup memory pointer = .ok claim ∧
      claim.paddedWords = List.ofFn values := by
  let claim : Claim setup := ⟨fun i => (Array.ofFn values)[i.val]!, (Array.ofFn values)[setup.variables]!⟩
  have parsed : readClaimAt setup memory pointer = .ok claim := by
    unfold readClaimAt
    rw [show setup.variables + 1 = 24 by omega, accessed]
    rfl
  have words : claim.words = List.ofFn values := by
    change List.ofFn claim.point ++ [claim.value] = List.ofFn values
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, List.length_cons,
        List.length_nil, dimension]
    · intro i left right
      simp only [List.length_ofFn] at right
      by_cases early : i < setup.variables
      · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using early), List.getElem_ofFn]
        simp only [List.getElem_ofFn]
        change (Array.ofFn values)[i]! = values ⟨i, right⟩
        rw [getElem!_pos (Array.ofFn values) i (by simpa only [Array.size_ofFn] using right), Array.getElem_ofFn]
      · have last : i = setup.variables := by omega
        subst i
        rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]
        change (Array.ofFn values)[setup.variables]! = values ⟨setup.variables, right⟩
        rw [getElem!_pos (Array.ofFn values) setup.variables
          (by simpa only [Array.size_ofFn] using right), Array.getElem_ofFn]
  refine ⟨claim, parsed, ?_⟩
  rw [Claim.paddedWords, words]
  simp only [List.length_ofFn, show 24 % 2 ≠ 1 by decide, ↓reduceIte, List.append_nil]

/-- Actual statement-packing accesses supply both carried decoding and its exact hashed word list. -/
theorem pairs_claim (setup : Setup) (dimension : setup.variables = 23)
    {κ : Nat} (image : MemImage κ) (small : κ < 64) (base : K)
    (deferred : E) (pairs : Fin 12 → E × E)
    (actual : ∀ p, StatementPacking.PairAt image.read base deferred p.val (pairs p).1 (pairs p).2) :
    ∃ claim : Claim setup,
      readClaimAt setup (Memory.mk (imageBytes image) κ) deferred = .ok claim ∧
      claim.paddedWords = StatementPacking.inputWords (List.ofFn pairs) := by
  obtain ⟨claim, parsed, words⟩ := array_claim setup dimension _ deferred
    (DeferredAdvice.values pairs) (DeferredAdvice.pairs_cells image small base deferred pairs actual)
  exact ⟨claim, parsed, words.trans (values_order pairs)⟩

/-- Any successful carried decode retains the exact payload words of the actual packing witness. -/
theorem decoded_words (setup : Setup) (dimension : setup.variables = 23)
    {κ : Nat} (image : MemImage κ) (small : κ < 64) (base : K)
    (deferred : E) (pairs : Fin 12 → E × E) (claim : Claim setup)
    (actual : ∀ p, StatementPacking.PairAt image.read base deferred p.val (pairs p).1 (pairs p).2)
    (decoded : readClaimAt setup (Memory.mk (imageBytes image) κ) deferred = .ok claim) :
    claim.paddedWords = StatementPacking.inputWords (List.ofFn pairs) := by
  obtain ⟨found, parsed, words⟩ := pairs_claim setup dimension image small base deferred pairs actual
  cases Except.ok.inj (parsed.symm.trans decoded)
  exact words

end LeanVmSecurity.Recursion.GuestReader.CarriedWords
