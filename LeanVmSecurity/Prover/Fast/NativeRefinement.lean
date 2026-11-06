/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeExecute
public import LeanVmSecurity.Prover.Fast.WordBookRefinement

/-! Specification equations for the scalar executor's carrier specializations. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- Polynomial-coordinate zero is exactly field zero. -/
@[simp] theorem word_zero_iff (a : Word) : a.toField = 0 ↔ a.val = 0 := by
  change a.toField = (Word.ofField 0).toField ↔ _
  rw [Word.toField_injective.eq_iff]
  constructor
  · intro h; exact congrArg Word.val h
  · intro h; cases a; cases h; rfl

/-- The word extension's three coordinates have the protocol's limb order. -/
theorem coordinates (a : WordExt3) :
    a.toField = E.ofLimbs a.c0.toField a.c1.toField a.c2.toField := by
  apply E.ext
  intro i
  fin_cases i <;> rfl

/-- Subfield embedding preserves the complete extension word. -/
@[simp] theorem base_eq (a : Word) : (base a).toField = ofK a.toField := by
  apply E.ext
  intro i
  fin_cases i <;> rfl

/-- Subfield detection is precisely the reference base-field admission check. -/
theorem requireWord_eq (a : WordExt3) :
    (requireWord a).map Word.toField = requireK a.toField := by
  have h : IsInK a.toField ↔ a.c1.val = 0 ∧ a.c2.val = 0 := by
    change a.c1.toField = 0 ∧ a.c2.toField = 0 ↔ _
    simp only [word_zero_iff]
  simp only [requireWord, requireK, h]
  split <;> rfl

/-- Subfield multiplication specializes the six-product kernel without changing its field value. -/
theorem product_eq (a b : WordExt3) : (product a b).toField = a.toField * b.toField := by
  unfold product
  split
  · next h =>
    obtain ⟨a1, a2, b1, b2⟩ := h
    rw [base_eq, Word.toField_mulMasked, coordinates a, coordinates b,
      (word_zero_iff _).mpr a1, (word_zero_iff _).mpr a2,
      (word_zero_iff _).mpr b1, (word_zero_iff _).mpr b2,
      ← ofK_eq_ofLimbs, ← ofK_eq_ofLimbs, ofK_mul]
  · exact WordExt3.toField_mul a b

/-- Subfield inversion includes zero and agrees with the full extension inverse. -/
theorem inverse_eq (a : WordExt3) : (inverse a).toField = a.toField⁻¹ := by
  unfold inverse
  split
  · next h =>
    rw [base_eq, Word.toField_invMasked, coordinates a,
      (word_zero_iff _).mpr h.1, (word_zero_iff _).mpr h.2, ← ofK_eq_ofLimbs]
    exact map_inv₀ (algebraMap K E) a.c0.toField
  · exact WordExt3.toField_invWord a

/-- Native count updates preserve the exact reference pre-access count and interpreted memory. -/
theorem bump_eq (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val)
    (memory : WordMemory n) (i : Nat) :
    (bump book memory i).map (fun p => (p.1.toField, p.2.view)) = memory.view.bump i := by
  by_cases hi : i < n
  · rw [bump, dite_eq_left hi]
    simp only [Except.map, WordBook.power_eq book correct, WordMemory.view_setCount]
    simp only [Memory.bump, WordMemory.view, Array.getElem?_ofFn, hi, ↓reduceDIte, WordMemory.cell]
    rfl
  · simp only [bump, hi, ↓reduceDIte, Memory.bump, WordMemory.view, Array.getElem?_ofFn]
    rfl

/-- Native lane unpacking agrees with the canonical cells in both rate alignments. -/
theorem cellsToWordState_eq (odd : Bool) (cells : Array WordExt3) :
    cellsToWordState odd cells = Array.ofFn
      (cellsToState odd (fun i => (cells[i.val]!).toField)) := by
  apply Array.ext
  · simp only [cellsToWordState, Array.size_ofFn]
  · intro i hi hi'
    have hin : i < 25 := by simpa only [cellsToWordState, Array.size_ofFn] using hi
    have he : ∀ j : Fin 25, (cellsToWordState odd cells)[j.val]'(by simp [cellsToWordState]) =
        cellsToState odd (fun k => (cells[k.val]!).toField) j := by
      intro j
      simp only [cellsToWordState, Array.getElem_ofFn]
      cases odd <;> fin_cases j <;> rfl
    simpa only [Array.getElem_ofFn] using he ⟨i, hin⟩

/-- Native output packing agrees with the ISA's zero padding and all thirteen cells. -/
theorem wordStateToCell_eq (odd : Bool) (lanes : Array UInt64) (c : Fin 13) :
    (wordStateToCell odd lanes c.val).toField =
      stateToCells odd (fun i => lanes[i.val]!) c := by
  cases odd <;> fin_cases c <;> apply E.ext <;> intro j <;> fin_cases j <;> rfl

/-- Adding checked relative exponents denotes exactly the general field-address product. -/
theorem cached_address (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val)
    (frame offset : Word) (i j : Nat)
    (hi : book.lookup frame = some i) (hj : book.lookup offset = some j) :
    addressProduct frame offset = book.power (i + j) := by
  obtain ⟨hin, he⟩ := WordBook.lookup_sound book frame i hi
  obtain ⟨hjn, ho⟩ := WordBook.lookup_sound book offset j hj
  apply Word.toField_injective
  rw [addressProduct_eq, WordBook.power_eq book correct,
    ← he, ← ho, correct ⟨i, hin⟩, correct ⟨j, hjn⟩]
  exact (pow_add g i j).symm

/-- An ordinary PC increment preserves its retained exponent index. -/
theorem next_index (pc : Word) (i : Nat) (hi : pc.toField = gpow i) :
    (Word.mk (Word.xtime pc.val)).toField = gpow (i + 1) := by
  rw [Word.toField_xtime, hi]
  exact (gpow_succ i).symm

/-- A bounded cached operand index is exactly the checked resolution of its field-address product. -/
theorem cached_resolve (n : Nat) (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book)
    (frame offset : Word) (i j : Nat)
    (hi : book.lookup frame = some i) (hj : book.lookup offset = some j) (sumBound : i + j < n) :
    resolve book (addressProduct frame offset) = .ok (i + j) := by
  rw [cached_address book (WordBook.build_correct n hf book built) frame offset i j hi hj]
  unfold resolve
  rw [WordBook.lookup_power_build n hf bound book built ⟨i + j, sumBound⟩]

/-- The retained successor PC index agrees with the complete native reverse lookup. -/
theorem next_lookup (n : Nat) (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book)
    (pc : Word) (i : Nat) (found : book.lookup pc = some i) (nextBound : i + 1 < n) :
    book.lookup ⟨Word.xtime pc.val⟩ = some (i + 1) := by
  apply (WordBook.lookup_build_iff n hf bound book built _ _).mpr
  exact ⟨nextBound, next_index pc i (WordBook.lookup_build_sound n hf book built pc i found).2⟩

end LeanVmSecurity.Prover.Fast.Native
