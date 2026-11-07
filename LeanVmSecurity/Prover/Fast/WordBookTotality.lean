/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.WordBookRefinement
public import Mathlib.Data.Finset.Card

/-! Totality of bounded linear probing at the address book's one-half load bound. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.WordBook
open BF64

/-- Every slot is either empty or contains an allocated exponent plus one. -/
def ValidSlots (slots : Packed.Buffer (2 * n)) : Prop :=
  ∀ j : Fin (2 * n), (Packed.read slots j).val.toNat ≤ n

/-- The finite set of occupied reverse-index slots. -/
def occupied (slots : Packed.Buffer (2 * n)) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun j => (Packed.read slots j).val ≠ 0

/-- The mixed starting slot is inside a nonempty reverse-index buffer. -/
theorem initialSlot_lt (n : Nat) (positive : 0 < n) (hf : 24 * n < USize.size)
    (address : UInt64) : (initialSlot n address).toNat < 2 * n := by
  unfold initialSlot
  rw [USize.toNat_mod, USize.toNat_ofNat_of_lt' (by omega)]
  exact Nat.mod_lt _ (by omega)

/-- The successor probe wraps at capacity without overflowing the native index carrier. -/
theorem nextSlot_nat (n : Nat) (_positive : 0 < n) (hf : 24 * n < USize.size)
    (slot : USize) (hs : slot.toNat < 2 * n) :
    (nextSlot n slot).toNat = if slot.toNat + 1 < 2 * n then slot.toNat + 1 else 0 := by
  have hc : ((2 * n).toUSize).toNat = 2 * n := USize.toNat_ofNat_of_lt' (by omega)
  have hn : (slot + 1).toNat = slot.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one,
      Nat.mod_eq_of_lt (by change slot.toNat + 1 < USize.size; omega)]
  unfold nextSlot
  simp only [USize.lt_iff_toNat_lt, hc, hn]
  split <;> simp only [hn, USize.toNat_zero]

/-- Every successor of an allocated probe slot is allocated. -/
theorem nextSlot_lt (n : Nat) (positive : 0 < n) (hf : 24 * n < USize.size)
    (slot : USize) (hs : slot.toNat < 2 * n) : (nextSlot n slot).toNat < 2 * n := by
  rw [nextSlot_nat n positive hf slot hs]
  split <;> omega

/-- Forward cyclic distance from one allocated slot to another. -/
def distance (capacity start target : Nat) : Nat :=
  if start ≤ target then target - start else capacity - start + target

/-- A full-capacity probe budget reaches every allocated slot. -/
theorem distance_lt (capacity start target : Nat) (hs : start < capacity) (ht : target < capacity) :
    distance capacity start target < capacity := by
  unfold distance
  split <;> omega

/-- Before reaching the target, advancing one slot decreases cyclic distance by one. -/
theorem distance_next (n : Nat) (positive : 0 < n) (hf : 24 * n < USize.size)
    (slot : USize) (hs : slot.toNat < 2 * n) (target : Fin (2 * n))
    (different : slot.toNat ≠ target.val) :
    distance (2 * n) (nextSlot n slot).toNat target.val + 1 =
      distance (2 * n) slot.toNat target.val := by
  rw [nextSlot_nat n positive hf slot hs]
  unfold distance
  split_ifs <;> have := target.isLt <;> omega

/-- A valid reverse index with a reachable empty slot admits insertion within the remaining budget. -/
theorem insert_reaches_empty (book : WordBook n) (positive : 0 < n)
    (valid : ValidSlots book.slots) (index : Fin n) (empty : Fin (2 * n))
    (empty_value : (Packed.read book.slots empty).val = 0)
    (fuel : Nat) (slot : USize) (hs : slot.toNat < 2 * n)
    (budget : distance (2 * n) slot.toNat empty.val < fuel) :
    ∃ result, insert book.powers book.fits (Packed.read book.powers index).val index.val
      fuel slot book.slots = .ok result := by
  induction fuel generalizing slot with
  | zero => omega
  | succ fuel ih =>
    rw [insert, dite_eq_left hs]
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · next nonempty =>
      have different : slot.toNat ≠ empty.val := by
        intro equal
        have same : (⟨slot.toNat, hs⟩ : Fin (2 * n)) = empty := Fin.ext equal
        apply nonempty
        simp only [readWord_eq, same, empty_value, UInt64.toNat_zero]
      have hc : (readWord book.slots ⟨slot.toNat, hs⟩ (by have := book.fits; omega)).val.toNat - 1 < n := by
        have hv := valid ⟨slot.toNat, hs⟩
        simp only [readWord_eq] at nonempty ⊢
        omega
      rw [dite_eq_left hc]
      split
      · exact ⟨_, rfl⟩
      · apply ih (nextSlot n slot) (nextSlot_lt n positive book.fits slot hs)
        have next := distance_next n positive book.fits slot hs empty different
        omega

/-- Successful insertion performs exactly one packed slot write. -/
theorem insert_is_write (book : WordBook n) (index fuel : Nat) (slot : USize)
    (address : UInt64) (result : Packed.Buffer (2 * n))
    (success : insert book.powers book.fits address index fuel slot book.slots = .ok result) :
    ∃ j : Fin (2 * n), result = writeWord book.slots j ⟨UInt64.ofNat (index + 1)⟩
      (by have := book.fits; omega) := by
  induction fuel generalizing slot with
  | zero => cases success
  | succ fuel ih =>
    rw [insert] at success
    split at success
    · next hs =>
      dsimp only at success
      split at success
      · cases success; exact ⟨⟨slot.toNat, hs⟩, rfl⟩
      · split at success
        · split at success
          · cases success; exact ⟨⟨slot.toNat, hs⟩, rfl⟩
          · exact ih _ success
        · cases success
    · cases success

/-- Writing an allocated exponent keeps all reverse slots within their decoding bound. -/
theorem validSlots_write (slots : Packed.Buffer (2 * n)) (valid : ValidSlots slots)
    (bound : n < 2 ^ 64) (i : Fin n) (j : Fin (2 * n)) (hf : 8 * (2 * n) < USize.size) :
    ValidSlots (writeWord slots j ⟨UInt64.ofNat (i.val + 1)⟩ hf) := by
  intro k
  rw [writeWord_eq, Packed.read_write]
  split
  · rw [UInt64.toNat_ofNat_of_lt' (by have := i.isLt; change _ < 2 ^ 64; omega)]
    have := i.isLt
    omega
  · exact valid k

/-- A slot write increases occupancy by at most one. -/
theorem occupied_write_le (slots : Packed.Buffer (2 * n)) (j : Fin (2 * n))
    (value : Word) (hf : 8 * (2 * n) < USize.size) :
    (occupied (writeWord slots j value hf)).card ≤ (occupied slots).card + 1 := by
  have subset : occupied (writeWord slots j value hf) ⊆ Insert.insert j (occupied slots) := by
    intro k hk
    by_cases equal : j = k
    · subst k; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and,
        writeWord_eq, Packed.read_write, equal, ite_false] at hk ⊢
      exact hk
  exact (Finset.card_le_card subset).trans (Finset.card_insert_le _ _)

/-- A zero-allocated packed buffer reads zero at every word. -/
theorem read_zeros (n : Nat) (i : Fin n) : Packed.read (zeros n) i = ⟨0⟩ := by
  have byte (k : Nat) : (ByteArray.mk (Array.replicate (8 * n) 0)).get! k = 0 := by
    simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate]
    split <;> rfl
  simp only [zeros_eq, Packed.read, Packed.get, Packed.zeros, ByteArray.zeros_eq,
    ByteArray.getUInt32LE, ByteArray.getUInt32LE!, byte]
  split_ifs <;> rfl

/-- Zero allocation has no occupied slots and no invalid sentinels. -/
theorem zeros_valid (n : Nat) : ValidSlots (zeros (2 * n)) ∧ occupied (zeros (2 * n)) = ∅ := by
  constructor
  · intro j
    rw [read_zeros]
    exact Nat.zero_le _
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j
    simp only [occupied, Finset.mem_filter, read_zeros, ne_eq, not_true_eq_false, and_false, not_false_eq_true]

/-- Any reverse index below full occupancy has an empty slot. -/
theorem exists_empty (slots : Packed.Buffer (2 * n)) (sparse : (occupied slots).card < 2 * n) :
    ∃ j : Fin (2 * n), (Packed.read slots j).val = 0 := by
  have small : (occupied slots).card < (Finset.univ : Finset (Fin (2 * n))).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using sparse
  obtain ⟨j, _, absent⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  refine ⟨j, ?_⟩
  simpa only [occupied, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using absent

/-- An insertion into a valid, nonfull reverse index always succeeds. -/
theorem insert_total (book : WordBook n) (positive : 0 < n) (valid : ValidSlots book.slots)
    (sparse : (occupied book.slots).card < 2 * n) (index : Fin n) :
    ∃ result, insert book.powers book.fits (Packed.read book.powers index).val index.val
      (2 * n) (initialSlot n (Packed.read book.powers index).val) book.slots = .ok result := by
  obtain ⟨empty, empty_value⟩ := exists_empty book.slots sparse
  exact insert_reaches_empty book positive valid index empty empty_value _ _
    (initialSlot_lt n positive book.fits _)
    (distance_lt _ _ _ (initialSlot_lt n positive book.fits _) empty.isLt)

/-- A bounded insertion schedule is total and preserves validity and its occupancy budget. -/
theorem indices_total (book : WordBook n) (bound : n < 2 ^ 64) (indices : List Nat)
    (bounded : ∀ i ∈ indices, i < n) (valid : ValidSlots book.slots)
    (budget : (occupied book.slots).card + indices.length ≤ n) :
    ∃ result, (forIn' indices book.slots (fun i hi slots => do
      let next ← insert book.powers book.fits (Packed.read book.powers ⟨i, bounded i hi⟩).val
        i (2 * n) (initialSlot n (Packed.read book.powers ⟨i, bounded i hi⟩).val) slots
      pure (ForInStep.yield next))) = .ok result ∧
      ValidSlots result ∧ (occupied result).card ≤ (occupied book.slots).card + indices.length := by
  induction indices generalizing book with
  | nil => exact ⟨book.slots, rfl, valid, Nat.le_refl _⟩
  | cons first rest ih =>
    have firstBound := bounded first List.mem_cons_self
    have restBound : ∀ i ∈ rest, i < n := fun i hi => bounded i (List.mem_cons_of_mem first hi)
    have positive : 0 < n := by simp only [List.length_cons] at budget; omega
    obtain ⟨middle, inserted⟩ := insert_total book positive valid (by
      simp only [List.length_cons] at budget; omega) ⟨first, firstBound⟩
    obtain ⟨slot, changed⟩ := insert_is_write book first _ _ _ middle inserted
    have nextValid : ValidSlots middle := by
      rw [changed]
      exact validSlots_write book.slots valid bound ⟨first, firstBound⟩ slot _
    have nextCard : (occupied middle).card ≤ (occupied book.slots).card + 1 := by
      rw [changed]
      exact occupied_write_le _ _ _ _
    have nextBudget : (occupied middle).card + rest.length ≤ n := by
      simp only [List.length_cons] at budget
      omega
    obtain ⟨result, finished, finalValid, finalCard⟩ :=
      ih {book with slots := middle} restBound nextValid nextBudget
    dsimp only at finalCard
    refine ⟨result, ?_, finalValid, ?_⟩
    · rw [List.forIn'_cons]
      simpa only [inserted, bind, Except.bind, pure, Except.pure] using finished
    · simp only [List.length_cons]
      omega

/-- Address-book construction always succeeds for representable allocated exponents. -/
theorem build_total (n : Nat) (hf : 24 * n < USize.size) (bound : n < 2 ^ 64) :
    ∃ book, build n hf = .ok book := by
  let powers := fillPowers n 0 (by omega) 1 (zeros n) hf
  let initial : WordBook n := ⟨powers, zeros (2 * n), hf⟩
  have bounded : ∀ j ∈ List.range' 0 n, j < n := by
    intro j hj
    obtain ⟨k, hk, equal⟩ := List.mem_range'.mp hj
    omega
  obtain ⟨slots, finished, _, _⟩ := indices_total initial bound (List.range' 0 n) bounded
    (zeros_valid n).1 (by
      simp only [initial, (zeros_valid n).2, Finset.card_empty, List.length_range', Nat.zero_add, le_refl])
  refine ⟨⟨powers, slots, hf⟩, ?_⟩
  unfold build
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, readWord_eq]
  change (do
    let result ← forIn' (List.range' 0 n) initial.slots (fun j hj slots => do
      let next ← insert initial.powers initial.fits (Packed.read initial.powers ⟨j, bounded j hj⟩).val
        j (2 * n) (initialSlot n (Packed.read initial.powers ⟨j, bounded j hj⟩).val) slots
      pure (ForInStep.yield next))
    pure (⟨powers, result, hf⟩ : WordBook n)) = _
  rw [finished]
  rfl

end LeanVmSecurity.Prover.Fast.WordBook
