/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.WordBookTotality
public import Std.Data.HashMap.Lemmas

/-! Agreement of the reference hash index and the packed address index with semantic lookup. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The mathematical consecutive-address insertion schedule of the reference hash index. -/
def addressIndexFrom : Nat → Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | 0, _, index => index
  | remaining + 1, start, index =>
    addressIndexFrom remaining (start + 1) (index.insert (gpow start).toBitVec.toNat start)

/-- The reference loop maintains the current power while inserting its consecutive addresses. -/
theorem addressIndex_loop (remaining start : Nat) (index : Std.HashMap Nat Nat) :
    (forIn (List.range' start remaining) (index, gpow start) (fun i state =>
      pure (ForInStep.yield (state.1.insert state.2.toBitVec.toNat i, g * state.2))) :
        Id (Std.HashMap Nat Nat × K)) =
      pure (addressIndexFrom remaining start index, gpow (start + remaining)) := by
  induction remaining generalizing start index with
  | zero => rfl
  | succ remaining ih =>
    rw [List.range'_succ, List.forIn_cons]
    simp only [pure_bind]
    rw [← gpow_succ, ih]
    simp only [addressIndexFrom, Nat.add_assoc, Nat.add_comm 1 remaining]

/-- The reference book contains exactly its mathematical consecutive-address insertion schedule. -/
theorem buildAddresses_index (memoryLog : Nat) :
    (Addresses.build memoryLog).index = addressIndexFrom (2 ^ memoryLog) 0 {} := by
  unfold Addresses.build
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  change (do
    let state ← (forIn (List.range' 0 (2 ^ memoryLog)) ({}, gpow 0) (fun i state =>
      pure (ForInStep.yield (state.1.insert state.2.toBitVec.toNat i, g * state.2))) :
        Id (Std.HashMap Nat Nat × K))
    pure (⟨memoryLog, state.1⟩ : Addresses)).run.index = _
  rw [addressIndex_loop]
  rfl

/-- Consecutive address insertions recover every inserted exponent and preserve all other hits. -/
theorem addressIndexFrom_lookup (remaining start : Nat) (index : Std.HashMap Nat Nat)
    (bound : start + remaining ≤ 2 ^ 64 - 1) (i : Nat) (hi : i < 2 ^ 64 - 1) :
    (addressIndexFrom remaining start index)[(gpow i).toBitVec.toNat]? =
      if start ≤ i ∧ i < start + remaining then some i else index[(gpow i).toBitVec.toNat]? := by
  induction remaining generalizing start index with
  | zero =>
    simp only [addressIndexFrom, Nat.add_zero, show ¬ (start ≤ i ∧ i < start) by omega, ite_false]
  | succ remaining ih =>
    rw [addressIndexFrom, ih (start + 1) _ (by omega), Std.HashMap.getElem?_insert]
    by_cases equal : start = i
    · subst i
      simp only [BEq.rfl, ite_true,
        show ¬ (start + 1 ≤ start ∧ start < start + 1 + remaining) by omega, ite_false,
        show start ≤ start ∧ start < start + (remaining + 1) by omega,
        and_self, ite_true]
    · have different : (gpow start).toBitVec.toNat ≠ (gpow i).toBitVec.toNat := by
        intro keys
        apply equal
        exact gpow_injOn (show start < 2 ^ 64 - 1 by omega) hi
          (BF64.toBitVec_injective (BitVec.eq_of_toNat_eq keys))
      have noKey : ((gpow start).toBitVec.toNat == (gpow i).toBitVec.toNat) = false :=
        beq_eq_false_iff_ne.mpr different
      simp only [noKey, Bool.false_eq_true, ite_false]
      have interval : (start + 1 ≤ i ∧ i < start + 1 + remaining) ↔
          (start ≤ i ∧ i < start + (remaining + 1)) := by omega
      simp only [interval]

/-- Every allocated exponent is present in the reference address book. -/
theorem buildAddresses_lookup (memoryLog : Nat) (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (i : Fin (2 ^ memoryLog)) : (Addresses.build memoryLog).lookup (gpow i.val) = some i := by
  unfold Addresses.lookup
  have log_eq : (Addresses.build memoryLog).logSize = memoryLog := rfl
  simp only [log_eq]
  rw [buildAddresses_index, addressIndexFrom_lookup _ _ _ (by omega) _ (by have := i.isLt; omega)]
  simp only [Nat.zero_le, Nat.zero_add, i.isLt, and_self, ite_true,
    Option.bind_eq_bind, Option.bind_some, ↓reduceDIte]
  exact congrArg some (Fin.ext rfl)

/-- The reference address lookup accepts exactly semantic exponent addresses. -/
theorem buildAddresses_lookup_iff (memoryLog : Nat) (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1)
    (address : K) (i : Fin (2 ^ memoryLog)) :
    (Addresses.build memoryLog).lookup address = some i ↔ address = gpow i.val := by
  constructor
  · exact Addresses.lookup_sound _ _ _
  · intro equal
    rw [equal]
    exact buildAddresses_lookup memoryLog bound i

end LeanVmSecurity.Prover.Fast

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- Native and reference address books accept exactly the same words, including failed lookups. -/
theorem lookup_reference_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book) (address : Word) :
    book.lookup address = ((Addresses.build memoryLog).lookup address.toField).map Fin.val := by
  apply Option.ext
  intro i
  rw [WordBook.lookup_build_iff _ hf bound book built]
  constructor
  · rintro ⟨hi, equal⟩
    rw [(buildAddresses_lookup_iff memoryLog bound address.toField ⟨i, hi⟩).mpr equal]
    rfl
  · intro found
    obtain ⟨j, hj, equal⟩ := Option.map_eq_some_iff.mp found
    cases equal
    exact ⟨j.isLt, (buildAddresses_lookup_iff memoryLog bound address.toField j).mp hj⟩

end LeanVmSecurity.Prover.Fast
