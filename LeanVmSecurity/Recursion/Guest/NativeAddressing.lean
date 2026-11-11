/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Addressing
public import LeanVmSecurity.Prover.Fast.WordBookRefinement

/-! Packed addressing is an optimization of the semantic reader on representable memory domains. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Prover

/-- A successfully built native index agrees with semantic lookup on the exact logical memory domain. -/
theorem native_index_eq {κ capacity : Nat} (small : κ < 64) (space : 2 ^ κ ≤ capacity)
    (fits : 24 * capacity < USize.size) (bound : capacity ≤ 2 ^ 64 - 1)
    (book : Fast.WordBook capacity) (built : Fast.WordBook.build capacity fits = .ok book) (address : K) :
    (addressTable κ)[addressKey address]?.map Fin.val =
      (book.lookup (BF64.Word.ofField address)).filter (fun index => decide (index < 2 ^ κ)) := by
  apply Option.ext
  intro index
  rw [Option.map_eq_some_iff, addressTable_eq_gLog small, Option.filter_eq_some_iff,
    Fast.WordBook.lookup_build_iff capacity fits bound book built]
  simp only [BF64.Word.toField_ofField, decide_eq_true_eq]
  constructor
  · rintro ⟨i, found, rfl⟩
    exact ⟨⟨Nat.lt_of_lt_of_le i.isLt space, (gLog?_spec small).mp found⟩, i.isLt⟩
  · rintro ⟨⟨_, addressEq⟩, inside⟩
    exact ⟨⟨index, inside⟩, (gLog?_spec small).mpr addressEq, rfl⟩

/-- The packed inverse checks the same extension shape and logical address range as the reference reader. -/
def Memory.logPacked {capacity : Nat} (memory : Memory) (book : Fast.WordBook capacity)
    (value : E) : Except String Nat := do
  unless value.limb 1 == 0 && value.limb 2 == 0 do throw "non-base-field generator power"
  match (book.lookup (BF64.Word.ofField (value.limb 0))).filter (fun index => decide (index < 2 ^ memory.logSize)) with
  | some index => return index
  | none => throw "not a bounded generator power"

/-- Native lookup changes no result on representable images; host-width premises stay in this optimization theorem. -/
theorem Memory.logPacked_eq {capacity : Nat} (memory : Memory) (small : memory.logSize < 64)
    (space : memory.size ≤ capacity) (fits : 24 * capacity < USize.size)
    (bound : capacity ≤ 2 ^ 64 - 1) (book : Fast.WordBook capacity)
    (built : Fast.WordBook.build capacity fits = .ok book) (value : E) :
    memory.logPacked book value = memory.log value := by
  unfold Memory.logPacked Memory.log
  rw [← native_index_eq small space fits bound book built (value.limb 0)]
  cases (addressTable memory.logSize)[addressKey (value.limb 0)]? <;> rfl

/-- Native address resolution followed by the identical byte reader preserves every demanded cell. -/
theorem memory_native_cellAt_eq {capacity : Nat} (memory : Memory) (small : memory.logSize < 64)
    (space : memory.size ≤ capacity) (fits : 24 * capacity < USize.size)
    (bound : capacity ≤ 2 ^ 64 - 1) (book : Fast.WordBook capacity)
    (built : Fast.WordBook.build capacity fits = .ok book) (pointer : E) (offset : Nat) :
    (do memory.cell (← memory.logPacked book (pointer * ofK (gpow offset)))) = memory.cellAt pointer offset := by
  rw [Memory.logPacked_eq memory small space fits bound book built]
  rfl

end LeanVmSecurity.Recursion.GuestReader
