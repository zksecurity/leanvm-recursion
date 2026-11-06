/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Semantics.Executable
public import Std.Data.HashMap.Lemmas
/-! Shared bounded address dictionaries and their exact reference-semantics refinement. -/

@[expose] public section
namespace LeanVmSecurity.Semantics
open LeanVmSecurity.Field

/-- A field address's exact polynomial-basis key. -/
def addressKey (a : K) : Nat := a.toBitVec.toNat

/-- Polynomial-basis keys distinguish field addresses. -/
theorem addressKey_injective : Function.Injective addressKey := by
  intro a b equal
  apply BF64.toBitVec_injective
  exact BitVec.eq_of_toNat_eq equal

/-- The complete bounded address dictionary, built once for an image or program. -/
def addressTable (κ : ℕ) : Std.HashMap Nat (Fin (2 ^ κ)) :=
  Std.HashMap.ofList ((List.finRange (2 ^ κ)).map fun i : Fin (2 ^ κ) => (addressKey (gpow i), i))

/-- Distinct bounded generator powers have distinct dictionary keys. -/
theorem addressKey_gpow_injective {κ : ℕ} (hκ : κ < 64) :
    Function.Injective (fun i : Fin (2 ^ κ) => addressKey (gpow i)) := by
  intro i j equal
  have same := addressKey_injective equal
  have left : gLog? κ (gpow i) = some i := (gLog?_spec hκ).mpr rfl
  have right : gLog? κ (gpow j) = some j := (gLog?_spec hκ).mpr rfl
  rw [same, right] at left
  exact (Option.some.inj left).symm

/-- A bounded address is present with its exact numeric index. -/
theorem addressTable_gpow {κ : ℕ} (hκ : κ < 64) (i : Fin (2 ^ κ)) :
    (addressTable κ)[addressKey (gpow i)]? = some i := by
  apply Std.HashMap.getElem?_ofList_of_mem (k := addressKey (gpow i)) (by simp)
  · apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp fun {i j} different => by
      simpa only [beq_eq_false_iff_ne] using fun equal => different (addressKey_gpow_injective hκ equal)
  · exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- Dictionary lookup is exactly the reference bounded address logarithm. -/
theorem addressTable_eq_gLog {κ : ℕ} (hκ : κ < 64) (a : K) :
    (addressTable κ)[addressKey a]? = gLog? κ a := by
  cases hit : gLog? κ a with
  | some i =>
      have equal := (gLog?_spec hκ).mp hit
      rw [equal]
      exact addressTable_gpow hκ i
  | none =>
      apply Std.HashMap.getElem?_ofList_of_contains_eq_false
      rw [List.contains_eq_mem, decide_eq_false_iff_not]
      intro member
      obtain ⟨pair, pairMember, equal⟩ := List.mem_map.mp member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp pairMember
      have same : a = gpow i := (addressKey_injective equal).symm
      have found : gLog? κ a = some i := (gLog?_spec hκ).mpr same
      rw [hit] at found
      cases found
/-- Reuse one complete address dictionary for all reads from a fixed image. -/
@[macro_inline] def readIndexed {κ : ℕ} (image : MemImage κ) : K → Option E :=
  let addresses := addressTable κ
  fun a => (addresses[addressKey a]?).map image

/-- Shared dictionary reads agree with reference reads at every address. -/
theorem readIndexed_eq_read {κ : ℕ} (hκ : κ < 64) (image : MemImage κ) :
    readIndexed image = image.read := by
  funext a
  exact congrArg (Option.map image) (addressTable_eq_gLog hκ a)

/-- Build the program and image dictionaries once, then check each ordered transition. -/
@[macro_inline] def stepIndexed {κ : ℕ} (prog : Program) (image : MemImage κ) : Regs K → Option (Regs K) :=
  let read := readIndexed image
  let code := addressTable prog.logSize
  fun r => (code[addressKey r.pc]?).map prog.code >>= executeWith read r

/-- The shared transition checker is exactly the fixed-image reference step. -/
theorem stepIndexed_eq_step {κ : ℕ} (hκ : κ < 64) (prog : Program) (image : MemImage κ) :
    stepIndexed prog image = step prog image := by
  funext r
  simp only [stepIndexed, readIndexed_eq_read hκ, addressTable_eq_gLog
    (show prog.logSize < 64 from lt_of_le_of_lt prog.logSize_le (by decide)),
    step, Program.fetch, execute]
end LeanVmSecurity.Semantics
