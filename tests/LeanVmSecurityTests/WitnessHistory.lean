/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WitnessMaskOrder
public import Mathlib.Data.ZMod.Basic

/-! An earlier hidden query changes a later residual even when the final query is known. -/

@[expose] public section
namespace LeanVmSecurityTests.WitnessHistory

/-- A masked scalar source with one column. -/
abbrev Word := Whir.MaskedWord (ZMod 2) 0 1

/-- Hide the earlier sampled column. -/
def hidden : Word := fun _ => none

/-- Reveal the same earlier column with scalar value one. -/
def revealed : Word := fun _ => some (fun _ => 1)

/-- Revealing the earlier column respects the ordinary authenticated mask order. -/
theorem hidden_le_revealed : Whir.MaskLE hidden revealed := by
  intro index column known
  cases known

/-- A final public residual can depend on a previously zero-filled query value. -/
def laterPrefix (earlier : Word) : Whir.PlaintextPrefix (ZMod 2) 0 1 1 where
  publicData := ⟨(fun _ => 0), [⟨(fun _ => 0), Whir.zeroFill earlier 0 Fin.elim0⟩],
    (fun _ _ => 0), (fun _ => 0)⟩
  word := revealed

/-- The final sampled column is known in both histories. -/
theorem both_final_queries_known : (laterPrefix hidden).known = true ∧
    (laterPrefix revealed).known = true := by decide

/-- Zero filling an earlier hidden query creates a final-batch root at zero. -/
theorem hidden_history_root : Whir.checkPrefixBadFinalBatch (laterPrefix hidden) 0 = true := by decide

/-- Revealing that earlier query changes the residual and removes this root. -/
theorem revealed_history_not_root : Whir.checkPrefixBadFinalBatch (laterPrefix revealed) 0 = false := by decide

/-- Final-word inclusion does not alone imply preservation of a bad event with mask-derived residuals. -/
theorem final_word_order_insufficient :
    Whir.MaskLE (laterPrefix hidden).word (laterPrefix revealed).word ∧
    Whir.PrefixBadFinalBatch (laterPrefix hidden) 0 ∧
    ¬ Whir.PrefixBadFinalBatch (laterPrefix revealed) 0 := by
  refine ⟨fun _ _ known => known, (Whir.checkPrefixBadFinalBatch_iff _ _).mp hidden_history_root, ?_⟩
  intro bad
  have impossible := (Whir.checkPrefixBadFinalBatch_iff _ _).mpr bad
  rw [revealed_history_not_root] at impossible
  cases impossible

/-- The final-batch schema rejects the inactive history that introduced a zero-filled residual. -/
theorem inactive_history_rejected :
    (Whir.finalBatchSchema (E := ZMod 2) 0 1 1).check (⟨laterPrefix hidden, rfl⟩, false) 0 = false := rfl

/-- A live final-batch input retains the ordinary guarded fixed-prefix predicate. -/
theorem active_history_check :
    (Whir.finalBatchSchema (E := ZMod 2) 0 1 1).check (⟨laterPrefix revealed, rfl⟩, true) 0 = false :=
  revealed_history_not_root

end LeanVmSecurityTests.WitnessHistory
