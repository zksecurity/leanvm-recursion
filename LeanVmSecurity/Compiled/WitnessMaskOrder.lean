/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WitnessCertificate

/-! Revealing-order facts for production leaf decoding and initial candidate lists. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field

/-- Raw masks are ordered by retaining every revealed payload exactly. -/
def LeafMaskLE (small large : ℕ → Option (List K)) : Prop :=
  ∀ index payload, small index = some payload → large index = some payload

/-- Mapping each known raw payload preserves its revealing order. -/
theorem leafMask_map_mono {α : Type} (small large : ℕ → Option (List K))
    (ordered : LeafMaskLE small large) (decode : List K → α) (index : ℕ) (value : α)
    (known : (small index).map decode = some value) : (large index).map decode = some value := by
  obtain ⟨payload, present, equal⟩ := Option.map_eq_some_iff.mp known
  rw [ordered index payload present, Option.map_some, equal]

/-- Production's reversed base-field leaf layout preserves every known column. -/
theorem baseLayout_mask_mono {n : ℕ} (schedule : Whir.Schedule K n) (liveRows : ℕ)
    (small large : ℕ → Option (List K)) (ordered : LeafMaskLE small large) :
    (match schedule with
      | .last _ _ _ _ => Whir.MaskLE ((baseLayout schedule liveRows).decode small)
          ((baseLayout schedule liveRows).decode large)
      | .more _ _ _ _ => Whir.MaskLE ((baseLayout schedule liveRows).decode small)
          ((baseLayout schedule liveRows).decode large)) := by
  cases schedule <;> exact fun index value known => leafMask_map_mono small large ordered _ index.val value known

/-- Production's three-limb extension layout preserves every known column. -/
theorem extensionLayout_mask_mono {n : ℕ} (schedule : Whir.Schedule K n)
    (small large : ℕ → Option (List K)) (ordered : LeafMaskLE small large) :
    (match schedule with
      | .last _ _ _ _ => Whir.MaskLE ((extensionLayout schedule).decode small)
          ((extensionLayout schedule).decode large)
      | .more _ _ _ _ => Whir.MaskLE ((extensionLayout schedule).decode small)
          ((extensionLayout schedule).decode large)) := by
  cases schedule <;> exact fun index value known => leafMask_map_mono small large ordered _ index.val value known

/-- Correct initial decoding cannot lose a candidate when consistent columns are revealed. -/
theorem initialCandidates_mono {n : ℕ} (schedule : Whir.Schedule K n)
    (security : Whir.SecurityParameters schedule) (decoder : Whir.InitialDecoder schedule)
    (correct : Whir.InitialDecoder.Correct decoder security)
    (small large : Whir.oracleMessage K schedule)
    (ordered : match schedule with
      | .last _ _ _ _ => Whir.MaskLE small large
      | .more _ _ _ _ => Whir.MaskLE small large) :
    ∀ candidate ∈ initialCandidates schedule decoder small,
      candidate ∈ initialCandidates schedule decoder large := by
  cases schedule <;> intro candidate member
  all_goals exact (correct.mem_iff large candidate).mpr (((correct.mem_iff small candidate).mp member).mono ordered)

end LeanVmSecurity.Compiled
