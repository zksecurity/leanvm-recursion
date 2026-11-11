/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.WitnessCertificate
public import LeanVmSecurity.Compose.WitnessOrder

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

/-- Revealing more columns preserves query availability and every sampled column value. -/
theorem queriesKnown_extend {F : Type} [Zero F] {lanes columns queries : ℕ}
    (small large : Whir.MaskedWord F lanes columns) (ordered : Whir.MaskLE small large)
    (positions : Fin queries → Fin columns) (known : Whir.queriesKnown small positions = true) :
    Whir.queriesKnown large positions = true ∧
      ∀ query, Whir.zeroFill small (positions query) = Whir.zeroFill large (positions query) := by
  have sampled := (Whir.queriesKnown_iff small positions).mp known
  have equal (query : Fin queries) : small (positions query) = large (positions query) := by
    obtain ⟨column, present⟩ := Option.isSome_iff_exists.mp (sampled query)
    exact present.trans (ordered _ _ present).symm
  constructor
  · apply (Whir.queriesKnown_iff large positions).mpr
    intro query
    rw [← equal query]
    exact sampled query
  · intro query
    simp only [Whir.zeroFill, equal query]

/-- Active boundary queries carry identical equations after consistent mask extension. -/
theorem nextClaims_mask_eq {F G : Type} [Semiring F] [CommRing G] {tail queries : ℕ}
    (encoding : Whir.Encoding F tail) (embedding : F →+* G) (residual : Whir.Claim G tail)
    (point : Fin tail → G) (answer : G) (positions : Fin queries → encoding.Columns)
    (small large : Whir.MaskedWord G 0 (2 ^ (tail + encoding.rate)))
    (ordered : Whir.MaskLE small large) (known : Whir.queriesKnown small positions = true) :
    Whir.nextClaims encoding embedding residual point answer positions
      (fun column => Whir.zeroFill small column Fin.elim0) =
    Whir.nextClaims encoding embedding residual point answer positions
      (fun column => Whir.zeroFill large column Fin.elim0) := by
  have equal := (queriesKnown_extend small large ordered positions known).2
  simp only [Whir.nextClaims]
  congr 2
  apply congrArg List.ofFn
  funext query
  rw [equal query]

/-- Scalar extension preserves the known-column order used by the initial WHIR round. -/
theorem mapMasked_mono {F G : Type} {lanes columns : ℕ}
    (map : F → G) (small large : Whir.MaskedWord F lanes columns)
    (ordered : Whir.MaskLE small large) :
    Whir.MaskLE (Whir.mapMasked map small) (Whir.mapMasked map large) := by
  intro index column known
  obtain ⟨payload, present, equal⟩ := Option.map_eq_some_iff.mp known
  simp only [Whir.mapMasked, ordered index payload present, Option.map_some, equal]

end LeanVmSecurity.Compiled
