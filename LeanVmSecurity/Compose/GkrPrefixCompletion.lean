/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.GkrEncoding

/-! Executable canonical completions of well-shaped strict GKR prefixes. -/

@[expose] public section
namespace LeanVmSecurity.Compose
open LeanVmSecurity.Keccak.Gkr

/-- Fill the unsupplied suffix of a fixed-width history with zero messages. -/
def completeHistory {F : Type} [Zero F] : List ℕ → List (List F) → List (List F)
  | [], _ => []
  | width :: widths, [] => List.replicate width 0 :: completeHistory widths []
  | _ :: widths, message :: history => message :: completeHistory widths history

/-- Completing a well-shaped prefix realizes every required message width. -/
theorem completeHistory_shape {F : Type} [Zero F] (widths : List ℕ) (history : List (List F))
    (shape : history.map List.length <+: widths) :
    (completeHistory widths history).map List.length = widths := by
  induction widths generalizing history with
  | nil => rfl
  | cons width widths ih =>
      cases history with
      | nil =>
          simpa only [completeHistory, List.map_cons, List.length_replicate] using
            congrArg (List.cons width) (ih [] List.nil_prefix)
      | cons message history =>
          obtain ⟨same, tail⟩ := List.cons_prefix_cons.mp shape
          simp only [completeHistory, List.map_cons, same, ih history tail]

/-- Completion preserves every supplied message in order. -/
theorem prefix_completeHistory {F : Type} [Zero F] (widths : List ℕ) (history : List (List F))
    (shape : history.map List.length <+: widths) : history <+: completeHistory widths history := by
  induction widths generalizing history with
  | nil =>
      have empty : history = [] := List.map_eq_nil_iff.mp (List.prefix_nil.mp shape)
      subst history
      exact List.prefix_refl _
  | cons width widths ih =>
      cases history with
      | nil => exact List.nil_prefix
      | cons message history =>
          exact List.cons_prefix_cons.mpr ⟨rfl, ih history (List.cons_prefix_cons.mp shape).2⟩

/-- The canonical transcript retains every supplied message and fills future wire values with zero. -/
def prefixTranscript {F : Type} [Zero F] (packs : ℕ) (history : List (List F)) : Transcript F packs :=
  decodeTranscript packs (completeHistory (transcriptWidths packs) history)

/-- A well-shaped prefix is authored by its computable canonical transcript. -/
theorem prefix_prefixTranscript {F : Type} [CommRing F] (packs : ℕ) (history : List (List F))
    (shape : history.map List.length <+: transcriptWidths packs) :
    history <+: transcriptMessages (prefixTranscript packs history) := by
  rw [prefixTranscript, encode_decodeTranscript _ (completeHistory_shape _ _ shape)]
  exact prefix_completeHistory _ _ shape

/-- Every typed sumcheck block has the fixed coefficient-and-scalar message widths. -/
theorem roundMessages_widths {F : Type} {n degree : ℕ}
    (polys : Fin n → Sumcheck.CompressedMessage F degree) (point : Fin n → F) :
    (roundMessages polys point).map List.length = roundWidths n degree := by
  simp only [roundMessages, roundWidths, List.map_flatten, List.map_ofFn, Function.comp_def,
    List.map_cons, List.map_nil, List.length_ofFn, List.length_singleton, List.ofFn_const]

/-- Every typed layer has the fixed product, sumcheck and batching message widths. -/
theorem layerMessages_widths {F : Type} {p : ℕ} (t : LayerTranscript F p) :
    (layerMessages t).map List.length = layerWidths p := by
  simp only [layerMessages, layerWidths, List.map_append, List.map_cons, List.map_nil,
    List.length_ofFn, List.length_singleton, roundMessages_widths]

/-- Every typed transcript has its public schedule's fixed message widths. -/
theorem transcriptMessages_widths {F : Type} {p : ℕ} (t : Transcript F p) :
    (transcriptMessages t).map List.length = transcriptWidths p := by
  simp only [transcriptMessages, transcriptWidths, List.map_append, List.map_cons, List.map_nil,
    List.length_singleton, List.length_ofFn, List.map_ofFn, Function.comp_def, List.ofFn_const,
    List.map_flatten, layerMessages_widths, roundMessages_widths, List.flatten_replicate_singleton]

/-- Any accepting or rejecting authored completion certifies the prefix's finite shape check. -/
theorem prefix_shape_of_completion {F : Type} [CommRing F] {packs : ℕ} (history : List (List F))
    (transcript : Transcript F packs) (authored : history <+: transcriptMessages transcript) :
    history.map List.length <+: transcriptWidths packs := by
  simpa only [transcriptMessages_widths] using authored.map List.length

end LeanVmSecurity.Compose
