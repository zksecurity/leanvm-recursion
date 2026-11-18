/-
  Recursion.Split.Listing

  The listed hash of a consistent split log: its Keccak-256 evaluations are Keccak-256 over the
  transcript's permutation.
-/

import Recursion.Split.Referee
import LeanVM.Protocol.Rpm.Paths
import Common.Transfer

/-!
# The listing is Keccak-256 over `V ∘ U`

The whole-edge transcript of a log consistent with the tables (`projectLog`) is consistent with the
transcript's permutation `V ∘ U` (`projectLog_consistent`). Each of its Keccak-256 evaluations is
therefore the Keccak-256 of its message over `V ∘ U` (`eval_sound`): leanVM's replay on lanes is
`common`'s replay on bytes (`Rpm.transcriptPaths_eq`), whose paths are the sponge's
(`Common.pathsOf_sound`), and Keccak-256 over a permutation is `common`'s sponge over it
(`Rpm.keccak256With_rpm`). So the referee's hash (`dictOf`) at the true IV is the listed hash
(`dictOf_eq_listedTable`).

This file is not a `module`: leanVM's byte replay (`LeanVM.Protocol.Rpm.Paths`) is not.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The whole-edge transcript is consistent -/

/-- A whole-edge transcript consistent with a permutation `P`: every edge is `P`'s. -/
def EdgesOf (P : KeccakState → KeccakState) (TT : PermutationTranscript) : Prop :=
  ∀ e ∈ TT, match e with
    | (.forward x, y) => P x = y
    | (.inverse y, x) => P x = y

theorem edgeSem_consistent {T : Tables} {ℓ : SplitLog} {e : HalfQuery × KeccakState}
    {ed : Common.PermutationQuery KeccakState × KeccakState} (h : edgeSem T ℓ e = some ed) :
    EdgesOf T.perm [ed] := by
  classical
  intro ed' hed'
  rw [List.mem_singleton] at hed'
  subst hed'
  obtain ⟨q, a⟩ := e
  rcases q with ⟨_ | _, x⟩ | ⟨_ | _, y⟩ <;> simp only [edgeSem] at h <;> split at h <;>
    try simp at h
  all_goals (obtain rfl := h; (try split_ifs) <;> simp [Tables.perm])

/-- **The whole-edge transcript of a consistent log is consistent with `V ∘ U`.** -/
theorem projectLog_consistent {T : Tables} {ℓ : SplitLog} (hc : Consistent T ℓ) :
    EdgesOf T.perm (projectLog ℓ) := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [EdgesOf, projectLog, ProjState.init]
  | append_singleton ℓ e ih =>
    rw [projectLog_append]
    intro ed hed
    rcases List.mem_append.mp hed with hed | hed
    · exact ih hc.of_append_left ed hed
    · rw [← dstates_proj 0 [], edge_dstates hc] at hed
      rcases h : edgeSem T ℓ e with _ | ed'
      · rw [h] at hed; simp at hed
      · rw [h] at hed
        simp only [Option.toList_some, List.mem_singleton] at hed
        subst hed
        exact edgeSem_consistent h ed (List.mem_singleton_self _)

/-! ## The evaluations are true hashes -/

/-- The permutation on byte states. -/
def bytePerm (P : KeccakState → KeccakState) : Common.KState → Common.KState :=
  fun x ↦ KState.toRpm (P (KState.ofRpm x))

theorem lanePerm_bytePerm (P : KeccakState → KeccakState) :
    lanePerm (m := Id) (fun x ↦ pure (bytePerm P x)) = fun s ↦ pure (P s) := by
  funext s
  show KState.ofRpm (KState.toRpm (P (KState.ofRpm (KState.toRpm s)))) = P s
  rw [ofRpm_toRpm, ofRpm_toRpm]

/-- **Every evaluation of a consistent whole-edge transcript is Keccak-256 over the
permutation.** -/
theorem eval_sound {P : KeccakState → KeccakState} {TT : PermutationTranscript}
    (h : EdgesOf P TT) {m : Bytes} {d : Digest} (hmd : (m, d) ∈ keccakEvaluationsOfTranscript TT) :
    Id.run (keccak256With (fun s ↦ pure (P s)) m) = d := by
  rw [transcriptPaths_eq, List.mem_map] at hmd
  obtain ⟨⟨m', dB⟩, hp, he⟩ := hmd
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hcons : Common.Consistent (bytePerm P)
      (TT.map fun e ↦ (permQueryToRpm e.1, KState.toRpm e.2)) := by
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨⟨q, a⟩, hq, rfl⟩ := he
    have := h _ hq
    rcases q with x | y <;> simp only [permQueryToRpm] at this ⊢ <;>
      simp [bytePerm, ofRpm_toRpm, this]
  have hs := Common.pathsOf_sound Common.keccakPadding Common.KState.zero (bytePerm P) _ hcons hp
  rw [← lanePerm_bytePerm P, keccak256With_rpm]
  show Digest.ofRpm (Common.keccak256With (m := Id) (fun x ↦ pure (bytePerm P x)) m') = _
  rw [Common.keccak256With, hs]

/-! ## The referee's hash is the listed hash -/

/-- **The referee's hash at the true IV is the listed hash.** -/
theorem dictOf_eq_listedTable {T : Tables} {ℓA : SplitLog} (hc : Consistent T ℓA)
    (prog : LeanIsaProgram) :
    dictOf (ivInput prog) (Id.run (keccak256With (fun s ↦ pure (T.perm s)) (ivInput prog))) ℓA =
      listedTable prog (splitHash T) (splitListed ℓA) := by
  funext x
  simp only [dictOf, listedTable, listedAnswers, splitListed, splitHash, List.mem_cons]
  by_cases hx : x = ivInput prog
  · subst hx; simp
  · simp only [hx, ↓reduceIte, false_or]
    rcases hl : lookupEvaluation (keccakEvaluationsOfTranscript (projectLog ℓA)) x with _ | d
    · simp only [lookupEvaluation, Option.map_eq_none_iff, List.find?_eq_none] at hl
      have : x ∉ (keccakEvaluationsOfTranscript (projectLog ℓA)).map (·.1) := by
        simp only [List.mem_map, not_exists, not_and]
        intro p hp hpx
        exact hl p hp (by simp [hpx])
      simp [this]
    · simp only [lookupEvaluation, Option.map_eq_some_iff] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      have hpx : p.1 = x := by simpa using List.find?_some hp
      have hmem := List.mem_of_find?_eq_some hp
      have : x ∈ (keccakEvaluationsOfTranscript (projectLog ℓA)).map (·.1) :=
        List.mem_map.mpr ⟨p, hmem, hpx⟩
      simp only [this, ↓reduceIte, Option.some.injEq]
      have := eval_sound (projectLog_consistent hc) (m := p.1) (d := p.2) (by simpa using hmem)
      rw [← hpx, this]

end Recursion.Split
