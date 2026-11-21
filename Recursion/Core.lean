/-
  Recursion.Core

  The single-proof core at the deployed Keccak: acceptance without extraction from the
  adversary's list is an unlisted input, a collision, or an escape from doom over incomplete or
  complete words.
-/

module

public import RecursionStatement.Events
public import Statement.LeanVm
public import Recursion.Escape
public import Recursion.ListExtraction
public import Recursion.Total

/-!
# The single-proof core

`singleProofCoreWith`, at any hash answers `hash` and permutation answers `perm`. Let the run
with them accept and the extractor fail on the list `L`. Write `Hl` for the answers the list
explains (`listedTable`).

1. Unless `Unlisted`, the run accepts with `Hl`.
2. Unless `Collision`, `Hl` is injective.
3. The root's accepted openings under `Hl` are listed: they climb through answered inputs, which
   are listed or the IV input, and the IV input, of `9 + 8n` bytes, is no leaf (`8w` bytes) and
   no node (`64` bytes) (`rootListed_listedTable`). So extraction from the list
   (`extract_of_extracted_listed`) gives the extractor's failure as the proof's extractor's,
   `¬ Extracted`, on the cache of `Hl` and `perm`.
4. leanVM's `doomed_of_not_extracted` then gives a doomed boundary on the listed history, and
   escape from doom (`escape_of_doomedRun`) a group that leaves doom; its boundary's committed
   words are complete or not.

`singleProofCore` is the core at the deployed Keccak: leanVM's verifier accepts with Keccak-256's
and Keccak-f[1600]'s answers (`verify_keccak`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

/- The enumerations of `Digest` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The inputs of an accepted opening -/

/-- The inputs of a climb through answers are answered and of `64` bytes. -/
theorem climbInputs_answered {H : Bytes → Option Digest} :
    ∀ (n : Digest) (q : ℕ) (path : List Digest) (r : Digest),
      climbWithHash (m := Option) H n q path = some r →
        ∀ x ∈ climbInputs H n q path, H x ≠ none ∧ x.length = 64
  | _, _, [], _, _, x, hx => by simp [climbInputs] at hx
  | n, q, s :: ss, r, h, x, hx => by
    rw [climb_cons, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, hc⟩ := h
    simp only [climbInputs, hp, List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine ⟨by simp [hp], ?_⟩
      unfold nodeInput
      split <;> simp [digestBytes_length]
    · exact climbInputs_answered p (q / 2) ss r hc x hx

/-- The inputs of an accepted opening are answered, and their lengths are multiples of
eight. -/
theorem openingInputs_answered {H : Bytes → Option Digest} {r : Digest} {ht w q : ℕ}
    {o : Opening} (h : openOneWithHash (m := Option) H r ht w q o = some true) :
    ∀ x ∈ openingInputs H q o, H x ≠ none ∧ x.length % 8 = 0 := by
  rw [openOne_eq_some_true_iff] at h
  obtain ⟨-, -, ld, hld, hc⟩ := h
  intro x hx
  simp only [openingInputs, hld, List.mem_cons] at hx
  rcases hx with rfl | hx
  · refine ⟨by simp [hld], ?_⟩
    rw [Extraction.MerkleProofs.length_flatMap_kBytes]
    omega
  · obtain ⟨h1, h2⟩ := climbInputs_answered ld q o.path r hc x hx
    exact ⟨h1, by omega⟩

/-- The IV input has `9 + 8n` bytes. -/
theorem ivInput_length_mod (prog : LeanIsaProgram) : (ivInput prog).length % 8 = 1 := by
  have h9 : versionTag.length = 9 := by
    simp [versionTag]
    decide +kernel
  rw [ivInput, List.length_append, h9, Extraction.MerkleProofs.length_flatMap_kBytes]
  omega

/-- **The listed run's openings are listed**: an opening accepted through the answers the list
explains climbs through listed inputs only. -/
theorem rootListed_listedTable (prog : LeanIsaProgram) (hash : Bytes → Option Digest)
    (L : List Bytes) (root : Digest) (ht w : ℕ) :
    RootListed (listedTable prog hash L) L root ht w := by
  intro q o h x hx
  obtain ⟨hans, hlen⟩ := openingInputs_answered h x hx
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hans
  rcases List.mem_cons.mp (listedAnswers_eq_some.mp hd).1 with rfl | hL
  · have := ivInput_length_mod prog
    omega
  · exact hL

/-- The answers the list explains, read at the list, are the hash's at the list. -/
theorem listedAnswers_listedTable (prog : LeanIsaProgram) (hash : Bytes → Option Digest)
    (L : List Bytes) : listedAnswers (listedTable prog hash L) L = listedAnswers hash L := by
  funext x
  simp only [listedAnswers, listedTable]
  split_ifs <;> simp_all

/-- Answers the list explains that are not injective are a collision among the listed inputs. -/
theorem collision_of_not_answersInj {prog : LeanIsaProgram} {hash : Bytes → Option Digest}
    {L : List Bytes} (h : ¬ AnswersInj (listedTable prog hash L)) : Collision prog hash L := by
  simp only [AnswersInj, not_forall] at h
  obtain ⟨x, y, v, hx, hy, hne⟩ := h
  obtain ⟨hxL, hx⟩ := listedAnswers_eq_some.mp hx
  obtain ⟨hyL, hy⟩ := listedAnswers_eq_some.mp hy
  exact ⟨x, hxL, y, hyL, hne, v, hx, hy⟩

/-! ## The core -/

/-- **The single-proof core at any answers**: for hash answers `hash` (the IV among them, at the IV
input) and permutation answers `perm`, an accepted run from which leanVM's extractor on the answers
at the listed inputs returns no valid execution has an unlisted input, a collision among the listed
inputs, or an escape from doom over incomplete or complete words. -/
theorem singleProofCoreWith (prog : LeanIsaProgram) (input : PublicInput)
    (hash : Bytes → Option Digest) (perm : KeccakState → Option KeccakState) (π : Proof)
    (L : List Bytes) (hfull : Accepted (seededLeanVm prog input) hash perm π)
    (hext : ¬ ∃ t, Extraction.extract prog input (bytecodeWords prog)
      (listedAnswers hash L) L π = some t ∧ ValidExecution prog input t) :
    Unlisted (seededLeanVm prog input) hash perm L π ∨ Collision prog hash L ∨
      IncompleteQueryEscape (seededLeanVm prog input) hash perm L π ∨ WitnessEscape (seededLeanVm prog input) hash perm L π := by
  by_cases hU : Rom.verify (listedTable prog hash L) perm (seedOf prog input)
      (programOf prog input) π = some true
  swap
  · exact Or.inl ⟨hfull, hU⟩
  by_cases hinj : AnswersInj (listedTable prog hash L)
  swap
  · exact Or.inr (Or.inl (collision_of_not_answersInj hinj))
  let c : KeccakCalls.QueryCache := ⟨fun t ↦ Sum.casesOn
    (motive := fun t ↦ Option (KeccakCalls.Range t)) t
    (fun x ↦ listedTable prog hash L x) (fun s ↦ perm s)⟩
  have hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true := hU
  have hne : ¬ Extracted prog input c π := by
    intro hx
    obtain ⟨t, ht, hvalid⟩ := extract_of_extracted_listed (keys := L) hv
      (fun x y v h1 h2 ↦ hinj x y v (listedAnswers_le _ _ h1) (listedAnswers_le _ _ h2))
      (fun _ _ _ root ht w _ _ ↦ rootListed_listedTable prog hash L root ht w) hx
    exact hext ⟨t, by rwa [listedAnswers_listedTable] at ht, hvalid⟩
  obtain ⟨h₀, hp, hb, hD⟩ := doomed_of_not_extracted prog input hv hne
  obtain ⟨h, h_e, -, hpe, hbh, hg, hDh, hDe⟩ := escape_of_doomedRun _ hinj hv hp hb hD
  by_cases hc : OpensColumns h h_e → CompleteAt (seededLeanVm prog input) hash perm L π h
  · exact Or.inr (Or.inr (Or.inr ⟨hfull, h, h_e, ⟨hpe, hbh, hg, hDh, hDe⟩, hc⟩))
  · rw [Classical.not_imp] at hc
    exact Or.inr (Or.inr (Or.inl ⟨hfull, h, h_e, ⟨hpe, hbh, hg, hDh, hDe⟩, hc⟩))

/-- **The single-proof core at the deployed Keccak.** -/
theorem singleProofCore (prog : LeanIsaProgram) (input : PublicInput) (π : Proof) (L : List Bytes)
    (hacc : Id.run (LeanVM.leanVmVerifier keccakF1600 prog input π) = true)
    (hext : ¬ ∃ t, Extraction.extract prog input (bytecodeWords prog)
      (listedAnswers keccakAnswers L) L π = some t ∧ ValidExecution prog input t) :
    Unlisted (seededLeanVm prog input) keccakAnswers keccakPermAnswers L π ∨
      Collision prog keccakAnswers L ∨
      IncompleteQueryEscape (seededLeanVm prog input) keccakAnswers keccakPermAnswers L π ∨
      WitnessEscape (seededLeanVm prog input) keccakAnswers keccakPermAnswers L π :=
  singleProofCoreWith prog input keccakAnswers keccakPermAnswers π L (verify_keccak hacc) hext

end
end Recursion
