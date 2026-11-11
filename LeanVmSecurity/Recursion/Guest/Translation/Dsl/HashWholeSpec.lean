/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SpongePrefix
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.KeccakFacts

/-! Whole-word source hashes retain literal zeros beyond the byte count and every actual padding cell. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.HashWholeSpec
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Source words beyond the exact byte length are the compiler-required literal zeros. -/
def message (total n : Fin 9) (actual : Fin 13 → E) (i : Fin total.val) : E :=
  if i.val < n.val then actual ⟨i.val, by have := total.isLt; omega⟩ else 0

/-- Every fixed cell outside the source prefix retains its exact padding bits. -/
def fixed (n : Fin 9) (i : Fin 13) : E :=
  ofK ((if i.val = n.val then K.ofBits 1 else 0) +
    (if i.val = 8 then K.ofBits 0x8000000000000000 else 0))

/-- Retained input words and all fixed padding cells identify the complete original precompile block. -/
theorem inputs_eq (n : Fin 9) (actual : Fin 13 → E)
    (padding : ∀ i : Fin 13, n.val ≤ i.val → actual i = fixed n i) :
    PaddedWords.inputs n (fun i => actual ⟨i.val, by have := n.isLt; omega⟩) = actual := by
  funext i
  by_cases first : i.val < n.val
  · simp only [PaddedWords.inputs, first, ↓reduceDIte]
  · simpa only [PaddedWords.inputs, first, ↓reduceDIte, fixed] using (padding i (by omega)).symm

/-- Taking the byte-selected source prefix preserves all original words in their original order. -/
theorem take_message (total n : Fin 9) (bound : n.val ≤ total.val) (actual : Fin 13 → E) :
    (List.ofFn (message total n actual)).take n.val =
      List.ofFn (fun i : Fin n.val => actual ⟨i.val, by have := n.isLt; omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    omega
  · intro i left right
    simp only [List.length_ofFn] at right
    simp only [List.getElem_take, List.getElem_ofFn, message, right, ↓reduceIte]

/-- Ordinary source byte hashing agrees with the actual padded precompile, including zero-length messages. -/
theorem sponge_eq (total n : Fin 9) (bound : n.val ≤ total.val) (actual : Fin 13 → E)
    (padding : ∀ i : Fin 13, n.val ≤ i.val → actual i = fixed n i) :
    sponge (List.ofFn (message total n actual)) (some (16 * n.val)) (fun _ => 0) =
      stateToCells false (keccakState (cellsToState false actual)) := by
  rw [SpongePrefix.take, take_message total n bound actual, PaddedWords.sponge_eq, inputs_eq n actual padding]

/-- Canonical source words follow from actual precompile inputs and the proved literal-zero suffix. -/
theorem canonical (total n : Fin 9) (actual : Fin 13 → E)
    (valid : ∀ i, IsCanonical128 (actual i)) :
    ∀ cell ∈ List.ofFn (message total n actual), IsCanonical128 cell := by
  intro cell member
  obtain ⟨i, bound, same⟩ := List.mem_iff_getElem.mp member
  rw [List.getElem_ofFn] at same
  subst cell
  unfold message
  split
  · exact valid _
  · decide

end LeanVmSecurity.Recursion.Translation.Dsl.HashWholeSpec
