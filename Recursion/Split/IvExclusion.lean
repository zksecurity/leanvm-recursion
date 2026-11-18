/-
  Recursion.Split.IvExclusion

  No record of a group that can leave a statement's doom is at a block input of the program's
  IV.
-/

import Recursion.Split.Stable
import Recursion.Split.Fuel

/-!
# The IV's calls charge no trial

The referee hashes the program's IV input over `V ∘ U` before it seeds the transcript. Its calls
are the IV's block inputs `x c` (`absorbCalls`), a chain from the zero state. Off the flags no
record of term at least one (for the test of every statement, `anyTest`) is at one of them
(`ivCall_term_zero`):

* the decoder reads a block input only through the chain: the first block has zero capacity, so
  no permutation entry sets its decoding; each later block continues the capacity of the previous
  block's output only (`ivCall_desc`). So any decoding of the chain descends from the first block
  read as a seed, and its histories extend that statement's root;
* a record of term at least one has a history past the root of a statement of the program, so the
  first block is the seed input of that statement. Its first four lanes are then the program's IV,
  the output of the chain's last block; but they are a pointer at the issue of the first block,
  which comes before the last block's answer, and the flags compare them.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Histories only grow in the decoder -/

theorem settle_prefix : ∀ {h : List Ev} {p : VerifierProgram Bool} {h' : List Ev}
    {p' : VerifierProgram Bool}, settle h p = some (h', p') → h <+: h'
  | h, .query i ps k, h', p', hs => by
    simp only [settle] at hs
    split at hs
    · exact (List.prefix_append _ _).trans (settle_prefix hs)
    · cases hs
  | h, .ret _, _, _, hs | h, .fail, _, _, hs | h, .read _, _, _, hs | h, .sample _, _, _, hs
  | h, .grind _ _, _, _, hs | h, .commit _ _ _, _, _, hs => by
    simp only [settle, Option.some.injEq, Prod.mk.injEq] at hs
    rw [← hs.1]

theorem consume_prefix {W : Digest → ℕ → ℕ → Word} :
    ∀ (ps : List (E × ℕ)) (h : List Ev) (pos : Pos),
      (∀ h' pos', consume W h pos ps = .done h' pos' → h <+: h') ∧
        ∀ h' b k n, consume W h pos ps = .grd h' b k n → h <+: h'
  | [], h, pos => ⟨fun h' pos' hc ↦ (by simp [consume] at hc; rw [hc.1]),
      fun _ _ _ _ hc ↦ (by simp [consume] at hc)⟩
  | (x, tag) :: rest, h, .node p => by
    simp only [consume]
    split
    · rename_i h1 k hs
      split
      · obtain ⟨h1', h2'⟩ := consume_prefix rest (h1 ++ [Ev.read x]) (.node (k x))
        exact ⟨fun h' pos' hc ↦ ((settle_prefix hs).trans (List.prefix_append _ _)).trans
          (h1' h' pos' hc), fun h' b k n hc ↦ ((settle_prefix hs).trans
          (List.prefix_append _ _)).trans (h2' h' b k n hc)⟩
      · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
    · rename_i h1 ht w k hs
      split
      · obtain ⟨h1', h2'⟩ := consume_prefix rest h1 (.half ht w k x)
        exact ⟨fun h' pos' hc ↦ (settle_prefix hs).trans (h1' h' pos' hc),
          fun h' b k n hc ↦ (settle_prefix hs).trans (h2' h' b k n hc)⟩
      · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
    · rename_i h1 b k hs
      split
      · refine ⟨fun _ _ hc ↦ (by cases hc), fun h' b' k' n hc ↦ ?_⟩
        simp only [Cons.grd.injEq] at hc
        rw [← hc.1]; exact settle_prefix hs
      · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
    · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
  | (x, tag) :: rest, h, .half ht w k x₀ => by
    simp only [consume]
    split
    · split
      · rename_i r _
        obtain ⟨h1', h2'⟩ := consume_prefix rest (h ++ [Ev.commit ht w (W r ht w)]) (.node k)
        exact ⟨fun h' pos' hc ↦ (List.prefix_append _ _).trans (h1' h' pos' hc),
          fun h' b k n hc ↦ (List.prefix_append _ _).trans (h2' h' b k n hc)⟩
      · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩
    · exact ⟨fun _ _ hc ↦ (by cases hc), fun _ _ _ _ hc ↦ (by cases hc)⟩

/-- The history of a shape, if it has one. -/
def shapeHist : Compile.Rom.Shape → Option (List Ev)
  | .none => none
  | .st h _ _ => some h
  | .sq h _ => some h

/-- **What the decoder reads from a decoding extends its history**: the record and the decoding
of the output. -/
theorem decodeAt_prefix {W : Digest → ℕ → ℕ → Word} {h₀ : List Ev} {pos₀ : Pos}
    {ps : List (E × ℕ)} :
    (∀ h, shapeHist (decodeAt (consume W h₀ pos₀ ps) ps).1 = some h → h₀ <+: h) ∧
      ∀ u inf, (decodeAt (consume W h₀ pos₀ ps) ps).2 u = some inf → h₀ <+: inf.1 := by
  obtain ⟨hd, hg⟩ := consume_prefix (W := W) ps h₀ pos₀
  generalize hc : consume W h₀ pos₀ ps = cs
  rcases cs with ⟨h₁, pos₁⟩ | ⟨h₁, b, k, n⟩ | _
  · have h01 := hd h₁ pos₁ hc
    rcases pos₁ with p | ⟨ht, w, k, x₀⟩
    · simp only [decodeAt]
      rcases hs : settle h₁ p with _ | ⟨h2, q⟩
      · simp [shapeHist]
      · have h12 := settle_prefix hs
        have hforced : ∀ q' : VerifierProgram Bool,
            (∀ h, shapeHist (forced h2 q' ps).1 = some h → h₀ <+: h) ∧
              ∀ u inf, (forced h2 q' ps).2 u = some inf → h₀ <+: inf.1 := by
          intro q'
          unfold forced
          split
          · exact ⟨fun h he ↦ by simp [shapeHist] at he,
              fun u inf hi ↦ by simp only [Option.some.injEq] at hi; rw [← hi]; exact h01.trans h12⟩
          · exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
        cases q with
        | sample k2 =>
          refine ⟨fun h he ↦ ?_, fun u inf hi ↦ ?_⟩
          · by_cases hps : ps = []
            · simp [hps, shapeHist] at he
            · simp only [hps, ↓reduceIte, shapeHist, Option.some.injEq] at he
              rw [← he]; exact h01
          · simp only [Option.some.injEq] at hi; rw [← hi]
            exact (h01.trans h12).trans (List.prefix_append _ _)
        | read k2 => exact hforced _
        | commit ht w k2 => exact hforced _
        | grind b k2 => exact hforced _
        | ret a => exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
        | fail => exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
        | query i ps' k2 =>
          exact ⟨fun h he ↦ by simp [shapeHist] at he, fun u inf hi ↦ by simp at hi⟩
    · simp only [decodeAt]
      refine ⟨fun h he ↦ by split at he <;> simp [shapeHist] at he, fun u inf hi ↦ ?_⟩
      split at hi
      · simp only [Option.some.injEq] at hi; rw [← hi]; exact h01
      · simp at hi
  · have h01 := hg h₁ b k n hc
    simp only [decodeAt, shapeHist, Option.some.injEq]
    exact ⟨fun h he ↦ by rw [← he]; exact h01.trans (List.prefix_append _ _),
      fun u inf hi ↦ by rw [← hi]; exact h01.trans (List.prefix_append _ _)⟩
  · simp [decodeAt, shapeHist]

end Recursion.Split
