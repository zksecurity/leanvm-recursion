/-
  Recursion.Seg.Test

  leanVM's doom at the two halves as a group test, given the bound on its groups.
-/

module

public import RecursionStatement.Seg.Test
public import Recursion.Seg.Reads
public import Recursion.Doom

/-!
# leanVM's doom at the two halves as a group test

`splitTest prog input hs`: the group test of `RecursionStatement/Split.lean` with doom
`splitDoom prog input`, keys `splitKeys prog`, at most `2^37` of them (`splitKeys_card_le`), read
along every group (`splitDoom_reads`), and sparse by `hs : SplitDoomSparse prog input`.
`splitDoom_iff`: at a pair whose halves are Keccak's segments, it is leanVM's doom on reachable
histories.
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom Recursion.Split
open scoped ENNReal

@[expose] public section

variable (prog : LeanIsaProgram) (input : PublicInput)

theorem splitKeys_card_le (h : List Ev) : (splitKeys prog h).card ≤ 2 ^ 37 :=
  Finset.card_image_le.trans (segmentKeys_card_le prog h)

/-- The pair answers the half query of a key with the segment function at it. -/
theorem ans_segmentQuery (T : PermutationPair) (k : Fin 2 × KeccakState) :
    T.ans (segmentQuery k) = pairSegments T k.1 k.2 := by
  obtain ⟨m, z⟩ := k
  fin_cases m <;> rfl

/-- **Along the group from `h`, leanVM's doom at the two halves reads the pair only at the half
queries of `h`.** -/
theorem splitDoom_reads {h : List Ev} (T T' : PermutationPair)
    (hT : ∀ q ∈ splitKeys prog h, T.ans q = T'.ans q) {h' : List Ev} (hp : h <+: h')
    (hn : NoBnd h h') : (splitDoom prog input T h' ↔ splitDoom prog input T' h') := by
  unfold splitDoom
  rw [doomAt_readsKeys prog input (pairSegments T) (pairSegments T') h h' hp hn fun k hk ↦ by
    rw [← ans_segmentQuery, ← ans_segmentQuery]
    exact hT _ (Finset.mem_image_of_mem _ hk)]

/-- **leanVM's doom at the two halves as a group test**, given the bound on its groups. -/
def splitTest (hs : SplitDoomSparse prog input) :
    GroupTest (programOf prog input) (2 ^ 37) ((2 : ℝ≥0∞)⁻¹ ^ 128) where
  D := splitDoom prog input
  keys := splitKeys prog
  card_keys h _ _ := splitKeys_card_le prog h
  reads _ _ _ T T' hT _ hp hn := splitDoom_reads prog input T T' hT hp hn
  sparse T _ _ hr hb ha hD := hs T hr hb ha hD

/-- **At a pair whose halves are Keccak's segments, leanVM's doom at the two halves is leanVM's
doom** on reachable histories. -/
theorem splitDoom_iff {T : PermutationPair} (hT : pairSegments T = deployedSegments) {h : List Ev}
    (hr : (programOf prog input).Reachable h) :
    splitDoom prog input T h ↔ (LeanVM.Protocol.EndToEnd.Sound.leanVmCert prog input).D h := by
  unfold splitDoom
  rw [hT]
  exact leanVmDoomDecides prog input h hr

end
end Recursion.Seg
