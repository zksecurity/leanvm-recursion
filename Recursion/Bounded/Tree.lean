/-
  Recursion.Bounded.Tree

  The tree extracted until its nodes are exhausted, against the tree extracted to a depth.
-/

module

public import RecursionStatement.Salted.Event

/-!
# The tree without a depth

* `mem_extractedTree`: a node of the tree extracted to a depth is a node of the tree extracted
  until its nodes are exhausted.
* **`event_at_depth`**: the end statement's event (`RootAcceptedFor`, `WitnessesExtractedFor` not
  held, `AwareFor`) is within the event at a depth (`SaltedRootAccepted`, `ClaimsHeldIn` not held
  by the tree to that depth, `BreaksAwarenessAt` not broken): the tree to a depth is part of the
  tree without a depth.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

variable (G : SaltedGuest)

theorem mem_extractedTree {seed : Digest} {o : TreeOutput} {depth : ℕ} {n : TreeNode}
    (h : n ∈ saltedTree G seed depth o) : n ∈ extractedTree G seed o := ⟨depth, h⟩

/-- **The event without a depth is within the event at a depth.** -/
theorem event_at_depth (salt : Salt) (output : AdversaryOutput) (depth : ℕ)
    (hacc : RootAcceptedFor G salt output) (hnot : ¬ WitnessesExtractedFor G salt output)
    (haware : AwareFor G salt output) :
    SaltedRootAccepted G salt output.toTreeOutput ∧
      ¬ ClaimsHeldIn (seedOfSalt G.program salt) output.toTreeOutput
        (saltedTree G (seedOfSalt G.program salt) depth output.toTreeOutput) ∧
      ¬ BreaksAwarenessAt G salt depth output.toTreeOutput := by
  refine ⟨hacc, ?_, ?_⟩
  · rintro ⟨hx, hs, hda⟩
    apply hnot
    refine ⟨fun claim hc ↦ ?_, fun claim hc ↦ ?_, fun root hr ↦ ?_⟩
    · obtain ⟨n, hn, d, hd, sig, hsg, hv⟩ := hx claim hc
      exact ⟨n, mem_extractedTree G hn, d, hd, sig, hsg, hv⟩
    · obtain ⟨n, hn, d, hd, sig, hsg, hv⟩ := hs claim hc
      exact ⟨n, mem_extractedTree G hn, d, hd, sig, hsg, hv⟩
    · obtain ⟨n, hn, d, hd, m, hm, ho, hr'⟩ := hda root hr
      exact ⟨n, mem_extractedTree G hn, d, hd, m, hm, ho, hr'⟩
  · rintro ⟨n, hn, hb⟩
    obtain ⟨hl, hq⟩ := haware n (mem_extractedTree G hn)
    rcases hb with ⟨ha, hna⟩ | ⟨i, hp, hc⟩
    · exact hna (hl ha)
    · exact hc (hq i hp)

end
end Recursion.Salted
