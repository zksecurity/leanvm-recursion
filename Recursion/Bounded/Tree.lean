/-
  Recursion.Bounded.Tree

  The tree extracted until its nodes are exhausted, against the tree extracted to a depth: with at
  most `proofs` distinct nodes, extraction to depth `proofs` reaches no frontier.
-/

module

public import RecursionStatement.Salted.Event

/-!
# The tree without a depth

* `extractNodes_level_le`, `extractNodes_levels`: the nodes extracted from level `level` have level
  at least `level`, and below a node every level from `level` on has a node.
* `level_lt_of_proofCount`: in a tree of at most `proofs` distinct nodes, every node's level is
  below `proofs`, since the nodes at the levels `0` to `L` of a node at level `L` are distinct.
* **`event_at_depth`**: the end statement's event (`RootAcceptedFor`, `WitnessesExtractedFor` not
  held, `AwareFor`, at most `proofs` proofs) is within the event at depth `proofs` (`SaltedRootAccepted`,
  `ClaimsHeldAt` not held, `BreaksAwarenessAt` not broken, `AtMostDistinctNodes`): the frontier
  clauses of `ClaimsHeldAt` are about nodes at level `proofs`, of which there are none.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node

@[expose] public section

variable {decode : NodeStatement → Proof → Option SeedStatementAndWitness}

theorem extractNodes_level_le : ∀ {depth level : ℕ} {s : NodeStatement} {π : Proof} {n : TreeNode},
    n ∈ extractNodes decode level depth s π → level ≤ n.level
  | 0, level, s, π, n, h => by
    simp only [extractNodes, List.mem_singleton] at h
    subst h; exact le_rfl
  | depth + 1, level, s, π, n, h => by
    simp only [extractNodes, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · split at h
      · obtain ⟨child, -, hc⟩ := List.mem_flatMap.mp h
        exact (Nat.le_succ level).trans (extractNodes_level_le hc)
      · simp at h

theorem extractNodes_levels : ∀ {depth level : ℕ} {s : NodeStatement} {π : Proof} {n : TreeNode},
    n ∈ extractNodes decode level depth s π → ∀ k, level ≤ k → k ≤ n.level →
      ∃ m ∈ extractNodes decode level depth s π, m.level = k
  | 0, level, s, π, n, h, k, hk, hkn => by
    simp only [extractNodes, List.mem_singleton] at h
    subst h
    dsimp only at hkn
    exact ⟨_, List.mem_singleton_self _, by dsimp only; omega⟩
  | depth + 1, level, s, π, n, h, k, hk, hkn => by
    by_cases hkl : k = level
    · subst hkl
      exact ⟨⟨k, s, π, decode s π⟩, by simp [extractNodes], rfl⟩
    · simp only [extractNodes, List.mem_cons] at h
      rcases h with rfl | h
      · dsimp only at hkn; omega
      · split at h
        · next decoding hd =>
          obtain ⟨child, hchild, hc⟩ := List.mem_flatMap.mp h
          obtain ⟨m, hm, hml⟩ := extractNodes_levels hc k (by omega) hkn
          refine ⟨m, ?_, hml⟩
          simp only [extractNodes, hd, List.mem_cons]
          exact Or.inr (List.mem_flatMap.mpr ⟨child, hchild, hm⟩)
        · simp at h

variable (G : SaltedGuest)

theorem mem_extractedTree {seed : Digest} {o : TreeOutput} {depth : ℕ} {n : TreeNode}
    (h : n ∈ saltedTree G seed depth o) : n ∈ extractedTree G seed o := ⟨depth, h⟩

/-- **In a tree of at most `proofs` distinct nodes, every node's level is below `proofs`.** -/
theorem level_lt_of_encard {seed : Digest} {o : TreeOutput} {proofs : ℕ}
    (hc : (extractedTree G seed o).encard ≤ proofs) {n : TreeNode}
    (hn : n ∈ extractedTree G seed o) : n.level < proofs := by
  obtain ⟨depth, hd⟩ := hn
  have hsub : (↑(Finset.range (n.level + 1)) : Set ℕ) ⊆ TreeNode.level '' extractedTree G seed o := by
    intro k hk
    simp only [Finset.coe_range, Set.mem_Iio] at hk
    obtain ⟨m, hm, hml⟩ := extractNodes_levels hd k (Nat.zero_le k) (by omega)
    exact ⟨m, ⟨depth, hm⟩, hml⟩
  have h1 := Set.encard_le_encard hsub
  have h2 := Set.encard_image_le TreeNode.level (extractedTree G seed o)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at h1
  have h3 : ((n.level + 1 : ℕ) : ℕ∞) ≤ proofs := h1.trans (h2.trans hc)
  have h4 : n.level + 1 ≤ proofs := by exact_mod_cast h3
  omega

/-- **The event without a depth is within the event at depth `proofs`.** -/
theorem event_at_depth (salt : Salt) (output : AdversaryOutput) (proofs : ℕ)
    (hacc : RootAcceptedFor G salt output) (hnot : ¬ WitnessesExtractedFor G salt output)
    (haware : AwareFor G salt output) (hcount : proofCountFor G salt output ≤ proofs) :
    SaltedRootAccepted G salt output.toTreeOutput ∧
      ¬ ClaimsHeldAt G salt proofs output.toTreeOutput ∧
      ¬ BreaksAwarenessAt G salt proofs output.toTreeOutput ∧
      AtMostDistinctNodes proofs
        (saltedTree G (seedOfSalt G.program salt) proofs output.toTreeOutput) := by
  set seed := seedOfSalt G.program salt
  set tree := saltedTree G seed proofs output.toTreeOutput
  have hlev : ∀ n ∈ tree, n.level < proofs := fun n hn ↦
    level_lt_of_encard G (seed := seed) hcount (mem_extractedTree G hn)
  refine ⟨hacc, ?_, ?_, ?_⟩
  · rintro ⟨hsig, hda⟩
    apply hnot
    obtain ⟨-, -, hfront⟩ := hsig
    have hclosed : FrontierClosed proofs tree := fun n hn hl ↦ absurd hl (hlev n hn).ne
    obtain ⟨hx, hs⟩ := hfront hclosed
    refine ⟨fun claim hc ↦ ?_, fun claim hc ↦ ?_, fun root hr ↦ ?_⟩
    · obtain ⟨n, hn, d, hd, sig, hsg, hv⟩ := hx claim hc
      exact ⟨n, mem_extractedTree G hn, d, hd, sig, hsg, hv⟩
    · obtain ⟨n, hn, d, hd, sig, hsg, hv⟩ := hs claim hc
      exact ⟨n, mem_extractedTree G hn, d, hd, sig, hsg, hv⟩
    · rcases hda root hr with ⟨n, hn, d, hd, m, hm, ho, hr'⟩ | ⟨n, hn, hl, -⟩
      · exact ⟨n, mem_extractedTree G hn, d, hd, m, hm, ho, hr'⟩
      · exact absurd hl (hlev n hn).ne
  · rintro ⟨n, hn, hb⟩
    obtain ⟨hl, hq⟩ := haware n (mem_extractedTree G hn)
    rcases hb with ⟨ha, hna⟩ | ⟨i, hp, hc⟩
    · exact hna (hl ha)
    · exact hc (hq i hp)
  · classical
    refine ⟨tree.dedup, ⟨List.nodup_dedup tree, fun n ↦ List.mem_dedup⟩, ?_⟩
    have hsub : (↑tree.toFinset : Set TreeNode) ⊆ extractedTree G seed output.toTreeOutput := by
      intro n hn
      exact mem_extractedTree G (List.mem_toFinset.mp hn)
    have h1 := (Set.encard_le_encard hsub).trans hcount
    rw [Set.encard_coe_eq_coe_finsetCard, List.card_toFinset] at h1
    exact_mod_cast h1

end
end Recursion.Salted
