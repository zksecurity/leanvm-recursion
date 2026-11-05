/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Commit.Bytes
public import VCVio.CryptoFoundations.MerkleTree.Mixed.Knowledge

/-! Binary Keccak trees and the checked pruned opening path in
`crates/verifier/src/merkle.rs` at the pinned leanMultisig revision. Shared children
are paired before reading hints; all remaining hints must be consumed. -/

namespace LeanVmSecurity.Commit
open LeanVmSecurity.Field
open MixedMerkleTree.Knowledge OracleComp
open scoped ENNReal
@[expose] public section

/-- Binary node at a height above the leaves, without injections or a cap. -/
def node (leaves : ℕ → List K) : ℕ → ℕ → Digest
  | 0, i => hashLeaf (leaves i)
  | height + 1, i => compress (node leaves height (2 * i)) (node leaves height (2 * i + 1))

/-- Root-only commitment to `2^height` leaves. -/
def root (height : ℕ) (leaves : ℕ → List K) : Digest := node leaves height 0

/-- The concrete tree is VCVio's mixed tree with no injections. -/
theorem node_eq_mixed (height level index : ℕ) (leaves : ℕ → List K) :
    node leaves level index =
      MixedMerkleTree.node hashLeaf compress height leaves (fun _ ↦ none) level index := by sorry

/-- A root is the mixed tree's height-zero singleton cap. -/
theorem cap_eq_root (height : ℕ) (leaves : ℕ → List K) :
    MixedMerkleTree.cap hashLeaf compress height leaves (fun _ ↦ none) 0 =
      [root height leaves] := by sorry

/-- An expanded wire opening has its original query index and full reconstructed image. -/
structure Path where
  /-- Global leaf position. -/
  index : ℕ
  /-- Full leaf image, including omitted zero prefix. -/
  leaf : List K
  /-- Bottom-up sibling digests. -/
  siblings : List Digest

/-- The VCVio opening represented by a wire path. -/
def Path.toMixed (p : Path) : Opening (List K) Digest :=
  ⟨p.index, p.leaf, fun _ ↦ none, p.siblings⟩

/-- Pruned rows are sorted by distinct query position; siblings are level-first, then left to right. -/
structure Pruned where
  /-- Wire-order rows without the publicly determined zero prefix. -/
  leafData : List (List K)
  /-- Each sibling outside the queried subtree is transmitted once. -/
  siblingHashes : List Digest

/-- Canonical distinct ascending query positions. -/
def positions (queries : List ℕ) : List ℕ := (queries.mergeSort (· ≤ ·)).eraseDups

/-- One bottom-up level: parents, the sibling of each active node, and unused hints. -/
def expandLevel : ℕ → List (ℕ × Digest) → List Digest →
    Option (List (ℕ × Digest) × List (ℕ × Digest) × List Digest)
  | _, [], hints => some ([], [], hints)
  | 0, _ :: _, _ => none
  | fuel + 1, (i, x) :: rest, hints => do
      match rest with
      | (j, y) :: tail =>
        if i % 2 = 0 ∧ j = i + 1 then
          let (parents, siblings, unused) ← expandLevel fuel tail hints
          pure ((i / 2, compress x y) :: parents, (i, y) :: (j, x) :: siblings, unused)
        else
          let sibling ← hints.head?
          let (parents, siblings, unused) ← expandLevel fuel rest hints.tail
          pure ((i / 2, MixedMerkleTree.pairUp compress i x sibling) :: parents,
            (i, sibling) :: siblings, unused)
      | [] =>
        let sibling ← hints.head?
        pure ([(i / 2, MixedMerkleTree.pairUp compress i x sibling)], [(i, sibling)], hints.tail)

/-- Reconstruct all levels and expand each query's path, sharing sibling computations. -/
def expandLevels : ℕ → ℕ → List (ℕ × Digest) → List Path → List Digest →
    Option (List (ℕ × Digest) × List Path × List Digest)
  | 0, _, nodes, paths, hints => some (nodes, paths, hints)
  | remaining + 1, level, nodes, paths, hints => do
      let (parents, siblings, unused) ← expandLevel nodes.length nodes hints
      let paths ← paths.mapM fun p ↦ do
        let sibling ← siblings.lookup (p.index >>> level)
        pure { p with siblings := p.siblings ++ [sibling] }
      expandLevels remaining (level + 1) parents paths unused

/-- Rust's checked shape and expansion, returning paths in the original query order, with duplicates. -/
def expand (height rowWords leafWords : ℕ) (queries : List ℕ) (batch : Pruned) :
    Option (Digest × List Path) := do
  let ps := positions queries
  if ps.isEmpty || !(ps.all (· < 2 ^ height)) || ps.length != batch.leafData.length ||
      rowWords > leafWords || !(batch.leafData.all (fun row ↦ row.length == rowWords)) then none
  else do
    let paths := (ps.zip batch.leafData).map fun (i, row) ↦
      Path.mk i (restoreLeaf leafWords row) []
    let nodes := paths.map fun p ↦ (p.index, hashLeaf p.leaf)
    let (nodes, paths, unused) ← expandLevels height 0 nodes paths batch.siblingHashes
    if !unused.isEmpty then none else do
      let top ← nodes.head?
      let ordered ← queries.mapM fun i ↦ paths.find? (fun p ↦ p.index == i)
      pure (top.2, ordered)

/-- Acceptance authenticates the reconstructed batch root against the announced commitment. -/
def accepts (height rowWords leafWords : ℕ) (queries : List ℕ) (batch : Pruned)
    (commitment : Digest) : Bool :=
  match expand height rowWords leafWords queries batch with
  | none => false
  | some (digest, _) => digest == commitment

/-- Accepted shared-sibling openings transfer to verifying individual VCVio openings. -/
theorem accepted_openings_verify (height rowWords leafWords : ℕ) (queries : List ℕ)
    (batch : Pruned) (commitment : Digest) (paths : List Path)
    (expanded : expand height rowWords leafWords queries batch = some (commitment, paths)) :
    paths.map Path.index = queries ∧ ∀ p ∈ paths,
      p.toMixed.Verifies hashLeaf compress height 0 (fun _ ↦ false) [commitment] := by sorry

/-- An honest individual opening uses the same binary-tree sibling order as the wire paths. -/
def honestOpening (height : ℕ) (leaves : ℕ → List K) (index : ℕ) :
    Opening (List K) Digest :=
  ⟨index, leaves index, fun _ ↦ none,
    (List.range height).map fun level ↦ node leaves level ((index >>> level) ^^^ 1)⟩

/-- Every in-range honest leaf has a verifying VCVio opening against its commitment. -/
theorem honest_opening_verifies (height : ℕ) (leaves : ℕ → List K) (index : ℕ)
    (range : index < 2 ^ height) :
    (honestOpening height leaves index).Verifies hashLeaf compress height 0 (fun _ ↦ false)
      [root height leaves] := by sorry

/-- Siblings omitted by one pruning level, in ascending active-node order. -/
def pruneLevels (height : ℕ) (leaves : ℕ → List K) : ℕ → List ℕ → List Digest
  | 0, _ => []
  | remaining + 1, active =>
      let level := height - (remaining + 1)
      ((active.filter fun i ↦ !active.contains (i ^^^ 1)).map
        fun i ↦ node leaves level (i ^^^ 1)) ++
      pruneLevels height leaves remaining ((active.map (· / 2)).eraseDups)

/-- Honest pruned batch for wire-order rows, including shared siblings and omitted zero prefixes. -/
def honestBatch (height leafWords : ℕ) (rows : ℕ → List K) (queries : List ℕ) : Pruned :=
  ⟨(positions queries).map rows,
    pruneLevels height (fun i ↦ restoreLeaf leafWords (rows i)) height (positions queries)⟩

/-- Every nonempty in-range honest query batch verifies against its honest root. -/
theorem honest_accepts (height rowWords leafWords : ℕ) (rows : ℕ → List K)
    (width : rowWords ≤ leafWords) (shape : ∀ i < 2 ^ height, (rows i).length = rowWords)
    (queries : List ℕ) (nonempty : queries ≠ []) (range : ∀ i ∈ queries, i < 2 ^ height) :
    accepts height rowWords leafWords queries (honestBatch height leafWords rows queries)
      (root height (fun i ↦ restoreLeaf leafWords (rows i))) = true := by sorry

/-- The fixed Keccak primitive includes leaf byte preimages and ordered digest-pair preimages. -/
abbrev Op := MixedMerkleTree.Knowledge.Op (List K) Digest

/-- Keccak's combined leaf/node operation used by the node-knowledge games. -/
def answer : Op → Digest := MixedMerkleTree.Knowledge.answer hashLeaf compress

/-- Wire adversary output for one fixed public tree/row shape. -/
abbrev Adversary (Coins : Type) := Coins → Digest × List ℕ × Pruned

/-- Expand wire proofs for the same-coins VCVio extractor; malformed batches reveal no openings. -/
def mixedAdversary {Coins : Type} (height rowWords leafWords : ℕ) (A : Adversary Coins) :
    MerkleAdversary Coins (List K) Digest := fun c ↦
  let (commitment, queries, batch) := A c
  ([commitment], match expand height rowWords leafWords queries batch with
    | none => []
    | some (_, paths) => paths.map Path.toMixed)

/-- Accepted wire disagreement with the named top-down extracted leaf image.
This is the commitment-side `Disagree` event for StandardBcs; terminal witness transfer
also needs the consuming PCS relation to interpret the extracted leaf bytes. -/
noncomputable def Disagree {Coins : Type} (height rowWords leafWords : ℕ) (A : Adversary Coins)
    (X : ExtractorMap Coins (List K) Digest) (c : Coins) : Prop :=
  let B := mixedAdversary height rowWords leafWords A
  accepts height rowWords leafWords (A c).2.1 (A c).2.2 (A c).1 = true ∧
    ∃ o ∈ (B c).2, o.payload ≠
      extractedLeaves hashLeaf compress [] height 0 (fun _ ↦ false) B X c o.index

/-- Keccak-specialized disagreement bound, conditional on the same-coins node extractor assignment.
No collision-resistance or concrete-Keccak knowledge assumption is silently discharged. -/
theorem disagreement_bound {Coins : Type} [SampleableType Coins]
    (height rowWords leafWords : ℕ) (A : Adversary Coins)
    (X : ExtractorMap Coins (List K) Digest) :
    Pr{let c ← ($ᵗ Coins : ProbComp Coins)}[Disagree height rowWords leafWords A X c] ≤
      ∑ v ∈ MixedMerkleTree.Knowledge.positions height 0 (fun _ ↦ false),
        nodeFail answer
          (derivedAdversary hashLeaf compress [] height 0 (fun _ ↦ false)
            (mixedAdversary height rowWords leafWords A) X v)
          (X (derivedAdversary hashLeaf compress [] height 0 (fun _ ↦ false)
            (mixedAdversary height rowWords leafWords A) X v)) := by sorry

end
end LeanVmSecurity.Commit
