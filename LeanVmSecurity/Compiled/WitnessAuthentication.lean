/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Protocol
public import LeanVmSecurity.Commit.RootMemo

/-! Concrete authentication of every oracle word in a compiled strict prefix. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration

/-- A finite leaf mask has no revelations beyond its commitment's leaf domain. -/
def leafMaskNat {height : ℕ} (word : Fin (2 ^ height) → Option (List K)) : ℕ → Option (List K) :=
  fun i => if h : i < 2 ^ height then word ⟨i, h⟩ else none

/-- A compiled key carries one Keccak authentication for every earlier Merkle word. -/
def Presentation.PrefixAuthentication : {original : Protocol} → (presentation : Presentation original) →
    Prefix PUnit (compiledCoin Commit.Digest presentation.coin) → Type
  | _, .refine wire _, pre => wire.PrefixAuthentication pre
  | _, .done, pre => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre => (next pre.1).PrefixAuthentication pre.2
  | _, @Presentation.reveal _ _ _ _ _ next, pre => next.PrefixAuthentication pre.2
  | _, @Presentation.merkle _ _ _ _ layout next, pre =>
      Commit.MixedAuthentication layout.height × next.PrefixAuthentication pre.2
  | _, @Presentation.announce _ _ _ _ _ next, pre => (next pre.1).PrefixAuthentication pre.2
  | _, .grind _ next, pre => next.PrefixAuthentication pre.2
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre => match pre with
      | .inl _ => PUnit
      | .inr ⟨_, pre⟩ => next.PrefixAuthentication pre

/-- Verify the authenticated raw masks and their exact decoded oracle words against the roots in the key,
under a raw-byte hash. -/
def Presentation.authenticatePrefix (hash : ByteArray → Commit.Digest) : {original : Protocol} → (presentation : Presentation original) →
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) →
    PrefixMessages presentation.coin pre → presentation.PrefixAuthentication pre → Bool
  | _, .refine wire _, pre, words, auth => wire.authenticatePrefix hash pre words auth
  | _, .done, pre, _, _ => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre, words, auth =>
      (next pre.1).authenticatePrefix hash pre.2 words auth
  | _, @Presentation.reveal _ _ _ _ _ next, pre, words, auth =>
      next.authenticatePrefix hash pre.2 words auth
  | _, @Presentation.merkle _ _ _ _ layout next, pre, words, auth =>
      Commit.rootMerkleAuthenticate hash layout.height pre.1 auth.1 &&
        decide (words.1 = layout.decode (leafMaskNat auth.1.leaves.word)) &&
        next.authenticatePrefix hash pre.2 words.2 auth.2
  | _, @Presentation.announce _ _ _ _ _ next, pre, words, auth =>
      (next pre.1).authenticatePrefix hash pre.2 words auth
  | _, .grind _ next, pre, words, auth => next.authenticatePrefix hash pre.2 words auth
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre, words, auth => match pre with
      | .inl _ => true
      | .inr ⟨_, pre⟩ => next.authenticatePrefix hash pre words.2 auth

/-- Construct the authenticated prefix masks from concrete node predictions and the key's earlier roots. -/
def Presentation.prefixAuthentication (hash : ByteArray → Commit.Digest) : {original : Protocol} → (presentation : Presentation original) →
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) →
    (ℕ → MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest) → ℕ →
    presentation.PrefixAuthentication pre
  | _, .refine wire _, pre, ops, slot => wire.prefixAuthentication hash pre ops slot
  | _, .done, pre, _, _ => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre, ops, slot =>
      (next pre.1).prefixAuthentication hash pre.2 ops slot
  | _, @Presentation.reveal _ _ _ _ _ next, pre, ops, slot => next.prefixAuthentication hash pre.2 ops slot
  | _, @Presentation.merkle _ _ _ _ layout next, pre, ops, slot =>
      (Commit.rootAuthentication hash layout.height pre.1 (ops slot), next.prefixAuthentication hash pre.2 ops (slot + 1))
  | _, @Presentation.announce _ _ _ _ _ next, pre, ops, slot =>
      (next pre.1).prefixAuthentication hash pre.2 ops slot
  | _, .grind _ next, pre, ops, slot => next.prefixAuthentication hash pre.2 ops slot
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre, ops, slot => match pre with
      | .inl _ => PUnit.unit
      | .inr ⟨_, pre⟩ => next.prefixAuthentication hash pre ops slot

/-- Extract each maximal hash-consistent word from the root and node predictions on this compiled path. -/
def Presentation.maskedMessages (hash : ByteArray → Commit.Digest) : {original : Protocol} → (presentation : Presentation original) →
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) →
    (ℕ → MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest) → ℕ →
    ExtractedMessages presentation.coin path
  | _, .refine wire _, path, ops, slot => wire.maskedMessages hash path ops slot
  | _, .done, _, _, _ => fun i => nomatch i
  | _, @Presentation.sender _ _ _ _ next, path, ops, slot =>
      (next path.1).maskedMessages hash path.2 ops slot
  | _, @Presentation.reveal _ _ _ _ _ next, path, ops, slot => next.maskedMessages hash path.2 ops slot
  | _, @Presentation.merkle _ _ _ _ layout next, path, ops, slot => fun i => match i with
      | .inl _ => layout.decode (leafMaskNat (Commit.rootAuthentication hash layout.height path.1 (ops slot)).leaves.word)
      | .inr i => next.maskedMessages hash path.2 ops (slot + 1) i
  | _, @Presentation.announce _ _ _ _ _ next, path, ops, slot =>
      (next path.1).maskedMessages hash path.2 ops slot
  | _, .grind _ next, path, ops, slot => next.maskedMessages hash path.2 ops slot
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, path, ops, slot => next.maskedMessages hash path.2 ops slot

/-- The reduction's maximal masked messages authenticate unconditionally at every selected rank. -/
theorem Presentation.maskedMessages_authenticate (hash : ByteArray → Commit.Digest) {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath)
    (ops : ℕ → MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest) (slot rank : ℕ)
    (selected : (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) ×
      PrefixMessages presentation.coin pre)
    (hs : selectedPrefix presentation.coin path (presentation.maskedMessages hash path ops slot) rank = some selected) :
    presentation.authenticatePrefix hash selected.1 selected.2
      (presentation.prefixAuthentication hash selected.1 ops slot) = true := by
  induction presentation generalizing slot rank with
  | refine wire projection ih => exact ih path slot rank selected hs
  | done => cases hs
  | sender encode next ih =>
      change (selectedPrefix (next path.1).coin path.2
        ((next path.1).maskedMessages hash path.2 ops slot) rank).map
          (fun x => ⟨⟨path.1, x.1⟩, x.2⟩) = some selected at hs
      obtain ⟨⟨pre, words⟩, hsub, heq⟩ := Option.map_eq_some_iff.mp hs
      cases heq
      exact ih path.1 path.2 slot rank ⟨pre, words⟩ hsub
  | reveal encode next ih =>
      change (selectedPrefix next.coin path.2 (next.maskedMessages hash path.2 ops slot) rank).map
        (fun x => ⟨⟨path.1, x.1⟩, x.2⟩) = some selected at hs
      obtain ⟨⟨pre, words⟩, hsub, heq⟩ := Option.map_eq_some_iff.mp hs
      cases heq
      exact ih path.2 slot rank ⟨pre, words⟩ hsub
  | merkle layout next ih =>
      change (selectedPrefix next.coin path.2 (next.maskedMessages hash path.2 ops (slot + 1)) rank).map
        (fun x => ⟨⟨path.1, x.1⟩,
          layout.decode (leafMaskNat (Commit.rootAuthentication hash layout.height path.1 (ops slot)).leaves.word),
          x.2⟩) = some selected at hs
      obtain ⟨⟨pre, words⟩, hsub, heq⟩ := Option.map_eq_some_iff.mp hs
      cases heq
      change ((Commit.mixedMerkleAuthenticate hash layout.height 0 (fun _ => false) [path.1]
        (Commit.rootAuthentication hash layout.height path.1 (ops slot)) &&
        decide (layout.decode (leafMaskNat (Commit.rootAuthentication hash layout.height path.1 (ops slot)).leaves.word) =
          layout.decode (leafMaskNat (Commit.rootAuthentication hash layout.height path.1 (ops slot)).leaves.word))) &&
        next.authenticatePrefix hash pre words (next.prefixAuthentication hash pre ops (slot + 1))) = true
      rw [Commit.rootAuthentication_check hash]
      simp only [decide_true, Bool.true_and]
      exact ih path.2 (slot + 1) rank ⟨pre, words⟩ hsub
  | announce encode valid next ih =>
      change (selectedPrefix (next path.1).coin path.2
        ((next path.1).maskedMessages hash path.2 ops slot) rank).map
          (fun x => ⟨⟨path.1, x.1⟩, x.2⟩) = some selected at hs
      obtain ⟨⟨pre, words⟩, hsub, heq⟩ := Option.map_eq_some_iff.mp hs
      cases heq
      exact ih path.1 path.2 slot rank ⟨pre, words⟩ hsub
  | grind bits next ih =>
      change (selectedPrefix next.coin path.2 (next.maskedMessages hash path.2 ops slot) rank).map
        (fun x => ⟨⟨path.1, x.1⟩, x.2⟩) = some selected at hs
      obtain ⟨⟨pre, words⟩, hsub, heq⟩ := Option.map_eq_some_iff.mp hs
      cases heq
      exact ih path.2 slot rank ⟨pre, words⟩ hsub
  | challenge move shape draw next ih =>
      cases rank with
      | zero =>
          change some ⟨Sum.inl PUnit.unit, PUnit.unit⟩ = some selected at hs
          cases Option.some.inj hs
          rfl
      | succ rank =>
          change (selectedPrefix next.coin path.2 (next.maskedMessages hash path.2 ops slot) rank).map
            (fun x => ⟨Sum.inr ⟨PUnit.unit, x.1⟩, path.1, x.2⟩) = some selected at hs
          obtain ⟨⟨pre, words⟩, hsub, heq⟩ := Option.map_eq_some_iff.mp hs
          cases heq
          exact ih path.2 slot rank ⟨pre, words⟩ hsub

/-- The decoded source masks coincide with the maximal masks at every commitment on this path. -/
def Presentation.MasksCompatible (hash : ByteArray → Commit.Digest) {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings)
    (leaves : ℕ → ℕ → Option (List K))
    (ops : ℕ → MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest) (slot : ℕ) : Prop :=
  ∀ (j : ℕ) (tree : TreeOpening), (presentation.trees path openings slot)[j]? = some tree →
    leaves (slot + j) = leafMaskNat (Commit.rootAuthentication hash tree.height tree.root (ops (slot + j))).leaves.word

/-- Decoding compatible masks gives the same messages as concrete maximal-path authentication. -/
theorem Presentation.messages_eq_maskedMessages (hash : ByteArray → Commit.Digest) {original : Protocol} (presentation : Presentation original)
    (path : (compile Commit.Digest presentation.coin).tree.ExecutionPath) (openings : Openings)
    (leaves : ℕ → ℕ → Option (List K))
    (ops : ℕ → MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest) (slot : ℕ)
    (compatible : presentation.MasksCompatible hash path openings leaves ops slot) :
    presentation.messages path leaves slot = presentation.maskedMessages hash path ops slot := by
  induction presentation generalizing slot with
  | refine wire projection ih => exact ih path slot compatible
  | done => funext i; exact nomatch i
  | sender encode next ih => exact ih path.1 path.2 slot compatible
  | reveal encode next ih => exact ih path.2 slot compatible
  | merkle layout next ih =>
      funext i
      cases i with
      | inl i =>
          change layout.decode (leaves slot) = _
          rw [show leaves slot = leafMaskNat
            (Commit.rootAuthentication hash layout.height path.1 (ops slot)).leaves.word from
              by simpa only [Nat.add_zero] using compatible 0 _ rfl]
          rfl
      | inr i =>
          have tail : next.MasksCompatible hash path.2 openings leaves ops (slot + 1) := by
            intro j tree member
            have same := compatible (j + 1) tree member
            simpa only [Nat.add_assoc, Nat.add_comm 1 j] using same
          exact congrFun (ih path.2 (slot + 1) tail) i
  | announce encode valid next ih => exact ih path.1 path.2 slot compatible
  | grind bits next ih => exact ih path.2 slot compatible
  | challenge move shape draw next ih => exact ih path.2 slot compatible

/-- Node predictions for the concrete VCVio extractor, indexed by their commitment occurrence. -/
def authenticationOperations {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) (slot : ℕ) :
    MixedMerkleTree.Knowledge.Position → MixedMerkleTree.Knowledge.Op (List K) Commit.Digest :=
  if bound : slot < (treeShapes params.schedule params.semanticRowWords).length then
    let shape := (treeShapes params.schedule params.semanticRowWords)[slot]
    fun v => extractedOp Commit.hashLeaf Commit.compress [] shape.1 0 (fun _ => false)
      (Commit.mixedAdversary Commit.hash shape.1 shape.2.1 shape.2.2
        (merkleAdversary params A ⟨slot, bound⟩)) X v c
  else fun _ => .inl []

/-- Every materialized VCVio mask matches the maximal-path mask at its actual root and height. -/
theorem messages_masksCompatible {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    (presentation params).MasksCompatible Commit.hash (A c).2.1 (A c).2.2
      (fun slot => if bound : slot < (treeShapes params.schedule params.semanticRowWords).length then
        merkleLeaves params A X ⟨slot, bound⟩ c else fun _ => none)
      (authenticationOperations params A X c) 0 := by
  intro j tree member
  change (trees params (A c))[j]? = some tree at member
  have boundTrees : j < (trees params (A c)).length := List.getElem?_eq_some_iff.mp member |>.1
  have bound : j < (treeShapes params.schedule params.semanticRowWords).length := by
    rw [← trees_shapes params (A c), List.length_map]
    exact boundTrees
  have shape : (treeShapes params.schedule params.semanticRowWords)[j] =
      (tree.height, tree.rowWords, tree.leafWords) := by
    have mapped := congrArg (fun ts => ts[j]?) (trees_shapes params (A c))
    rw [List.getElem?_map, member, Option.map_some] at mapped
    exact (List.getElem?_eq_some_iff.mp mapped.symm).2
  have root : (merkleAdversary params A ⟨j, bound⟩ c).1 = tree.root := by
    simp only [merkleAdversary, member, Option.getD_some]
  simp only [Nat.zero_add, authenticationOperations, bound, ↓reduceDIte]
  rw [merkleLeaves_eq]
  funext i
  simp only [Fin.getElem_fin, shape]
  simp only [leafMaskNat, Commit.rootAuthentication, extractedMask, extractedLeaves,
    pathConsistent, positionConsistent, shape, Commit.mixedAdversary, root, Commit.leafWith_hash,
    Commit.pairWith_hash]

/-- Concrete extractor messages are exactly the maximal masks used by prefix authentication. -/
theorem messages_eq_authenticatedMasks {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) :
    messages params A X c =
      (presentation params).maskedMessages Commit.hash (A c).2.1 (authenticationOperations params A X c) 0 := by
  rw [messages_eq]
  exact (presentation params).messages_eq_maskedMessages Commit.hash _ (A c).2.2 _ _ 0
    (messages_masksCompatible params A X c)

/-- Every selected strict prefix of the concrete VCVio extraction authenticates without an acceptance premise. -/
theorem messages_authenticate {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p) {Coins : Type} (A : Coins → Proof params)
    (X : ExtractorMap Coins (List K) Commit.Digest) (c : Coins) (rank : ℕ)
    (selected : (pre : Prefix PUnit (compiledCoin Commit.Digest (coin params))) × PrefixMessages (coin params) pre)
    (hs : selectedPrefix (coin params) (A c).2.1 (messages params A X c) rank = some selected) :
    (presentation params).authenticatePrefix Commit.hash selected.1 selected.2
      ((presentation params).prefixAuthentication Commit.hash selected.1 (authenticationOperations params A X c) 0) = true := by
  rw [messages_eq_authenticatedMasks] at hs
  exact (presentation params).maskedMessages_authenticate Commit.hash _ _ 0 rank selected hs

/-- Different decoded oracle words force a difference in some raw authenticated leaf. -/
theorem LeafLayout.decode_difference {Messages : Type} (layout : LeafLayout Messages)
    (left right : Fin (2 ^ layout.height) → Option (List K))
    (different : layout.decode (leafMaskNat left) ≠ layout.decode (leafMaskNat right)) :
    ∃ i, left i ≠ right i := by
  classical
  by_contra absent
  apply different
  exact congrArg (fun word => layout.decode (leafMaskNat word)) (funext fun i => by
    by_contra unequal
    exact absent ⟨i, unequal⟩)

/-- A conflict reveals different raw payloads at a column known in both authenticated prefixes. -/
def Presentation.PrefixConflict : {original : Protocol} → (presentation : Presentation original) →
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) →
    presentation.PrefixAuthentication pre → presentation.PrefixAuthentication pre → Prop
  | _, .refine wire _, pre, left, right => wire.PrefixConflict pre left right
  | _, .done, pre, _, _ => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre, left, right =>
      (next pre.1).PrefixConflict pre.2 left right
  | _, @Presentation.reveal _ _ _ _ _ next, pre, left, right => next.PrefixConflict pre.2 left right
  | _, @Presentation.merkle _ _ _ _ _ next, pre, left, right =>
      (∃ i a b, left.1.leaves.word i = some a ∧ right.1.leaves.word i = some b ∧ a ≠ b) ∨
        next.PrefixConflict pre.2 left.2 right.2
  | _, @Presentation.announce _ _ _ _ _ next, pre, left, right =>
      (next pre.1).PrefixConflict pre.2 left right
  | _, .grind _ next, pre, left, right => next.PrefixConflict pre.2 left right
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre, left, right => match pre with
      | .inl _ => False
      | .inr ⟨_, pre⟩ => next.PrefixConflict pre left right

/-- Inconsistent common revelations under one concrete compiled key exhibit an explicit Keccak collision. -/
theorem Presentation.authenticatePrefix_binding : {original : Protocol} →
    (presentation : Presentation original) →
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) →
    (leftWords rightWords : PrefixMessages presentation.coin pre) →
    (left right : presentation.PrefixAuthentication pre) →
    presentation.authenticatePrefix Commit.hash pre leftWords left = true →
    presentation.authenticatePrefix Commit.hash pre rightWords right = true →
    presentation.PrefixConflict pre left right → ∃ a b, Commit.Collision Commit.hash a b
  | _, .refine wire _, pre, lw, rw, left, right, hl, hr, conflict =>
      wire.authenticatePrefix_binding pre lw rw left right hl hr conflict
  | _, .done, pre, _, _, _, _, _, _, _ => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre, lw, rw, left, right, hl, hr, conflict =>
      (next pre.1).authenticatePrefix_binding pre.2 lw rw left right hl hr conflict
  | _, @Presentation.reveal _ _ _ _ _ next, pre, lw, rw, left, right, hl, hr, conflict =>
      next.authenticatePrefix_binding pre.2 lw rw left right hl hr conflict
  | _, @Presentation.merkle _ _ _ _ layout next, pre, lw, rw, left, right, hl, hr, conflict => by
      obtain ⟨hl, hls⟩ := Bool.and_eq_true_iff.mp hl
      obtain ⟨hr, hrs⟩ := Bool.and_eq_true_iff.mp hr
      have hl := (Bool.and_eq_true_iff.mp hl).1
      have hr := (Bool.and_eq_true_iff.mp hr).1
      rcases conflict with ⟨i, a, b, ha, hb, different⟩ | conflict
      · obtain ⟨u, _, collision⟩ := Commit.mixedMerkleAuthenticate_leaf_binding
          layout.height 0 (fun _ => false) [pre.1] left.1 right.1 hl hr i a b ha hb different
        exact ⟨_, _, collision⟩
      · exact next.authenticatePrefix_binding pre.2 lw.2 rw.2 left.2 right.2 hls hrs conflict
  | _, @Presentation.announce _ _ _ _ _ next, pre, lw, rw, left, right, hl, hr, conflict =>
      (next pre.1).authenticatePrefix_binding pre.2 lw rw left right hl hr conflict
  | _, .grind _ next, pre, lw, rw, left, right, hl, hr, conflict =>
      next.authenticatePrefix_binding pre.2 lw rw left right hl hr conflict
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre, lw, rw, left, right, hl, hr, conflict =>
      match pre with
      | .inl _ => conflict.elim
      | .inr ⟨_, pre⟩ => next.authenticatePrefix_binding pre lw.2 rw.2 left right hl hr conflict

end LeanVmSecurity.Compiled
