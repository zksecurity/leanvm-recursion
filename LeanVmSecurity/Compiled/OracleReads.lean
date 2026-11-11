/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.DictionaryTrace

/-! Oracle programs that read every hash the hash-generic Merkle expansion and path climbing read. Each
program's deterministic replay against a table equals the pure function at any raw-byte hash agreeing
with the table on the program's own logged inputs. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled.OracleReads
open LeanVmSecurity.Field
open OracleComp OracleSpec Interaction.Oracle.Security

variable {Key : Type} {Response : Key → Type}

/-- A raw-byte hash agrees with every commitment answer recorded in a log. -/
def HashAgrees (hash : ByteArray → Commit.Digest) (log : QueryLog (MerkleTrace.Spec Response)) : Prop :=
  ∀ input value, (⟨.inl input, value⟩ : (query : ByteArray ⊕ Key) × (MerkleTrace.Spec Response).Range query) ∈ log →
    hash input = value

/-- Agreement with a concatenated log is agreement with both parts. -/
theorem hashAgrees_append (hash : ByteArray → Commit.Digest) (left right : QueryLog (MerkleTrace.Spec Response)) :
    HashAgrees hash (left ++ right) ↔ HashAgrees hash left ∧ HashAgrees hash right := by
  constructor
  · intro agree
    exact ⟨fun input value member => agree input value (List.mem_append_left _ member),
      fun input value member => agree input value (List.mem_append_right _ member)⟩
  · rintro ⟨left, right⟩ input value member
    rcases List.mem_append.mp member with member | member
    · exact left input value member
    · exact right input value member

/-- Agreement with a log extended by one entry is agreement with the entry and the rest. -/
theorem hashAgrees_cons (hash : ByteArray → Commit.Digest)
    (entry : (query : ByteArray ⊕ Key) × (MerkleTrace.Spec Response).Range query)
    (log : QueryLog (MerkleTrace.Spec Response)) :
    HashAgrees hash (entry :: log) ↔ HashAgrees hash [entry] ∧ HashAgrees hash log :=
  hashAgrees_append hash [entry] log

/-- Query a raw-byte commitment input. -/
def hashQ (input : ByteArray) : OracleComp (MerkleTrace.Spec Response) Commit.Digest :=
  liftM ((MerkleTrace.Spec Response).query (.inl input))

/-- A hash agreeing with a single raw-byte read returns its table answer. -/
theorem hashQ_agree (hash : ByteArray → Commit.Digest) (input : ByteArray)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query)
    (agree : HashAgrees hash [(⟨.inl input, table (.inl input)⟩ :
      (query : ByteArray ⊕ Key) × (MerkleTrace.Spec Response).Range query)]) :
    hash input = table (.inl input) :=
  agree input _ List.mem_cons_self

/-- The ordered 64-byte input hashed at an index's parent. -/
def pairInput (index : ℕ) (node sibling : Commit.Digest) : ByteArray :=
  if index % 2 = 0 then ⟨node.toArray ++ sibling.toArray⟩ else ⟨sibling.toArray ++ node.toArray⟩

/-- Pairing up with a sibling hashes the ordered input. -/
theorem pairUp_pairWith (hash : ByteArray → Commit.Digest) (index : ℕ) (node sibling : Commit.Digest) :
    MixedMerkleTree.pairUp (Commit.pairWith hash) index node sibling = hash (pairInput index node sibling) := by
  unfold MixedMerkleTree.pairUp pairInput
  split <;> rfl

/-- Oracle reads of one shared-sibling level, in the order of `Commit.expandLevel`. -/
def expandLevelQ : ℕ → List (ℕ × Commit.Digest) → List Commit.Digest →
    OracleComp (MerkleTrace.Spec Response)
      (Option (List (ℕ × Commit.Digest) × List (ℕ × Commit.Digest) × List Commit.Digest))
  | _, [], hints => pure (some ([], [], hints))
  | 0, _ :: _, _ => pure none
  | fuel + 1, (i, x) :: rest, hints =>
      match rest with
      | (j, y) :: tail =>
        if i % 2 = 0 ∧ j = i + 1 then do
          let parent ← hashQ ⟨x.toArray ++ y.toArray⟩
          let result ← expandLevelQ fuel tail hints
          pure (result.map fun r => ((i / 2, parent) :: r.1, (i, y) :: (j, x) :: r.2.1, r.2.2))
        else
          match hints.head? with
          | none => pure none
          | some sibling => do
              let parent ← hashQ (pairInput i x sibling)
              let result ← expandLevelQ fuel rest hints.tail
              pure (result.map fun r => ((i / 2, parent) :: r.1, (i, sibling) :: r.2.1, r.2.2))
      | [] =>
        match hints.head? with
        | none => pure none
        | some sibling => do
            let parent ← hashQ (pairInput i x sibling)
            pure (some ([(i / 2, parent)], [(i, sibling)], hints.tail))

/-- Any hash agreeing with the level's reads expands the level exactly as the replayed reads. -/
theorem expandLevelQ_eq (hash : ByteArray → Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    (fuel : ℕ) → (nodes : List (ℕ × Commit.Digest)) → (hints : List Commit.Digest) →
    HashAgrees hash (tableQueryLog (expandLevelQ fuel nodes hints) table) →
    Commit.expandLevel hash fuel nodes hints =
      evalWithAnswerFn (QueryImpl.ofFn table) (expandLevelQ fuel nodes hints)
  | _, [], hints, _ => by cases ‹ℕ› <;> rfl
  | 0, _ :: _, _, _ => rfl
  | fuel + 1, (i, x) :: rest, hints, agree => by
      cases rest with
      | cons next tail =>
          obtain ⟨j, y⟩ := next
          by_cases paired : i % 2 = 0 ∧ j = i + 1
          · simp only [expandLevelQ, paired, and_self, ↓reduceIte, hashQ, tableQueryLog_query,
              tableQueryLog_bind, tableQueryLog_pure, List.append_nil] at agree
            obtain ⟨head, agree⟩ := (hashAgrees_append hash _ _).mp agree
            have recursive := expandLevelQ_eq hash table fuel tail hints agree
            have parent := hashQ_agree hash _ table head
            simp only [Commit.expandLevel, expandLevelQ, paired, and_self, ↓reduceIte, hashQ,
              evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply,
              evalWithAnswerFn_pure, ← recursive]
            cases Commit.expandLevel hash fuel tail hints <;> simp [parent]
          · cases hints with
            | nil =>
                simp only [Commit.expandLevel, expandLevelQ, paired, ↓reduceIte, List.head?_nil]
                rfl
            | cons sibling hints =>
                simp only [expandLevelQ, paired, ↓reduceIte, List.head?_cons, List.tail_cons, hashQ,
                  tableQueryLog_query, tableQueryLog_bind, tableQueryLog_pure, List.append_nil] at agree
                obtain ⟨head, agree⟩ := (hashAgrees_append hash _ _).mp agree
                have recursive := expandLevelQ_eq hash table fuel ((j, y) :: tail) hints agree
                simp only [Commit.expandLevel, expandLevelQ, paired, ↓reduceIte, List.head?_cons,
                  List.tail_cons, hashQ, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
                  QueryImpl.ofFn_apply, evalWithAnswerFn_pure, ← recursive, pairUp_pairWith]
                have parent := hashQ_agree hash _ table head
                cases Commit.expandLevel hash fuel ((j, y) :: tail) hints <;> simp [parent]
      | nil =>
          cases hints with
          | nil => rfl
          | cons sibling hints =>
              simp only [expandLevelQ, List.head?_cons, List.tail_cons, hashQ,
                tableQueryLog_query_bind, tableQueryLog_pure] at agree
              obtain ⟨head, -⟩ := (hashAgrees_cons hash _ _).mp agree
              simp only [Commit.expandLevel, expandLevelQ, List.head?_cons, List.tail_cons, hashQ,
                evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply,
                evalWithAnswerFn_pure, pairUp_pairWith]
              simp [hashQ_agree hash _ table head]

/-- Oracle reads of all remaining shared-sibling levels, in the order of `Commit.expandLevels`. -/
def expandLevelsQ : ℕ → ℕ → List (ℕ × Commit.Digest) → List Commit.Path → List Commit.Digest →
    OracleComp (MerkleTrace.Spec Response)
      (Option (List (ℕ × Commit.Digest) × List Commit.Path × List Commit.Digest))
  | 0, _, nodes, paths, hints => pure (some (nodes, paths, hints))
  | remaining + 1, level, nodes, paths, hints => do
      let result ← expandLevelQ nodes.length nodes hints
      match result with
      | none => pure none
      | some (parents, siblings, unused) =>
          match paths.mapM (fun p : Commit.Path => do
              let sibling ← siblings.lookup (p.index >>> level)
              pure { p with siblings := p.siblings ++ [sibling] }) with
          | none => pure none
          | some paths => expandLevelsQ remaining (level + 1) parents paths unused

/-- Any hash agreeing with the levels' reads expands all levels exactly as the replayed reads. -/
theorem expandLevelsQ_eq (hash : ByteArray → Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    (remaining level : ℕ) → (nodes : List (ℕ × Commit.Digest)) → (paths : List Commit.Path) →
    (hints : List Commit.Digest) →
    HashAgrees hash (tableQueryLog (expandLevelsQ remaining level nodes paths hints) table) →
    Commit.expandLevels hash remaining level nodes paths hints =
      evalWithAnswerFn (QueryImpl.ofFn table) (expandLevelsQ remaining level nodes paths hints)
  | 0, _, _, _, _, _ => rfl
  | remaining + 1, level, nodes, paths, hints, agree => by
      rw [expandLevelsQ, tableQueryLog_bind] at agree
      obtain ⟨levelAgree, restAgree⟩ := (hashAgrees_append hash _ _).mp agree
      rw [Commit.expandLevels, expandLevelsQ, evalWithAnswerFn_bind,
        expandLevelQ_eq hash table nodes.length nodes hints levelAgree]
      generalize evalWithAnswerFn (QueryImpl.ofFn table) (expandLevelQ nodes.length nodes hints) = result
        at restAgree ⊢
      cases result with
      | none => rfl
      | some result =>
          obtain ⟨parents, siblings, unused⟩ := result
          have reduce : ∀ {α β : Type} (a : α) (f : α → Option β), (some a >>= f) = f a := fun _ _ => rfl
          rw [reduce]
          dsimp only at restAgree ⊢
          generalize paths.mapM (fun p : Commit.Path => do
              let sibling ← siblings.lookup (p.index >>> level)
              pure { p with siblings := p.siblings ++ [sibling] }) = mapped at restAgree ⊢
          cases mapped with
          | none => rfl
          | some updated =>
              exact expandLevelsQ_eq hash table remaining (level + 1) parents updated unused restAgree

/-- Oracle reads of every opened leaf digest, in path order. -/
def leafNodesQ : List Commit.Path → OracleComp (MerkleTrace.Spec Response) (List (ℕ × Commit.Digest))
  | [] => pure []
  | p :: rest => do
      let digest ← hashQ (Commit.leafBytes p.leaf)
      let others ← leafNodesQ rest
      pure ((p.index, digest) :: others)

/-- Any hash agreeing with the leaf reads gives the replayed leaf digests. -/
theorem leafNodesQ_eq (hash : ByteArray → Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    (paths : List Commit.Path) → HashAgrees hash (tableQueryLog (leafNodesQ paths) table) →
    paths.map (fun p => (p.index, Commit.leafWith hash p.leaf)) =
      evalWithAnswerFn (QueryImpl.ofFn table) (leafNodesQ paths)
  | [], _ => rfl
  | p :: rest, agree => by
      simp only [leafNodesQ, hashQ, tableQueryLog_query, tableQueryLog_bind, tableQueryLog_pure,
        List.append_nil] at agree
      obtain ⟨head, agree⟩ := (hashAgrees_append hash _ _).mp agree
      simp only [List.map_cons, leafNodesQ, hashQ, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
        QueryImpl.ofFn_apply, evalWithAnswerFn_pure, ← leafNodesQ_eq hash table rest agree,
        Commit.leafWith, hashQ_agree hash _ table head]

/-- Oracle reads of the checked shape and the complete shared-sibling expansion of a pruned batch. -/
def expandQ (height rowWords leafWords : ℕ) (queries : List ℕ) (batch : Commit.Pruned) :
    OracleComp (MerkleTrace.Spec Response) (Option (Commit.Digest × List Commit.Path)) :=
  let ps := Commit.positions queries
  if ps.isEmpty || !(ps.all (· < 2 ^ height)) || ps.length != batch.leafData.length ||
      rowWords > leafWords || !(batch.leafData.all (fun row ↦ row.length == rowWords)) then pure none
  else do
    let paths := (ps.zip batch.leafData).map fun (i, row) ↦ Commit.Path.mk i (Commit.restoreLeaf leafWords row) []
    let nodes ← leafNodesQ paths
    let result ← expandLevelsQ height 0 nodes paths batch.siblingHashes
    pure (do
      let (nodes, paths, unused) ← result
      if !unused.isEmpty then none else do
        let top ← nodes.head?
        let ordered ← queries.mapM fun i ↦ paths.find? (fun p ↦ p.index == i)
        pure (top.2, ordered))

/-- Any hash agreeing with the batch's reads expands it exactly as the replayed reads. -/
theorem expandQ_eq (hash : ByteArray → Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query)
    (height rowWords leafWords : ℕ) (queries : List ℕ) (batch : Commit.Pruned)
    (agree : HashAgrees hash (tableQueryLog (expandQ height rowWords leafWords queries batch) table)) :
    Commit.expand hash height rowWords leafWords queries batch =
      evalWithAnswerFn (QueryImpl.ofFn table) (expandQ height rowWords leafWords queries batch) := by
  unfold expandQ at agree ⊢
  unfold Commit.expand
  dsimp only at agree ⊢
  split
  · rfl
  · rename_i valid
    simp only [valid, Bool.false_eq_true, ↓reduceIte] at agree
    rw [tableQueryLog_bind] at agree
    obtain ⟨leafAgree, restAgree⟩ := (hashAgrees_append hash _ _).mp agree
    rw [tableQueryLog_bind] at restAgree
    obtain ⟨levelsAgree, -⟩ := (hashAgrees_append hash _ _).mp restAgree
    rw [← leafNodesQ_eq hash table _ leafAgree] at levelsAgree
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, ← leafNodesQ_eq hash table _ leafAgree,
      ← expandLevelsQ_eq hash table _ _ _ _ _ levelsAgree]

/-- Oracle reads of a path climb without injections, in the order of `MixedMerkleTree.climb`. -/
def climbQ : ℕ → Commit.Digest → List Commit.Digest → OracleComp (MerkleTrace.Spec Response) Commit.Digest
  | _, x, [] => pure x
  | i, x, s :: rest => do
      let parent ← hashQ (pairInput i x s)
      climbQ (i / 2) parent rest

/-- Any hash agreeing with a climb's reads climbs exactly as the replayed reads. -/
theorem climbQ_eq (hash : ByteArray → Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    (i : ℕ) → (x : Commit.Digest) → (path : List Commit.Digest) →
    HashAgrees hash (tableQueryLog (climbQ i x path) table) →
    MixedMerkleTree.climb (Commit.leafWith hash) (Commit.pairWith hash) (fun _ => none) i x path =
      evalWithAnswerFn (QueryImpl.ofFn table) (climbQ i x path)
  | _, _, [], _ => rfl
  | i, x, s :: rest, agree => by
      simp only [climbQ, hashQ, tableQueryLog_query, tableQueryLog_bind] at agree
      obtain ⟨head, agree⟩ := (hashAgrees_append hash _ _).mp agree
      simp only [MixedMerkleTree.climb, MixedMerkleTree.inject, climbQ, hashQ, evalWithAnswerFn_bind,
        evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, pairUp_pairWith, hashQ_agree hash _ table head]
      exact climbQ_eq hash table (i / 2) _ rest agree

/-- Oracle reads of a wire path's leaf and every compression on its way to the root. -/
def pathQ (path : Commit.Path) : OracleComp (MerkleTrace.Spec Response) Commit.Digest := do
  let leaf ← hashQ (Commit.leafBytes path.leaf)
  climbQ path.index leaf path.siblings

/-- Any hash agreeing with a path's reads gives its replayed digest. -/
theorem pathQ_eq (hash : ByteArray → Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) (path : Commit.Path)
    (agree : HashAgrees hash (tableQueryLog (pathQ path) table)) :
    path.digest hash = evalWithAnswerFn (QueryImpl.ofFn table) (pathQ path) := by
  simp only [pathQ, hashQ, tableQueryLog_query, tableQueryLog_bind] at agree
  obtain ⟨head, agree⟩ := (hashAgrees_append hash _ _).mp agree
  simp only [Commit.Path.digest, pathQ, hashQ, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
    QueryImpl.ofFn_apply, Commit.leafWith, hashQ_agree hash _ table head]
  exact climbQ_eq hash table path.index _ path.siblings agree

end LeanVmSecurity.Compiled.OracleReads
