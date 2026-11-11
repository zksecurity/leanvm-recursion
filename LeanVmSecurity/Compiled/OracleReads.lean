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

/-- Every compression of a climb is a logged read with its table answer. -/
theorem climbQ_reads (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    (i : ℕ) → (x : Commit.Digest) → (path : List Commit.Digest) → (l : ℕ) → (bound : l < path.length) →
    (⟨.inl (pairInput (i >>> l)
        (MixedMerkleTree.climb (Commit.leafWith fun input => table (.inl input))
          (Commit.pairWith fun input => table (.inl input)) (fun _ => none) i x (path.take l)) path[l]),
      table (.inl _)⟩ : (query : ByteArray ⊕ Key) × (MerkleTrace.Spec Response).Range query) ∈
      tableQueryLog (climbQ i x path) table
  | _, _, [], _, bound => absurd bound (Nat.not_lt_zero _)
  | i, x, s :: rest, 0, _ => by
      simp only [climbQ, hashQ, tableQueryLog_query_bind, Nat.shiftRight_zero, List.take_zero,
        MixedMerkleTree.climb, List.getElem_cons_zero]
      exact List.mem_cons_self
  | i, x, s :: rest, l + 1, bound => by
      simp only [climbQ, hashQ, tableQueryLog_query_bind]
      apply List.mem_cons_of_mem
      have recursive := climbQ_reads table (i / 2) (table (.inl (pairInput i x s))) rest l
        (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using bound)
      have shift : i >>> (l + 1) = (i / 2) >>> l := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul,
          Nat.mul_comm]
      have step : MixedMerkleTree.climb (Commit.leafWith fun input => table (.inl input))
          (Commit.pairWith fun input => table (.inl input)) (fun _ => none) i x (s :: rest.take l) =
          MixedMerkleTree.climb (Commit.leafWith fun input => table (.inl input))
            (Commit.pairWith fun input => table (.inl input)) (fun _ => none) (i / 2)
            (table (.inl (pairInput i x s))) (rest.take l) := by
        rw [MixedMerkleTree.climb, MixedMerkleTree.inject, pairUp_pairWith]
      rw [List.take_succ_cons, step, shift]
      exact recursive

/-- Every operation of a wire path at a valid position on its own leaf path is a logged read. -/
theorem pathQ_ops (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query)
    (path : Commit.Path) (height : ℕ) (length : path.siblings.length = height)
    (u : MixedMerkleTree.Knowledge.Position) (valid : u.Valid height 0 (fun _ => false))
    (onPath : path.index >>> (height - u.depth) = u.index) :
    (⟨.inl (Commit.operationBytes (path.toMixed.opAt (Commit.leafWith fun input => table (.inl input))
        (Commit.pairWith fun input => table (.inl input)) [] height 0 u)), table (.inl _)⟩ :
      (query : ByteArray ⊕ Key) × (MerkleTrace.Spec Response).Range query) ∈
      tableQueryLog (pathQ path) table := by
  obtain ⟨-, depthLe, -, stage⟩ := valid
  rcases u with ⟨depth, index, stage'⟩
  cases stage' with
  | leaf =>
      simp only [pathQ, hashQ, tableQueryLog_query_bind]
      exact List.mem_cons_self
  | children =>
      have below : depth < height := stage
      simp only [pathQ, hashQ, tableQueryLog_query_bind]
      apply List.mem_cons_of_mem
      have reads := climbQ_reads table path.index (table (.inl (Commit.leafBytes path.leaf))) path.siblings
        (height - depth - 1) (by omega)
      have sibling : path.siblings.getD (height - depth - 1) (Commit.leafWith (fun input => table (.inl input)) []) =
          path.siblings[height - depth - 1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [MixedMerkleTree.Knowledge.Opening.opAt, MixedMerkleTree.Knowledge.Opening.childPair,
        MixedMerkleTree.Knowledge.Opening.digest, Commit.Path.toMixed, Nat.sub_zero]
      unfold pairInput at reads
      by_cases even : (path.index >>> (height - depth - 1)) % 2 = 0
      · rw [ite_eq_left even] at reads
        rw [ite_eq_left even, sibling]
        exact reads
      · rw [ite_eq_right even] at reads
        rw [ite_eq_right even, sibling]
        exact reads
  | payload => exact absurd stage.2 Bool.false_ne_true
  | injection => exact absurd stage.2 Bool.false_ne_true

/-- A verifying root-only opening's own operations pass the path check at its leaf. -/
theorem verifies_checkPositionPath {Payload Digest : Type} [DecidableEq Digest]
    (hash : Payload → Digest) (compress : Digest → Digest → Digest) (p₀ : Payload) (height : ℕ)
    (root : Digest) (o : MixedMerkleTree.Knowledge.Opening Payload Digest)
    (verified : o.Verifies hash compress height 0 (fun _ => false) [root]) :
    MixedMerkleTree.Knowledge.checkPositionPath hash compress p₀ height 0 (fun _ => false) [root]
      (fun u => o.opAt hash compress p₀ height 0 u) ⟨height, o.index, .leaf⟩ = true := by
  open MixedMerkleTree.Knowledge in
  have valid : (Position.mk height o.index .leaf).Valid height 0 (fun _ => false) :=
    ⟨Nat.zero_le _, le_rfl, verified.2.2.1, rfl⟩
  simp only [checkPositionPath, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨Nat.zero_le _, by simp only [List.length_singleton, Nat.pow_zero]⟩, ?_⟩
  intro u member
  obtain ⟨uValid, uIndex⟩ := o.extractionPath_valid height 0 (fun _ => false) ⟨height, o.index, .leaf⟩ valid
    (by simp only [Nat.sub_self, Nat.shiftRight_zero]) u member
  refine ⟨?_, ?_⟩
  · rcases u with ⟨depth, index, stage⟩
    cases stage <;> simp only [Position.opShape, Opening.opAt]
  · cases parent : u.parent 0 (fun _ => false) with
    | none =>
        exact o.cap_answer hash compress p₀ height 0 (fun _ => false) [root] verified u uValid uIndex parent
    | some pair =>
        obtain ⟨up, right⟩ := pair
        exact o.parent_edge hash compress p₀ height 0 (fun _ => false) [root] verified u up right uValid uIndex parent

/-- In a root-only tree, a valid position on a leaf's index path is that leaf or one of its ancestors. -/
theorem mem_leafAncestors (height index : ℕ) :
    (n : ℕ) → (w : MixedMerkleTree.Knowledge.Position) → w.Valid height 0 (fun _ => false) →
      height - w.depth = n → index >>> (height - w.depth) = w.index →
      w ∈ (⟨height, index, .leaf⟩ : MixedMerkleTree.Knowledge.Position) ::
        MixedMerkleTree.Knowledge.Position.ancestors 0 (fun _ => false) ⟨height, index, .leaf⟩
  | 0, ⟨depth, windex, stage⟩, valid, distance, onPath => by
      obtain ⟨-, depthLe, -, stageValid⟩ := valid
      have depthEq : depth = height := by simp only at distance depthLe; omega
      subst depthEq
      cases stage with
      | leaf =>
          simp only [Nat.sub_self, Nat.shiftRight_zero] at onPath
          subst onPath
          exact List.mem_cons_self
      | children => exact absurd stageValid (Nat.lt_irrefl _)
      | payload => exact absurd stageValid.2 Bool.false_ne_true
      | injection => exact absurd stageValid.2 Bool.false_ne_true
  | n + 1, ⟨depth, windex, stage⟩, valid, distance, onPath => by
      obtain ⟨-, depthLe, indexBound, stageValid⟩ := valid
      simp only at distance depthLe indexBound onPath
      have below : depth < height := by omega
      have isChildren : stage = .children := by
        cases stage with
        | leaf => exact absurd stageValid (by simp only; omega)
        | children => rfl
        | payload => exact absurd stageValid.2 Bool.false_ne_true
        | injection => exact absurd stageValid.2 Bool.false_ne_true
      subst isChildren
      let childIndex := index >>> (height - depth - 1)
      have halve : childIndex / 2 = windex := by
        rw [← onPath]
        simp only [childIndex, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
        congr 1
        rw [← Nat.pow_succ]
        congr 1
        omega
      have childBound : childIndex < 2 ^ (depth + 1) := by
        have : childIndex / 2 < 2 ^ depth := halve ▸ indexBound
        rw [Nat.pow_succ]
        omega
      let child : MixedMerkleTree.Knowledge.Position :=
        ⟨depth + 1, childIndex, if depth + 1 = height then .leaf else .children⟩
      have childValid : child.Valid height 0 (fun _ => false) := by
        refine ⟨Nat.zero_le _, by simp only [child]; omega, childBound, ?_⟩
        by_cases last : depth + 1 = height
        · simp only [child, last, ↓reduceIte]
        · simp only [child, last, ↓reduceIte]; omega
      have childMember := mem_leafAncestors height index n child childValid
        (by simp only [child]; omega) (by simp only [child]; congr 1)
      have parentEq : child.parent 0 (fun _ => false) = some (⟨depth, windex, .children⟩, childIndex % 2 != 0) := by
        have positive : height ≠ 0 := by omega
        by_cases last : depth + 1 = height
        · simp [child, last, MixedMerkleTree.Knowledge.Position.parent, positive, ← halve]
          omega
        · simp [child, last, MixedMerkleTree.Knowledge.Position.parent, ← halve]
      exact MixedMerkleTree.Knowledge.Position.parent_mem_path 0 (fun _ => false) ⟨height, index, .leaf⟩ child
        ⟨depth, windex, .children⟩ childMember _ parentEq

/-- Any hash agreeing with a climb's reads climbs every prefix of the path exactly as the table. -/
theorem climbQ_take (hash : ByteArray → Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) :
    (i : ℕ) → (x : Commit.Digest) → (path : List Commit.Digest) →
    HashAgrees hash (tableQueryLog (climbQ i x path) table) → (l : ℕ) →
    MixedMerkleTree.climb (Commit.leafWith hash) (Commit.pairWith hash) (fun _ => none) i x (path.take l) =
      MixedMerkleTree.climb (Commit.leafWith fun input => table (.inl input))
        (Commit.pairWith fun input => table (.inl input)) (fun _ => none) i x (path.take l)
  | _, _, [], _, l => by cases l <;> rfl
  | _, _, _ :: _, _, 0 => rfl
  | i, x, s :: rest, agree, l + 1 => by
      simp only [climbQ, hashQ, tableQueryLog_query, tableQueryLog_bind] at agree
      obtain ⟨head, agree⟩ := (hashAgrees_append hash _ _).mp agree
      simp only [List.take_succ_cons, MixedMerkleTree.climb, MixedMerkleTree.inject, pairUp_pairWith,
        hashQ_agree hash _ table head]
      exact climbQ_take hash table (i / 2) _ rest agree l

/-- Any hash agreeing with a path's reads computes the path's operations exactly as the table. -/
theorem pathQ_opAt (hash : ByteArray → Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) (path : Commit.Path)
    (agree : HashAgrees hash (tableQueryLog (pathQ path) table)) (height : ℕ)
    (length : path.siblings.length = height) (u : MixedMerkleTree.Knowledge.Position)
    (valid : u.Valid height 0 (fun _ => false)) :
    path.toMixed.opAt (Commit.leafWith hash) (Commit.pairWith hash) [] height 0 u =
      path.toMixed.opAt (Commit.leafWith fun input => table (.inl input))
        (Commit.pairWith fun input => table (.inl input)) [] height 0 u := by
  simp only [pathQ, hashQ, tableQueryLog_query, tableQueryLog_bind, evalWithAnswerFn_liftM_query,
    QueryImpl.ofFn_apply] at agree
  obtain ⟨head, agree⟩ := (hashAgrees_append hash _ _).mp agree
  obtain ⟨-, -, -, stage⟩ := valid
  rcases u with ⟨depth, index, stage'⟩
  cases stage' with
  | leaf => rfl
  | children =>
      have below : depth < height := stage
      have siblingAt (default : Commit.Digest) :
          path.siblings.getD (height - depth - 1) default = path.siblings[height - depth - 1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [MixedMerkleTree.Knowledge.Opening.opAt, MixedMerkleTree.Knowledge.Opening.childPair,
        MixedMerkleTree.Knowledge.Opening.digest, Commit.Path.toMixed, Nat.sub_zero, siblingAt]
      have start : Commit.leafWith hash path.leaf = table (.inl (Commit.leafBytes path.leaf)) :=
        hashQ_agree hash _ table head
      rw [start, climbQ_take hash table path.index _ path.siblings agree]
  | payload => exact absurd stage.2 Bool.false_ne_true
  | injection => exact absurd stage.2 Bool.false_ne_true

end LeanVmSecurity.Compiled.OracleReads
