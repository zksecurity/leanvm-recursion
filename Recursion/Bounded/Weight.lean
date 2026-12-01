/-
  Recursion.Bounded.Weight

  The weight of a tree's records against the sizes of the adversary's output and of the decodings.
-/

module

public import Recursion.Bounded.Evaluations
public import Recursion.Bounded.Tree
public import Recursion.Salted.Tree
public import Recursion.Salted.ProofInputs
public import Recursion.ErasureTree.Sizes
public import RecursionStatement.Salted.TreeProgram
public import Recursion.NodeExtractor.Accepted
public import Recursion.ErasureTree.Bytecode
public import Recursion.ErasureTree.DecodeRun

/-!
# The weight of a tree's records

The records of a tree output `o` and of the first nodes of its tree (`treeRecords`) name
the output's list twice, the root's statement and proof, and for every node its statement, its
proof and its decoding's statement, children, batching hints and matrix. Each weight is at most a
size (`sz`, the size of the encoding):

* the list's: `2 · inputsWeight + 2 ≤ 3 · sz`;
* a statement's and a proof's, the statement named twice: `2 · statementWeight + proofWeight` at most
  their sizes and `12694`;
* a decoding's records: at most `2^24 + 2^23` within the bounds a correct guest gives
  (`DecodingBounds`, **`decodingBounds`**): the decoding comes from a valid execution, so it is a
  witness of the node relation, with at most `16` children whose proofs the verifier accepts and a
  matrix of at most `1024` rows; the guest bounds the claims of its statements by `2^20` and its
  batching hints by `log₂ |bytecode| ≤ 34` rounds.

A node's statement and proof are the root's, at level `0`, or a child's of a decoding in the tree,
of at most `2^20` claims and a proof of size at most `acceptedProofSize`; only the first of the
tree's nodes is at level `0`. So on the first `k` nodes of the tree the weight is at most three
times the output's size, `12` and `7 · 2^22` a node (**`treeRecords_weight_le`**).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Recursion.ErasureTree

@[expose] public section

/-! ## Sizes -/

theorem sz_list_ge' {α : Type} [MachineEncoding α] (b : ℕ) (h : ∀ a : α, b ≤ sz a) :
    ∀ l : List α, (b + 1) * l.length + 1 ≤ sz l
  | [] => by simp [sz]; rfl
  | a :: l => by
    rw [sz_cons, List.length_cons]
    have := h a
    have := sz_list_ge' b h l
    nlinarith

theorem sz_le_of_mem {α : Type} [MachineEncoding α] {a : α} :
    ∀ {l : List α}, a ∈ l → sz a + 1 ≤ sz l
  | _ :: l, .head _ => by rw [sz_cons]; have := one_le_sz l; omega
  | b :: l, .tail _ h => by rw [sz_cons]; have := sz_le_of_mem h; omega

theorem sz_proof (π : Proof) : sz π = sz π.stream + sz π.openings + 1 := by
  show (MachineValue.constructor 0 [encodeValue π.stream, encodeValue π.openings]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

theorem sz_opening (o : Opening) : sz o = sz o.leafIndex + sz o.leaf + sz o.path + 1 := by
  show (MachineValue.constructor 0 [encodeValue o.leafIndex, encodeValue o.leaf,
    encodeValue o.path]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

theorem sz_bytecodeClaim (c : BytecodeClaim) :
    sz c = sz c.bytecodePoint + sz c.bytecodeValue + 1 := by
  show (MachineValue.constructor 0 [encodeValue c.bytecodePoint, encodeValue c.bytecodeValue]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

theorem sz_child (c : Child) : sz c = sz c.statement + sz c.freshClaim + sz c.proof + 1 := by
  show (MachineValue.constructor 0 [encodeValue c.statement, encodeValue c.freshClaim,
    encodeValue c.proof]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

theorem sz_hints (h : BatchingHints) :
    sz h = sz h.sumcheckMessages + sz h.finalBytecodeValue + 1 := by
  show (MachineValue.constructor 0 [encodeValue h.sumcheckMessages,
    encodeValue h.finalBytecodeValue]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

theorem sz_witness (w : NodeWitness) :
    sz w = sz w.children + sz w.xmssSignatures + sz w.sphincsSignatures + sz w.daMatrix +
      sz w.batchingHints + 1 := by
  show (MachineValue.constructor 0 [encodeValue w.children, encodeValue w.xmssSignatures,
    encodeValue w.sphincsSignatures, encodeValue w.daMatrix, encodeValue w.batchingHints]).size = _
  simp only [MachineValue.size, MachineValue.sizeList, sz]
  omega

/-! ## Weights against sizes -/

theorem inputsWeight_le_sz (l : List Bytes) : 2 * inputsWeight l + 2 ≤ 3 * sz l := by
  induction l with
  | nil => simp [inputsWeight, sz]; decide
  | cons x l ih =>
    have hx := sz_list_ge' 1 (fun b : UInt8 ↦ (sz_UInt8 b).ge) x
    simp only [inputsWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [sz_cons]
    omega

theorem statementWeight_le_sz (s : NodeStatement) : 2 * statementWeight s ≤ sz s + 20 := by
  have := claims_mul_le_sz s
  unfold statementWeight
  omega

theorem openingsWeight_le_sz (phase : List Opening) : openingsWeight phase + 1 ≤ sz phase := by
  induction phase with
  | nil => simp [openingsWeight, sz]; rfl
  | cons o os ih =>
    have hl := sz_list_ge' 1 (fun k : K ↦ (sz_K k).ge) o.leaf
    have hp := sz_list_ge' 5 (fun d : Digest ↦ (sz_digest d).ge) o.path
    have hi := one_le_sz o.leafIndex
    have ho := sz_opening o
    simp only [openingsWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [sz_cons]
    omega

theorem phasesWeight_le_sz (phases : List (List Opening)) : phasesWeight phases + 1 ≤ sz phases := by
  induction phases with
  | nil => simp [phasesWeight, sz]; rfl
  | cons ph phs ih =>
    have := openingsWeight_le_sz ph
    simp only [phasesWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [sz_cons]
    omega

theorem proofWeight_le_sz (π : Proof) : proofWeight π ≤ sz π + 12674 := by
  have := phasesWeight_le_sz π.openings
  have hs := one_le_sz π.stream
  rw [proofWeight_eq, sz_proof]
  omega

/-- **A statement and a proof, the statement named twice**: within their sizes and `12694`. -/
theorem pairWeight_le_sz (s : NodeStatement) (π : Proof) :
    2 * statementWeight s + 1 + proofWeight π ≤ sz s + sz π + 12695 := by
  have := statementWeight_le_sz s
  have := proofWeight_le_sz π
  omega

theorem childrenWeight_le_sz (children : List Child) : childrenWeight children ≤ sz children := by
  induction children with
  | nil => simp [childrenWeight]
  | cons c cs ih =>
    have h1 := claims_mul_le_sz c.statement
    have h2 := sz_statement c.statement
    have h3 := sz_list_ge' 4 (fun e : E ↦ (sz_E e).ge) c.freshClaim.bytecodePoint
    have h3' := sz_list_ge' 4 (fun e : E ↦ (sz_E e).ge) c.statement.deferredClaim.bytecodePoint
    have h4 := sz_bytecodeClaim c.freshClaim
    have h5 := sz_child c
    have h6 := one_le_sz c.proof
    have h7 := sz_digest c.statement.claims.daDigest
    have h8 := sz_E c.statement.deferredClaim.bytecodeValue
    have h9 := sz_E c.freshClaim.bytecodeValue
    have hx := one_le_sz c.statement.claims.xmss
    have hs := one_le_sz c.statement.claims.sphincs
    simp only [childrenWeight, List.map_cons, List.sum_cons, statementWeight] at ih ⊢
    rw [sz_cons]
    omega

theorem messages_le_sz (h : BatchingHints) : 2 * h.sumcheckMessages.length ≤ sz h := by
  have := sz_list_ge' 8 (fun p : E × E ↦ by rw [sz_pair, sz_E, sz_E]; omega) h.sumcheckMessages
  rw [sz_hints]
  omega

/-! ## The output's parts -/

theorem shrink_UInt8 (v : MachineValue) (b : UInt8) (_h : decodeValue v = some b) :
    sz b ≤ v.size := by
  rw [sz_UInt8]; exact one_le_size v

/-- **The list, the root statement and the root proof are together smaller than the output.** -/
theorem sz_output_le (v : MachineValue) (o : TreeOutput) (h : decodeValue v = some o) :
    sz o.list + sz o.statement + sz o.proof ≤ v.size := by
  unfold decodeValue instMachineDecodingTreeOutput at h
  dsimp only at h
  split at h
  · next s c p l d =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨st, hst, k, -, π, hπ, L, hL, r, hr, rfl⟩ := h
    have h1 := shrink_statement s st hst
    have h2 := shrink_proof p π hπ
    have h3 := shrink_list (shrink_list shrink_UInt8) l L hL
    simp only [MachineValue.size, MachineValue.sizeList]
    omega
  · cases h

/-! ## The nodes of a tree -/

variable {decode : NodeStatement → ℕ → Proof → Option SaltedDecoding}

theorem extractNodes_level_le : ∀ {depth level : ℕ} {s : NodeStatement} {n : ℕ} {π : Proof}
    {m : TreeNode}, m ∈ extractNodes decode level depth s n π → level ≤ m.level
  | 0, level, s, n, π, m, h => by
    simp only [extractNodes, List.mem_singleton] at h
    subst h; exact le_rfl
  | depth + 1, level, s, n, π, m, h => by
    simp only [extractNodes, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · split at h
      · obtain ⟨child, -, hc⟩ := List.mem_flatMap.mp h
        exact (Nat.le_succ level).trans (extractNodes_level_le hc)
      · simp at h

/-- **Only the root is at the root's level**: the tree is its root followed by nodes below it. -/
theorem extractNodes_eq_root_cons (level depth : ℕ) (s : NodeStatement) (n : ℕ) (π : Proof) :
    ∃ rest, extractNodes decode level depth s n π = ⟨level, s, n, π, decode s n π⟩ :: rest ∧
      ∀ m ∈ rest, level < m.level := by
  cases depth with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ depth =>
    refine ⟨_, rfl, fun m hm ↦ ?_⟩
    split at hm
    · obtain ⟨child, -, hc⟩ := List.mem_flatMap.mp hm
      exact Nat.lt_of_succ_le (extractNodes_level_le hc)
    · simp at hm

/-- **A node is the root, or a child of a decoding in the tree** at a deeper level, with the node
count the decoding gives it. -/
theorem extractNodes_origin : ∀ {depth level : ℕ} {s : NodeStatement} {n : ℕ} {π : Proof}
    {m : TreeNode}, m ∈ extractNodes decode level depth s n π →
      (m.level = level ∧ m.statement = s ∧ m.proof = π) ∨
      (level < m.level ∧ ∃ m' ∈ extractNodes decode level depth s n π, ∃ d,
        m'.decoding = some d ∧ ∃ c ∈ d.witness.children, c.statement = m.statement ∧
          c.proof = m.proof)
  | 0, level, s, n, π, m, h => by
    simp only [extractNodes, List.mem_singleton] at h
    subst h; exact Or.inl ⟨rfl, rfl, rfl⟩
  | depth + 1, level, s, n, π, m, h => by
    simp only [extractNodes, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · split at h
      · next decoding hd =>
        obtain ⟨child, hchild, hc⟩ := List.mem_flatMap.mp h
        have hle := extractNodes_level_le hc
        have hmem : ∀ m' ∈ extractNodes decode (level + 1) depth child.1.statement child.2
            child.1.proof, m' ∈ extractNodes decode level (depth + 1) s n π := fun m' hm ↦ by
          simp only [extractNodes, hd, List.mem_cons]
          exact Or.inr (List.mem_flatMap.mpr ⟨child, hchild, hm⟩)
        refine Or.inr ⟨by omega, ?_⟩
        rcases extractNodes_origin hc with ⟨-, hs, hp⟩ | ⟨-, m', hm, d, hmd, c, hcm, hcs, hcp⟩
        · exact ⟨⟨level, s, n, π, decode s n π⟩, by simp [extractNodes], decoding, hd, child.1,
            (List.of_mem_zip hchild).1, hs.symm, hp.symm⟩
        · exact ⟨m', hmem m' hm, d, hmd, c, hcm, hcs, hcp⟩
      · simp at h

variable (G : SaltedGuest)

/-- **A node's decoding is the decoder's output on an execution.** -/
theorem nodeDecoding_output {seed : Digest} {L : List Bytes} {s : NodeStatement} {n : ℕ}
    {π : Proof} {d : SaltedDecoding} (h : nodeDecodingAt G seed L s n π = some d) :
    ∃ t v, Cost.outputWithin G.decoder G.decoderSizeBound (G.decoderBudget t)
        (Cost.encodeGuestWitnessDecoderInput G.program t) = some v ∧
      Cost.decodeValue v = some d := by
  unfold nodeDecodingAt at h
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v, hv, hd⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨t, v, hv, hd⟩

/-! ## A node's records -/

/-- A node's records' weight: its collision records', its statement's and proof's, its batching
record's and its matrix record's. -/
def nodeWeight (n : TreeNode) : ℕ :=
  ((nodeCollisionRecords n).map CollisionRecord.weight).sum +
    (statementWeight n.statement + proofWeight n.proof) +
    ((nodeBatchings n).map BatchingRecord.weight).sum + ((nodeMatrices n).map MatrixRecord.weight).sum

/-- **The bounds on a decoding** that a correct guest gives: its statement's and every child's
statement's weight at most `2^20 + 44`, at most `16` children, each with its claims' points of at
most `34` coordinates and its proof of size at most `acceptedProofSize`, batching hints of at most
`34` rounds, and a matrix of at most `2^10` rows. -/
def DecodingBounds (d : SaltedDecoding) : Prop :=
  statementWeight d.statement ≤ 2 ^ 20 + 44 ∧ d.witness.children.length ≤ 16 ∧
    (∀ c ∈ d.witness.children, statementWeight c.statement ≤ 2 ^ 20 + 44 ∧
      c.freshClaim.bytecodePoint.length ≤ 34 ∧ c.statement.deferredClaim.bytecodePoint.length ≤ 34 ∧
      sz c.proof ≤ NodeExtractor.acceptedProofSize) ∧
    d.witness.batchingHints.sumcheckMessages.length ≤ 34 ∧
    ∀ opened ∈ d.witness.daMatrix, opened.2.rows.length ≤ 2 ^ 10

/-- **A node's decoding is within the bounds**, for a correct guest: the decoding comes from a
valid execution, so knowledge soundness makes it a witness of the node relation, which gives the
children, their shapes and proofs, and the matrix; the guest's bounds give the claims and the
hints. -/
theorem decodingBounds (hG : G.Correct) {seed : Digest} {L : List Bytes} {s : NodeStatement}
    {n : ℕ} {π : Proof} {d : SaltedDecoding} (h : nodeDecodingAt G seed L s n π = some d) :
    DecodingBounds d := by
  unfold nodeDecodingAt at h
  rcases ht : nodeExecutionAt G seed L s n π with _ | t
  · rw [ht] at h; cases h
  rw [ht, Option.bind_some] at h
  have hv : SecondDigest.ValidExecution₂ G.program (nodeInputAt seed s n) t :=
    extractE_valid₂ (by unfold nodeExecutionAt at ht; exact ht)
  obtain ⟨dec, hout, hexp⟩ := hG.knowledgeSound _ t hv
  dsimp only at h
  rw [hout, Option.bind_some, Cost.decodeValue_encodeValue, Option.some.injEq] at h
  subst h
  obtain ⟨-, hclaims⟩ := hG.decodesWithin _ t hv
  obtain ⟨hown, hchildren⟩ := hclaims dec hout
  have hhints := hG.hintsWithinRounds _ t hv dec hout
  obtain ⟨-, -, hrel, h16⟩ := hexp
  obtain ⟨-, hda, hch, hbat, hcnt⟩ := hrel
  have hlog := ErasureTree.log2_bytecode_le G
  have hshape := saltedBatched_shape hbat
  unfold DeferredClaim.HasBytecodeShape at hshape
  refine ⟨?_, h16, fun c hc ↦ ?_, by omega, fun opened ho ↦ ?_⟩
  · unfold statementWeight
    omega
  · obtain ⟨k, hk⟩ := exists_zip_of_mem (by rw [hcnt.1]) hc
    obtain ⟨hcs, hacc⟩ := hch c k hk
    unfold DeferredClaim.HasBytecodeShape at hcs
    have hf := verifyDeferredWithHash_shaped hacc
    have hcl := hchildren c hc
    refine ⟨?_, by omega, by omega, NodeExtractor.acceptedWithin G _ _ _ _ hacc⟩
    unfold statementWeight
    omega
  · unfold SaltedDaDigestHeld at hda
    rcases hm : dec.witness.daMatrix with _ | ⟨claim, matrix⟩
    · rw [hm] at ho; cases ho
    · rw [hm] at ho hda
      cases ho
      exact hda.2.2.1

/-- **A decoding's records within its bounds**: at most `2^24 + 2^23` besides the node's own
statement and proof. -/
theorem nodeWeight_le (n : TreeNode) (hd : ∀ d, n.decoding = some d → DecodingBounds d) :
    nodeWeight n ≤ 2 * statementWeight n.statement + 1 + proofWeight n.proof + (2 ^ 24 + 2 ^ 23) := by
  unfold nodeWeight nodeCollisionRecords nodeBatchings nodeMatrices
  rcases hn : n.decoding with _ | d
  · simp [CollisionRecord.weight]
    omega
  · obtain ⟨hst, h16, hch, hhints, hrows⟩ := hd d hn
    have hcw : childrenWeight d.witness.children ≤ d.witness.children.length * (2 ^ 20 + 124) := by
      unfold childrenWeight
      have := sum_map_le (l := d.witness.children)
        (f := fun child ↦ statementWeight child.statement + child.freshClaim.bytecodePoint.length +
          child.statement.deferredClaim.bytecodePoint.length + 12) (g := fun _ ↦ 2 ^ 20 + 124)
        (fun c hc ↦ by obtain ⟨h1, h2, h3, -⟩ := hch c hc; omega)
      rwa [List.map_const', List.sum_replicate, smul_eq_mul] at this
    have hcw' : childrenWeight d.witness.children ≤ 16 * (2 ^ 20 + 124) :=
      hcw.trans (Nat.mul_le_mul_right _ h16)
    rcases hm : d.witness.daMatrix with _ | ⟨claim, matrix⟩
    · simp only [hm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        CollisionRecord.weight, batchingRecord_weight_eq]
      omega
    · have hr := hrows (claim, matrix) (by rw [hm]; rfl)
      simp only [hm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        CollisionRecord.weight, batchingRecord_weight_eq, MatrixRecord.weight]
      simp only at hr
      omega

/-! ## The tree's records -/

theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_map_le_one {α : Type} (P : α → Prop) [DecidablePred P] (X : ℕ) :
    ∀ l : List α, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, P a → P b → a = b) →
      (l.map fun a ↦ if P a then X else 0).sum ≤ X
  | [], _, _ => by simp
  | a :: l, hn, hu => by
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    by_cases hP : P a
    · have h0 : (l.map fun b ↦ if P b then X else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        have : ¬ P b := fun hPb ↦ ha (hu a List.mem_cons_self b (List.mem_cons_of_mem a hb) hP hPb ▸ hb)
        simp [this]
      simp [hP, h0]
    · simp only [hP, ↓reduceIte, Nat.zero_add]
      exact sum_map_le_one P X l hl fun x hx y hy ↦ hu x (List.mem_cons_of_mem a hx) y
        (List.mem_cons_of_mem a hy)

/-- **The records of the tree's first `k` nodes weigh at most three times the output's size, `12`
and `10 · 2^22` a node**, for a correct guest. -/
theorem treeRecords_weight_le (hG : G.Correct) (salt : Salt) {v : MachineValue} {o : TreeOutput}
    (hv : decodeValue v = some o) (depth k : ℕ) :
    (treeRecords (seedOfSalt G.program salt) o
        ((saltedTree G (seedOfSalt G.program salt) depth o).take k)).weight ≤
      3 * v.size + 12 + k * (10 * 2 ^ 22) := by
  classical
  set seed := seedOfSalt G.program salt
  set tree := saltedTree G seed depth o
  set distinct := tree.take k
  have hlen : distinct.length ≤ k := List.length_take_le _ _
  have hmem : ∀ n ∈ distinct, n ∈ tree := fun n hn ↦ List.mem_of_mem_take hn
  have hdec : ∀ n ∈ tree, ∀ d, n.decoding = some d → DecodingBounds d := by
    intro n hn d hd
    rw [decoding_of_mem_extractNodes hn] at hd
    exact decodingBounds G hG hd
  have hown : ∀ n ∈ tree, 2 * statementWeight n.statement + 1 + proofWeight n.proof ≤
      2 ^ 21 + 732000 + (if n.level = 0 then sz o.statement + sz o.proof else 0) := by
    intro n hn
    rcases extractNodes_origin hn with ⟨hl, hs, hπ⟩ | ⟨hl, m, hm, d, hmd, c, hc, hcs, hcp⟩
    · have hp := pairWeight_le_sz n.statement n.proof
      simp only [hl, ↓reduceIte, ← hs, ← hπ]
      omega
    · simp only [show n.level ≠ 0 by omega, ↓reduceIte, Nat.add_zero]
      obtain ⟨hst, hsz⟩ : statementWeight c.statement ≤ 2 ^ 20 + 44 ∧
          sz c.proof ≤ NodeExtractor.acceptedProofSize := by
        obtain ⟨-, -, hch, -⟩ := hdec m hm d hmd
        obtain ⟨h1, -, -, h4⟩ := hch c hc
        exact ⟨h1, h4⟩
      have hpw := proofWeight_le_sz c.proof
      rw [NodeExtractor.acceptedProofSize_eq] at hsz
      rw [← hcs, ← hcp]
      omega
  have hnode : ∀ n ∈ distinct, nodeWeight n ≤ 7 * 2 ^ 22 +
      (if n.level = 0 then sz o.statement + sz o.proof else 0) := by
    intro n hn
    have h1 := nodeWeight_le n (hdec n (hmem n hn))
    have h2 := hown n (hmem n hn)
    omega
  have hroot : (distinct.map fun n ↦ if n.level = 0 then sz o.statement + sz o.proof else 0).sum ≤
      sz o.statement + sz o.proof := by
    obtain ⟨rest, hT, hrest⟩ := extractNodes_eq_root_cons (decode := nodeDecodingAt G seed o.list)
      0 depth o.statement o.nodeCount o.proof
    have hT' : tree = _ := hT
    have hz : ∀ j, ((rest.take j).map fun n ↦
        if n.level = 0 then sz o.statement + sz o.proof else 0).sum = 0 := fun j ↦
      List.sum_eq_zero fun x hx ↦ by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
        have := hrest m (List.mem_of_mem_take hm)
        simp [show m.level ≠ 0 by omega]
    show ((tree.take k).map _).sum ≤ _
    rw [hT']
    cases k with
    | zero => simp
    | succ j =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, hz j]
      split <;> omega
  have hsum : (distinct.map nodeWeight).sum ≤ distinct.length * (7 * 2 ^ 22) +
      (sz o.statement + sz o.proof) := by
    have := sum_map_le (l := distinct) hnode
    have hsplit : (distinct.map fun n ↦ 7 * 2 ^ 22 +
        (if n.level = 0 then sz o.statement + sz o.proof else 0)).sum =
        distinct.length * (7 * 2 ^ 22) +
          (distinct.map fun n ↦ if n.level = 0 then sz o.statement + sz o.proof else 0).sum := by
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have hweight : (treeRecords seed o distinct).weight ≤
      2 * inputsWeight (treeProofInputs seed distinct ++ o.list) + 12 +
        (distinct.map nodeWeight).sum := by
    have hflat : ∀ (f : TreeNode → List CollisionRecord),
        ((distinct.flatMap f).map CollisionRecord.weight).sum =
          (distinct.map fun n ↦ ((f n).map CollisionRecord.weight).sum).sum :=
      fun f ↦ sum_map_flatMap distinct f CollisionRecord.weight
    have hb := sum_map_flatMap distinct nodeBatchings BatchingRecord.weight
    have hm := sum_map_flatMap distinct nodeMatrices MatrixRecord.weight
    have hn : (distinct.map nodeWeight).sum =
        (distinct.map fun n ↦ ((nodeCollisionRecords n).map CollisionRecord.weight).sum).sum +
          (distinct.map fun n ↦ statementWeight n.statement + proofWeight n.proof).sum +
          (distinct.map fun n ↦ ((nodeBatchings n).map BatchingRecord.weight).sum).sum +
          (distinct.map fun n ↦ ((nodeMatrices n).map MatrixRecord.weight).sum).sum := by
      clear_value distinct
      clear hmem hdec hown hnode hroot hsum hlen hflat hb hm
      induction distinct with
      | nil => simp
      | cons n l ih => simp only [List.map_cons, List.sum_cons, ih, nodeWeight]; ring
    have hpairs : ((distinct.map fun n ↦ (n.statement, n.nodeCount, n.proof)).map
        fun p ↦ statementWeight p.1 + proofWeight p.2.2).sum =
        (distinct.map fun n ↦ statementWeight n.statement + proofWeight n.proof).sum := by
      rw [List.map_map]; rfl
    rcases hr : o.daRoot with _ | root
    · simp only [Records.weight, treeRecords, hr, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_nil, List.sum_nil, CollisionRecord.weight,
        hflat, hb, hm, hpairs]
      omega
    · simp only [Records.weight, treeRecords, hr, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_nil, List.sum_nil, List.cons_append, CollisionRecord.weight,
        hflat, hb, hm, hpairs]
      omega
  have hout := sz_output_le v o hv
  have hin := inputsWeight_le_sz o.list
  have hpi : inputsWeight (treeProofInputs seed distinct) ≤ distinct.length * (3 * 2 ^ 21) :=
    inputsWeight_flatMap_le (fun n : TreeNode ↦ proofInputs seed n.proof) (3 * 2 ^ 21) distinct
      fun n _ ↦ inputsWeight_proofInputs_le seed n.proof
  rw [inputsWeight_append] at hweight
  have hl : distinct.length * (10 * 2 ^ 22) ≤ k * (10 * 2 ^ 22) := Nat.mul_le_mul_right _ hlen
  omega

end
end Recursion.Salted
