/-
  Recursion.Bounded.Weight

  The weight of a tree's records against the sizes of the adversary's output and of the decodings.
-/

module

public import Recursion.Bounded.Evaluations
public import Recursion.Bounded.Tree
public import Recursion.ErasureTree.Sizes
public import RecursionStatement.Salted.TreeProgram
public import Recursion.NodeExtractor.Accepted
public import Recursion.ErasureTree.Bytecode
public import Recursion.ErasureTree.DecodeRun

/-!
# The weight of a tree's records

The records of a tree output `o` and of a list of distinct nodes of its tree (`treeRecords`) name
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
of at most `2^20` claims and a proof of size at most `acceptedProofSize`. So on a tree of at most
`proofs` distinct nodes the weight is at most three times the output's size, `12` and `2^25` a node
(**`treeRecords_weight_le`**).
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

theorem sz_decoding (d : SeedStatementAndWitness) :
    sz d = sz d.seed + sz d.statement + sz d.witness + 1 := by
  show (MachineValue.constructor 0 [encodeValue d.seed, encodeValue d.statement,
    encodeValue d.witness]).size = _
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
  · next s p l d =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨st, hst, π, hπ, L, hL, r, hr, rfl⟩ := h
    have h1 := shrink_statement s st hst
    have h2 := shrink_proof p π hπ
    have h3 := shrink_list (shrink_list shrink_UInt8) l L hL
    simp only [MachineValue.size, MachineValue.sizeList]
    omega
  · cases h

/-! ## The nodes of a tree -/

variable {decode : NodeStatement → Proof → Option SeedStatementAndWitness}

theorem extractNodes_decoding : ∀ {depth level : ℕ} {s : NodeStatement} {π : Proof} {n : TreeNode},
    n ∈ extractNodes decode level depth s π → n.decoding = decode n.statement n.proof
  | 0, level, s, π, n, h => by
    simp only [extractNodes, List.mem_singleton] at h
    subst h; rfl
  | depth + 1, level, s, π, n, h => by
    simp only [extractNodes, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · split at h
      · obtain ⟨child, -, hc⟩ := List.mem_flatMap.mp h
        exact extractNodes_decoding hc
      · simp at h

/-- **A node is the root, or a child of a decoding in the tree** at a deeper level. -/
theorem extractNodes_origin : ∀ {depth level : ℕ} {s : NodeStatement} {π : Proof} {n : TreeNode},
    n ∈ extractNodes decode level depth s π →
      (n.level = level ∧ n.statement = s ∧ n.proof = π) ∨
      (level < n.level ∧ ∃ m ∈ extractNodes decode level depth s π, ∃ d, m.decoding = some d ∧
        ∃ c ∈ d.witness.children, c.statement = n.statement ∧ c.proof = n.proof)
  | 0, level, s, π, n, h => by
    simp only [extractNodes, List.mem_singleton] at h
    subst h; exact Or.inl ⟨rfl, rfl, rfl⟩
  | depth + 1, level, s, π, n, h => by
    simp only [extractNodes, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · split at h
      · next decoding hd =>
        obtain ⟨child, hchild, hc⟩ := List.mem_flatMap.mp h
        have hle := extractNodes_level_le hc
        have hmem : ∀ m ∈ extractNodes decode (level + 1) depth child.statement child.proof,
            m ∈ extractNodes decode level (depth + 1) s π := fun m hm ↦ by
          simp only [extractNodes, hd, List.mem_cons]
          exact Or.inr (List.mem_flatMap.mpr ⟨child, hchild, hm⟩)
        refine Or.inr ⟨by omega, ?_⟩
        rcases extractNodes_origin hc with ⟨-, hs, hp⟩ | ⟨-, m, hm, d, hmd, c, hcm, hcs, hcp⟩
        · exact ⟨⟨level, s, π, decode s π⟩, by simp [extractNodes], decoding, hd, child, hchild,
            hs.symm, hp.symm⟩
        · exact ⟨m, hmem m hm, d, hmd, c, hcm, hcs, hcp⟩
      · simp at h

variable (G : SaltedGuest)

/-- **A node's decoding is the decoder's output on an execution.** -/
theorem nodeDecoding_output {seed : Digest} {L : List Bytes} {s : NodeStatement} {π : Proof}
    {d : SeedStatementAndWitness} (h : nodeDecodingAt G seed L s π = some d) :
    ∃ t v, Cost.outputWithin G.decoder G.decoderSizeBound (G.decoderBudget t)
        (Cost.encodeGuestWitnessDecoderInput G.program t) = some v ∧
      Cost.decodeDecoded v = some d := by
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
def DecodingBounds (d : SeedStatementAndWitness) : Prop :=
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
    {π : Proof} {d : SeedStatementAndWitness} (h : nodeDecodingAt G seed L s π = some d) :
    DecodingBounds d := by
  unfold nodeDecodingAt at h
  rcases ht : nodeExecutionAt G seed L s π with _ | t
  · rw [ht] at h; cases h
  rw [ht, Option.bind_some] at h
  have hv : SecondDigest.ValidExecution₂ G.program (nodeInputAt seed s) t :=
    extractE_valid₂ (by unfold nodeExecutionAt at ht; exact ht)
  obtain ⟨dec, hout, hexp⟩ := hG.knowledgeSound _ t hv
  dsimp only at h
  rw [hout, Option.bind_some, decodeDecoded_enc, Option.some.injEq] at h
  subst h
  obtain ⟨-, hclaims⟩ := hG.decodesWithin _ t hv
  obtain ⟨hown, hchildren⟩ := hclaims dec hout
  have hhints := hG.hintsWithinRounds _ t hv dec hout
  obtain ⟨-, -, hrel, h16⟩ := hexp
  obtain ⟨-, hda, hch, hbat⟩ := hrel
  have hlog := ErasureTree.log2_bytecode_le G
  have hshape := saltedBatched_shape hbat
  unfold DeferredClaim.HasBytecodeShape at hshape
  refine ⟨?_, h16, fun c hc ↦ ?_, by omega, fun opened ho ↦ ?_⟩
  · unfold statementWeight
    omega
  · obtain ⟨hcs, hacc⟩ := hch c hc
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

/-- **The records of a tree's distinct nodes weigh at most three times the output's size, `12`
and `2^25` a node**, for a correct guest. -/
theorem treeRecords_weight_le (hG : G.Correct) (salt : Salt) {v : MachineValue} {o : TreeOutput}
    (hv : decodeValue v = some o) (proofs : ℕ) {distinct : List TreeNode}
    (hdist : DistinctNodes (saltedTree G (seedOfSalt G.program salt) proofs o) distinct)
    (hlen : distinct.length ≤ proofs) :
    (treeRecords o distinct).weight ≤ 3 * v.size + 12 + proofs * 2 ^ 25 := by
  classical
  set seed := seedOfSalt G.program salt
  set tree := saltedTree G seed proofs o
  have hmem : ∀ n ∈ distinct, n ∈ tree := fun n hn ↦ (hdist.2 n).mp hn
  have hdec : ∀ n ∈ tree, ∀ d, n.decoding = some d → DecodingBounds d := by
    intro n hn d hd
    rw [extractNodes_decoding hn] at hd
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
  have hnode : ∀ n ∈ distinct, nodeWeight n ≤ 2 ^ 25 +
      (if n.level = 0 then sz o.statement + sz o.proof else 0) := by
    intro n hn
    have h1 := nodeWeight_le n (hdec n (hmem n hn))
    have h2 := hown n (hmem n hn)
    omega
  have hroot : (distinct.map fun n ↦ if n.level = 0 then sz o.statement + sz o.proof else 0).sum ≤
      sz o.statement + sz o.proof := by
    refine sum_map_le_one (fun n : TreeNode ↦ n.level = 0) _ distinct hdist.1 ?_
    intro a ha b hb hal hbl
    have hda := extractNodes_decoding (hmem a ha)
    have hdb := extractNodes_decoding (hmem b hb)
    rcases extractNodes_origin (hmem a ha) with ⟨-, has, hap⟩ | ⟨hl, -⟩
    · rcases extractNodes_origin (hmem b hb) with ⟨-, hbs, hbp⟩ | ⟨hl, -⟩
      · cases a; cases b
        simp only at hal hbl has hap hbs hbp hda hdb
        subst hal hbl has hap hbs hbp
        rw [hda, hdb]
      · omega
    · omega
  have hsum : (distinct.map nodeWeight).sum ≤ distinct.length * 2 ^ 25 +
      (sz o.statement + sz o.proof) := by
    have := sum_map_le (l := distinct) hnode
    have hsplit : (distinct.map fun n ↦ 2 ^ 25 +
        (if n.level = 0 then sz o.statement + sz o.proof else 0)).sum =
        distinct.length * 2 ^ 25 +
          (distinct.map fun n ↦ if n.level = 0 then sz o.statement + sz o.proof else 0).sum := by
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have hweight : (treeRecords o distinct).weight ≤ 2 * inputsWeight o.list + 12 +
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
      clear hmem hdec hown hnode hroot hsum hdist hlen hflat hb hm
      induction distinct with
      | nil => simp
      | cons n l ih => simp only [List.map_cons, List.sum_cons, ih, nodeWeight]; ring
    have hpairs : ((distinct.map fun n ↦ (n.statement, n.proof)).map
        fun p ↦ statementWeight p.1 + proofWeight p.2).sum =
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
  have hl : distinct.length * 2 ^ 25 ≤ proofs * 2 ^ 25 := Nat.mul_le_mul_right _ hlen
  omega

end
end Recursion.Salted
