/-
  Recursion.TreeProgram.TreeCost

  The tree extractor's price, from the compiled pieces' bounds.
-/

module

public import Recursion.TreeProgram.Children
public import Recursion.TreeProgram.KeccakCost
public import Recursion.TreeProgram.ExtractorCost
public import Recursion.TreeProgram.DecoderCost

/-!
# The tree extractor's price

In any program holding the compiled tree extractor's bodies, at the guest, its seed and the listed
evaluations of `L`:

* `decodeExecution_cost`: the memory's copy into the decoder's input (`24·2^κ + 12`) and the
  decoder's top (`decTopPrice_le_budget`);
* `nodeDecodingOf_cost`: a node's public input (`nodeInputOf_cost`), the extractor on evaluations
  (`extractorEvaluationsTC_within`, at most `nodeExtractorBudget L`) and the decoder on the
  execution it returns, which is valid, so within `nodeDecoderBudget`;
* **`nodesFrom_cost`**: by induction on the depth, a decoded node having at most `16` children,
  each statement of at most `2^30` claims and `24` deferred cells (`children_bounds`): the root's
  public input at its size, and `maxTreeNodes depth` nodes' budgets less a child's public input;
* `treeExtractorTop_cost`: the seed and the listed evaluations once, then the nodes.
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Protocol.Verifier

public section

variable (P : MachineProgram)

/-! ## A node -/

/-- The memory's copy into the decoder's input: `24·2^κ + 12`. -/
theorem memoryVector_cost (hP : Includes P decodeExecutionC.costDeps) (prog : LeanIsaProgram)
    (t : Execution prog) (hκ : t.logMemorySize ≤ 30) :
    machineCost P Auto.LeanVM.Cost.Decoder.memoryVector.c1095.costIdx
        [encodeValue t.logMemorySize,
          .closure decodeExecutionC.lam0.costIdx [encodeValue prog, encodeValue t]] ≤
      24 * 2 ^ t.logMemorySize + 12 := by
  have hf : ∀ a, RunsApp P (.closure decodeExecutionC.lam0.costIdx [encodeValue prog, encodeValue t])
      [encodeValue a] (encodeValue (t.memory a)) := fun a ↦
    RunsApp.of_spec (decodeExecutionC.lam0.costSpec P (by includes_sub) prog t a)
  rw [Auto.LeanVM.Cost.Decoder.memoryVector.c1095.costEq P (by includes_sub) t.memory _ hf,
    limbs_shift (by omega), limbs_of_lt (by omega : t.logMemorySize < 2 ^ 64), ofFnFrom_length]
  have hn : 2 ^ t.logMemorySize < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h := ofFnFrom_cost P (by includes_sub) hn t.memory _ hf 7 (fun a ↦ by
    simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [decodeExecutionC.lam0.costEq P (by includes_sub)]) 0 (Nat.zero_le _)
  simp only [max_self] at h ⊢
  omega

/-- **The decoder's top on an execution of the guest**, valid and within `nodeDecoderBudget`. -/
theorem decodeExecution_cost (hP : Includes P decodeExecutionC.costDeps) {input : PublicInput}
    {t : Execution Guest.guestProgram} (hv : ValidExecution Guest.guestProgram input t)
    (hb : guestWitnessDecoderBudget t ≤ nodeDecoderBudget) :
    machineCost P decodeExecutionC.costIdx [encodeValue Guest.guestProgram, encodeValue t] ≤
      nodeDecoderBudget + 24 * 2 ^ 30 + 11 := by
  rw [decodeExecutionC.costEq P hP]
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  have h1 := memoryVector_cost P hP Guest.guestProgram t hκ
  have h2 := decTopPrice_le_budget P (by includes_sub) input t hv
  have hp : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  omega

/-- The extractor on the listed evaluations at a node's public input is the node's execution. -/
theorem extractorEvaluationsT_listed (L : List Bytes) (s : NodeStatement) (π : Proof) :
    extractorEvaluationsT Guest.guestProgram (nodeInputOf (seedOf Guest.guestProgram) s)
      (listedEvaluationsOf L) π = nodeExecution L s π := by
  rw [extractorEvaluationsT_eq, seedOf_eq, nodeInputOf_eq, listedEvaluationsOf_eq,
    ← nodeExecution_eq_extractorEvaluations]

/-- The listed evaluations are of at most `512` bytes. -/
theorem length_le_of_mem_listedEvaluationsOf {L : List Bytes} {e : Bytes × Digest}
    (h : e ∈ listedEvaluationsOf L) : e.1.length ≤ 512 := by
  rw [listedEvaluationsOf_eq] at h
  exact length_le_of_mem_shortEvaluations h

/-- **The extractor on the listed evaluations**: within `nodeExtractorBudget L`. -/
theorem extractorEvaluationsTC_le (hP : Includes P extractorEvaluationsTC.costDeps)
    (input : PublicInput) (L : List Bytes) (π : Proof) :
    machineCost P extractorEvaluationsTC.costIdx [encodeValue Guest.guestProgram,
      encodeValue input, encodeValue (listedEvaluationsOf L), encodeValue π] ≤
        nodeExtractorBudget L := by
  have hEv := fun e (he : e ∈ listedEvaluationsOf L) ↦ length_le_of_mem_listedEvaluationsOf he
  have hlen : (listedEvaluationsOf L).length ≤ L.length := by
    rw [listedEvaluationsOf_eq]; exact length_listedEvaluations_le L
  cases ha : afterRoot (bytecodeWords Guest.guestProgram) π with
  | some r =>
    obtain ⟨⟨layout, R⟩, st⟩ := r
    have h := extractorEvaluationsTC_within P hP Guest.guestProgram input _ hEv π layout R st ha
    rw [announcedStackLog_of_afterRoot ha] at h
    have hb := extractorBudget_le (stackLog_le_of_afterRoot ha) hlen
    unfold nodeExtractorBudget
    omega
  | none =>
    have h := extractorEvaluationsTC_cost P hP Guest.guestProgram input _ hEv π
    have hl : afterRootLite (bytecodeWords Guest.guestProgram) π = none := by
      rw [afterRootLite_eq, ha]; rfl
    rw [hl] at h
    dsimp only at h
    have hb : replayPrice Guest.guestProgram.logSize ≤ nodeExtractorBudget L := by
      rw [LeanVM.Guest.guest_logSize]
      unfold replayPrice bytecodeWordsPrice nodeExtractorBudget leanVmKnowledgeExtractorBudget
      have : (2 : ℕ) ^ 82 ≤ 2 ^ max 81 (2 * 30 + 22) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **A node's decoding**: its public input at a statement of at most `N` claims and `M` deferred
cells, the extractor and the decoder. -/
theorem nodeDecodingOf_cost (hP : Includes P nodeDecodingOfC.costDeps) (L : List Bytes)
    (s : NodeStatement) (π : Proof) {N M : ℕ}
    (hN : s.claims.xmss.length + s.claims.sphincs.length ≤ N)
    (hM : s.deferredClaim.cells.length ≤ M) :
    machineCost P nodeDecodingOfC.costIdx [encodeValue Guest.guestProgram,
        encodeValue (seedOf Guest.guestProgram), encodeValue (listedEvaluationsOf L),
        encodeValue s, encodeValue π] ≤
      statementDigestBudget N M + nodeExtractorBudget L + nodeDecoderBudget + 24 * 2 ^ 30 + 34 := by
  rw [nodeDecodingOfC.costEq P hP]
  have h1 := nodeInputOf_cost P (by includes_sub) (seedOf Guest.guestProgram) s hN hM
  have h2 := extractorEvaluationsTC_le P (by includes_sub)
    (nodeInputOf (seedOf Guest.guestProgram) s) L π
  have hf : ∀ t, RunsApp P (.closure nodeDecodingOfC.lam0.costIdx [encodeValue Guest.guestProgram])
      [encodeValue t] (encodeValue (decodeExecution Guest.guestProgram t)) := fun t ↦
    RunsApp.of_spec (nodeDecodingOfC.lam0.costSpec P (by includes_sub) Guest.guestProgram t)
  have h3 := optionMap_cost P (by includes_sub) _ _ hf (nodeDecoderBudget + 24 * 2 ^ 30 + 15)
    (extractorEvaluationsT Guest.guestProgram (nodeInputOf (seedOf Guest.guestProgram) s)
      (listedEvaluationsOf L) π) (fun t ht ↦ by
      rw [extractorEvaluationsT_listed] at ht
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [nodeDecodingOfC.lam0.costEq P (by includes_sub)]
      have := decodeExecution_cost P (by includes_sub) (Extraction.ExtractProofs.extract_valid ht)
        (decoderBudget_le_of_nodeExecution ht)
      omega)
  unfold statementDigestBudget
  omega

/-! ## The tree -/

theorem maxTreeNodes_succ (k : ℕ) : maxTreeNodes (k + 1) = 16 * maxTreeNodes k + 1 := by
  have hm : ∀ n, 15 * maxTreeNodes n + 1 = 16 ^ (n + 1) := fun n ↦ by
    have h1 : 16 ^ (n + 1) % 15 = 1 := by rw [Nat.pow_mod]; norm_num
    have h2 : 1 ≤ 16 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    unfold maxTreeNodes
    omega
  have h1 := hm k
  have h2 := hm (k + 1)
  rw [pow_succ] at h2
  omega

theorem one_le_maxTreeNodes (k : ℕ) : 1 ≤ maxTreeNodes k := by
  induction k with
  | zero => decide
  | succ k _ => rw [maxTreeNodes_succ]; omega

/-- A node's budget without a child's public input. -/
theorem nodeBudget_eq (L : List Bytes) (d : ℕ) :
    nodeBudget L d = statementDigestBudget (2 ^ 30) 24 +
      (nodeExtractorBudget L + nodeDecoderBudget + 24 * 2 ^ 30 + 18 * limbCount d + 600) := by
  unfold nodeBudget; omega

/-- A decoded node's decoding is the decoder's top on a valid execution. -/
theorem valid_of_nodeDecodingOf {L : List Bytes} {s : NodeStatement} {π : Proof}
    {dec : SeedStatementAndWitness}
    (h : nodeDecodingOf Guest.guestProgram (seedOf Guest.guestProgram) (listedEvaluationsOf L) s π =
      some dec) :
    ∃ input t, ValidExecution Guest.guestProgram input t ∧ decodeExecution Guest.guestProgram t = dec := by
  unfold nodeDecodingOf at h
  rw [extractorEvaluationsT_listed] at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, t, Extraction.ExtractProofs.extract_valid ht, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The nodes from a node at `level`, `depth` levels down, in a tree of depth `d`**: the node's
public input at its statement's size and `maxTreeNodes depth` nodes' budgets less a child's public
input. -/
theorem nodesFrom_cost (hP : Includes P nodesFromC.costDeps) (L : List Bytes) (d : ℕ) :
    ∀ depth level (s : NodeStatement) (π : Proof) (acc : List TreeNode) {N M : ℕ},
      level + depth ≤ d → s.claims.xmss.length + s.claims.sphincs.length ≤ N →
      s.deferredClaim.cells.length ≤ M →
      machineCost P nodesFromC.costIdx [encodeValue Guest.guestProgram,
          encodeValue (seedOf Guest.guestProgram), encodeValue (listedEvaluationsOf L),
          encodeValue level, encodeValue depth, encodeValue s, encodeValue π, encodeValue acc] ≤
        statementDigestBudget N M + (nodeBudget L d - statementDigestBudget (2 ^ 30) 24) +
          (maxTreeNodes depth - 1) * nodeBudget L d
  | 0, level, s, π, acc, N, M, _, hN, hM => by
    rw [nodesFromC.costEq P hP]
    have h := nodeDecodingOf_cost P (by includes_sub) L s π hN hM
    have hb := nodeBudget_eq L d
    simp only [limbs_zero, Nat.rec_zero]
    omega
  | k + 1, level, s, π, acc, N, M, hd, hN, hM => by
    rw [nodesFromC.costEq P hP]
    have h := nodeDecodingOf_cost P (by includes_sub) L s π hN hM
    have hb := nodeBudget_eq L d
    have hl : limbCount (k + 1) ≤ limbCount d := limbs_mono (by omega)
    have hmax := maxTreeNodes_succ k
    have hone := one_le_maxTreeNodes k
    dsimp only
    cases hdec : nodeDecodingOf Guest.guestProgram (seedOf Guest.guestProgram)
        (listedEvaluationsOf L) s π with
    | none =>
      dsimp only
      omega
    | some dec =>
      dsimp only
      obtain ⟨input, t, hv, hdt⟩ := valid_of_nodeDecodingOf hdec
      obtain ⟨hn, hc⟩ := children_bounds hv
      rw [hdt] at hn hc
      have hf : ∀ (c : Child) (rest : List TreeNode), RunsApp P
          (.closure nodesFromC.lam0.costIdx [encodeValue k, encodeValue Guest.guestProgram,
            encodeValue (seedOf Guest.guestProgram), encodeValue (listedEvaluationsOf L),
            encodeValue level]) [encodeValue c, encodeValue rest]
          (encodeValue (nodesFrom Guest.guestProgram (seedOf Guest.guestProgram)
            (listedEvaluationsOf L) (level + 1) k c.statement c.proof rest)) := fun c rest ↦
        RunsApp.of_spec (nodesFromC.lam0.costSpec P (by includes_sub) k Guest.guestProgram
          (seedOf Guest.guestProgram) (listedEvaluationsOf L) level c rest)
      have hlv : max (limbCount (level + 1)) (limbCount level) ≤ limbCount d :=
        max_le (limbs_mono (by omega)) (limbs_mono (by omega))
      have hfold := foldr_cost P (by includes_sub) _ _ hf
        (maxTreeNodes k * nodeBudget L d + limbCount d + 17) acc dec.witness.children
        (fun c hcm rest ↦ by
          simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
            List.length_nil]
          rw [nodesFromC.lam0.costEq P (by includes_sub)]
          have ih := nodesFrom_cost hP L d k (level + 1) c.statement c.proof rest
            (by omega) (hc c hcm).1 (hc c hcm).2
          have e : statementDigestBudget (2 ^ 30) 24 +
              (nodeBudget L d - statementDigestBudget (2 ^ 30) 24) = nodeBudget L d := by omega
          have e2 : (maxTreeNodes k - 1) * nodeBudget L d + nodeBudget L d =
              maxTreeNodes k * nodeBudget L d := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hone]
          omega)
      have hm16 : (maxTreeNodes k * nodeBudget L d + limbCount d + 17 + 11) *
          dec.witness.children.length ≤
          16 * maxTreeNodes k * nodeBudget L d + 16 * limbCount d + 448 := by
        have := Nat.mul_le_mul_left (maxTreeNodes k * nodeBudget L d + limbCount d + 17 + 11) hn
        nlinarith
      have e3 : (maxTreeNodes (k + 1) - 1) * nodeBudget L d =
          16 * maxTreeNodes k * nodeBudget L d := by rw [hmax]; simp [Nat.mul_assoc]
      rw [show nodesFromC.lam0.costIdx = 1100 from rfl] at hfold
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The tree extractor's top**: the seed, the listed evaluations, the nodes. -/
theorem treeExtractorTop_cost (hP : Includes P treeExtractorTopC.costDeps) (L : List Bytes)
    (d : ℕ) (s : NodeStatement) (π : Proof) :
    machineCost P treeExtractorTopC.costIdx [encodeValue Guest.guestProgram, encodeValue L,
        encodeValue d, encodeValue s, encodeValue π] + 13 ≤ treeExtractorBudget L d s := by
  rw [treeExtractorTopC.costEq P hP]
  have h1 := seedOf_cost P (by includes_sub) Guest.guestProgram
  rw [LeanVM.Guest.guest_logSize] at h1
  have h2 := listedEvaluationsOf_cost P (by includes_sub) L
  have h3 := nodesFrom_cost P (by includes_sub) L d d 0 s π [] (by omega) le_rfl le_rfl
  have hb := nodeBudget_eq L d
  have hone := one_le_maxTreeNodes d
  have e : (maxTreeNodes d - 1) * nodeBudget L d + nodeBudget L d =
      maxTreeNodes d * nodeBudget L d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hone]
  unfold treeExtractorBudget seedBudget listedEvaluationsBudget
  unfold bytecodeWordsPrice at h1
  norm_num at h1
  omega

end

end Recursion.TreeProgram
