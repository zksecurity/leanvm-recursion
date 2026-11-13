/-
  Recursion.Cost

  The tree extractor's running time, for any decoder program with leanVM's guest soundness.
-/

module

public import RecursionStatement.Cost
public import Recursion.Tree
public import LeanVM.Cost.EvaluationsExtractor

/-!
# The tree extractor's running time, proved

* **The extraction is a run** (`nodeExtractionRun_eq`): leanVM's extractor entered after the
  transcript's replay (`Extraction.Fast.extractorEvaluations`) on the listed evaluations is
  `nodeExecution` (leanVM's `extractorEvaluations_shortEvaluations`), and its compiled program
  computes it within leanVM's extractor budget at the stack `afterRoot` reads and the evaluations'
  count (`evaluationsExtractor_output_of_le`), at most `nodeExtractorBudget`: the stack has at most
  `2^30` rows and the evaluations are at most the list.
* **The decoder's budget** (`decoderBudget_le_of_nodeExecution`): an execution leanVM's extractor
  returns takes at most `2^35` steps (`extractorEvaluations_steps`) and is valid, so its memory
  has at most `2^30` words.
* **The node count** (`length_treeNodes`): by induction on the depth, with at most `16` children
  at every decoded node (`explains_of_nodeDecoding`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node

public section

variable {D : Cost.MachineProgram}

/-! ## The extractor's run -/

theorem log2_le_log2 {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-- leanVM's extractor budget grows with the stack size and the count. -/
theorem extractorBudget_le {a b N M : ℕ} (hab : a ≤ b) (hNM : N ≤ M) :
    Cost.leanVmKnowledgeExtractorBudget a N ≤ Cost.leanVmKnowledgeExtractorBudget b M := by
  unfold Cost.leanVmKnowledgeExtractorBudget
  have hl := log2_le_log2 (show N + 2 ≤ M + 2 by omega)
  gcongr

/-- The listed evaluations are at most the list. -/
theorem length_listedEvaluations_le (L : List Bytes) : (listedEvaluations L).length ≤ L.length := by
  unfold listedEvaluations Extraction.Fast.shortEvaluations Extraction.answerPairs
  exact (List.length_filterMap_le _ _).trans (List.length_filter_le _ _)

/-- A node's execution is leanVM's extractor on the listed evaluations. -/
theorem nodeExecution_eq_extractorEvaluations (L : List Bytes) (s : NodeStatement) (π : Proof) :
    nodeExecution L s π = Extraction.Fast.extractorEvaluations Guest.guestProgram (nodeInput s)
      (listedEvaluations L) π :=
  (Cost.extractorEvaluations_shortEvaluations _ _ _ _ _).symm

/-- **A node's extraction is a run of leanVM's compiled extractor on evaluations**, within
`nodeExtractorBudget`. -/
theorem nodeExtractionRun_eq (L : List Bytes) (s : NodeStatement) (π : Proof) :
    nodeExtractionRun Cost.compiledEvaluationsExtractor L s π = nodeExecution L s π := by
  rw [nodeExecution_eq_extractorEvaluations]
  exact Cost.evaluationsExtractor_output_of_le _ _ _
    (fun _ he ↦ Cost.length_le_of_mem_shortEvaluations he) π fun _ _ _ ha ↦
      extractorBudget_le (Cost.stackLog_le_of_afterRoot ha) (length_listedEvaluations_le L)

/-! ## The decoder's run -/

/-- leanVM's decoder budget at most `2^35` steps and a memory of at most `2^30` words. -/
theorem decoderBudget_le {t : Execution Guest.guestProgram} (hs : t.stepCount ≤ 2 ^ 35)
    (hκ : t.logMemorySize ≤ 30) : guestWitnessDecoderBudget t ≤ nodeDecoderBudget := by
  have hlt : t.stepCount + 1 < 2 ^ 36 := by
    have : (2 : ℕ) ^ 36 = 2 ^ 35 * 2 := by norm_num
    omega
  have hl : Nat.log2 (t.stepCount + 1) ≤ 35 :=
    Nat.lt_succ_iff.1 ((Nat.log2_lt (by omega)).2 hlt)
  have hp : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  unfold guestWitnessDecoderBudget nodeDecoderBudget
  gcongr

/-- **An execution leanVM's extractor returns at a node is within the decoder's node budget**: at
most `2^35` steps, and valid, so with a memory of at most `2^30` words. -/
theorem decoderBudget_le_of_nodeExecution {L : List Bytes} {s : NodeStatement} {π : Proof}
    {t : Execution Guest.guestProgram} (h : nodeExecution L s π = some t) :
    guestWitnessDecoderBudget t ≤ nodeDecoderBudget :=
  decoderBudget_le
    (Cost.extractorEvaluations_steps (by rw [← nodeExecution_eq_extractorEvaluations]; exact h))
    (Extraction.ExtractProofs.extract_valid h).1.2.1

/-! ## The tree -/

theorem mul_sum_le {α : Type} (l : List α) (f : α → ℕ) {c : ℕ} (h : ∀ x ∈ l, 15 * f x ≤ c) :
    15 * (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have hl := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **A tree of depth `depth` has at most `(16^(depth+1) − 1)/15` nodes**, written without the
division: every decoded node has at most `16` children (guest soundness). -/
theorem length_treeNodes (hG : GuestKnowledgeSoundness D) (L : List Bytes) :
    ∀ level depth (s : NodeStatement) (π : Proof),
      15 * (treeNodes D L level depth s π).length + 1 ≤ 16 ^ (depth + 1)
  | level, 0, s, π => by simp [treeNodes]
  | level, depth + 1, s, π => by
    have hB : 1 ≤ 16 ^ (depth + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    cases hd : nodeDecoding D L s π with
    | none =>
      simp only [treeNodes, hd, List.length_cons, List.length_nil]
      omega
    | some dec =>
      simp only [treeNodes, hd, List.length_cons, List.length_flatMap]
      have hk : dec.witness.children.length ≤ 16 := (explains_of_nodeDecoding hG hd).2.2
      have hs := mul_sum_le dec.witness.children
        (fun c ↦ (treeNodes D L (level + 1) depth c.statement c.proof).length)
        (c := 16 ^ (depth + 1) - 1) fun c _ ↦ by
          have := length_treeNodes hG L (level + 1) depth c.statement c.proof
          omega
      have hm := Nat.mul_le_mul_right (16 ^ (depth + 1) - 1) hk
      omega

/-- **The node count**: a tree of depth `d` has at most `maxTreeNodes d` nodes. -/
theorem length_extractTree_le (hG : GuestKnowledgeSoundness D) (L : List Bytes) (d : ℕ)
    (s : NodeStatement) (π : Proof) : (extractTree D L d s π).length ≤ maxTreeNodes d := by
  have h := length_treeNodes hG L 0 d s π
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by unfold extractTree; omega)

/-- A node's runs' budgets are at most the per-node budget. -/
theorem nodeRunsBudget_le (L : List Bytes) (n : TreeNode) :
    nodeExtractorBudget L + (nodeExecution L n.statement n.proof).elim 0 guestWitnessDecoderBudget ≤
      nodeExtractorBudget L + nodeDecoderBudget := by
  apply Nat.add_le_add_left
  cases hn : nodeExecution L n.statement n.proof with
  | none => exact Nat.zero_le _
  | some t =>
    rw [Option.elim_some]
    exact decoderBudget_le_of_nodeExecution hn

/-- The runs' budgets are at most the node count times the per-node budget. -/
theorem treeRunsBudget_le (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof) :
    treeRunsBudget D L d s π ≤
      (extractTree D L d s π).length * (nodeExtractorBudget L + nodeDecoderBudget) := by
  unfold treeRunsBudget
  have h := List.sum_le_length_nsmul ((extractTree D L d s π).map fun n ↦ nodeExtractorBudget L +
      (nodeExecution L n.statement n.proof).elim 0 guestWitnessDecoderBudget)
    (nodeExtractorBudget L + nodeDecoderBudget) fun x hx ↦ by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact nodeRunsBudget_le L n
  rw [List.length_map, smul_eq_mul] at h
  exact h

/-- **The tree extractor's running time**, for leanVM's compiled extractor on evaluations and any
decoder program with leanVM's guest soundness. -/
theorem extractorRunningTime_of (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D) :
    ExtractorRunningTime Cost.compiledEvaluationsExtractor D :=
  ⟨nodeExtractionRun_eq, fun L d s π ↦
    ⟨length_extractTree_le hG L d s π, (treeRunsBudget_le L d s π).trans
      (Nat.mul_le_mul_right _ (length_extractTree_le hG L d s π))⟩⟩

end
end Recursion
