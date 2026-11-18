/-
  Recursion.TreeProgram.Tree

  The tree extractor as a function of the cost machine's compiler, and that it is `extractTree`.
-/

module

public import Recursion.TreeProgram.Digest
public import Recursion.Cost
public import LeanVM.Cost.Bounds.Guest.Budget

/-!
# The tree extractor, compiled

`treeExtractorTop prog L d s π`: the seed of `prog`'s digests (`seedOf`) and the listed
evaluations (`listedEvaluationsOf L`) once, then the nodes from the root `(s, π)` to depth `d`
(`nodesFrom`): at each node its decoding (`nodeDecodingOf`: the statement's digest as the public
input, the extractor on evaluations, the decoder's top on the execution's memory), then its
children's nodes, each consed in front of the nodes after it (`List.foldr`).

* `nodeDecodingOf_eq`: at the guest, its seed and the listed evaluations, a node's decoding is
  `nodeDecoding compiledGuestWitnessDecoder` (the extractor on evaluations is `nodeExecution`,
  leanVM's `extractorEvaluations_shortEvaluations`; the decoder program outputs the decoder's top
  on every valid execution within its budget, `decoderPriceWithinBudget`);
* **`treeExtractorTop_eq`**: `treeExtractorTop guestProgram L d s π = extractTree
  compiledGuestWitnessDecoder L d s π`.
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Cost

public section

/-- **The decoder's top on an execution**: the program, the memory's log-size and its words. -/
@[expose] noncomputable def decodeExecution (prog : LeanIsaProgram) (t : Execution prog) :
    SeedStatementAndWitness :=
  Decoder.decTop prog t.logMemorySize (Decoder.memoryVector t.memory)

/-- **A node's decoding**: the extractor on the evaluations `Ev` at the statement's digest under
`seed`, then the decoder's top on the execution. -/
@[expose] noncomputable def nodeDecodingOf (prog : LeanIsaProgram) (seed : Digest)
    (Ev : List (Bytes × Digest)) (s : NodeStatement) (π : Proof) : Option SeedStatementAndWitness :=
  (extractorEvaluationsT prog (nodeInputOf seed s) Ev π).map (decodeExecution prog)

/-- **The nodes from `(s, π)` at `level`, `depth` levels down**, root first, in front of `acc`. -/
@[expose] noncomputable def nodesFrom (prog : LeanIsaProgram) (seed : Digest)
    (Ev : List (Bytes × Digest)) :
    ℕ → ℕ → NodeStatement → Proof → List TreeNode → List TreeNode
  | level, 0, s, π, acc => ⟨level, s, π, nodeDecodingOf prog seed Ev s π⟩ :: acc
  | level, depth + 1, s, π, acc =>
    let decoding := nodeDecodingOf prog seed Ev s π
    ⟨level, s, π, decoding⟩ :: match decoding with
      | some decoding => decoding.witness.children.foldr
          (fun child rest ↦ nodesFrom prog seed Ev (level + 1) depth child.statement child.proof rest)
          acc
      | none => acc

/-- **The tree extractor**: the seed and the listed evaluations once, then the nodes. -/
@[expose] noncomputable def treeExtractorTop (prog : LeanIsaProgram) (L : List Bytes) (d : ℕ)
    (s : NodeStatement) (π : Proof) : List TreeNode :=
  let seed := seedOf prog
  let Ev := listedEvaluationsOf L
  nodesFrom prog seed Ev 0 d s π []

/-! ## It is `extractTree` -/

/-- A node's decoding is the decoder's top on its execution: the decoder program computes it
within its budget on every valid execution (`decTopC.costSpec`, `decoderPriceWithinBudget`). -/
theorem nodeDecoding_eq (L : List Bytes) (s : NodeStatement) (π : Proof) :
    nodeDecoding compiledGuestWitnessDecoder L s π =
      (nodeExecution L s π).map (decodeExecution Guest.guestProgram) := by
  unfold nodeDecoding
  cases h : nodeExecution L s π with
  | none => rfl
  | some t =>
    have hv := Extraction.ExtractProofs.extract_valid h
    have h1 := outputWithin_decoderEntry decoderProgram_size_le decoderProgram_entry Guest.guestProgram t
      (Decoder.decTopC.costSpec _ decoderProgram_includes _ _ _)
      (Bounds.Guest.decoderPriceWithinBudget _ t hv)
    rw [Option.bind_some, h1, Option.bind_some, decodeDecoded_enc, Option.map_some]
    rfl

/-- **A node's decoding, computed**, at the guest, its seed and the listed evaluations. -/
theorem nodeDecodingOf_eq (L : List Bytes) (s : NodeStatement) (π : Proof) :
    nodeDecodingOf Guest.guestProgram (seedOf Guest.guestProgram) (listedEvaluationsOf L) s π =
      nodeDecoding compiledGuestWitnessDecoder L s π := by
  rw [nodeDecodingOf, extractorEvaluationsT_eq, seedOf_eq, nodeInputOf_eq, listedEvaluationsOf_eq,
    ← nodeExecution_eq_extractorEvaluations, nodeDecoding_eq]

theorem foldr_append {α β : Type} (f : α → List β) (l : List α) (acc : List β) :
    l.foldr (fun a rest ↦ f a ++ rest) acc = l.flatMap f ++ acc := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, List.flatMap_cons, List.append_assoc]

/-- **The nodes, computed**, in front of `acc`. -/
theorem nodesFrom_eq (L : List Bytes) :
    ∀ level depth (s : NodeStatement) (π : Proof) (acc : List TreeNode),
      nodesFrom Guest.guestProgram (seedOf Guest.guestProgram) (listedEvaluationsOf L) level depth s
          π acc = treeNodes compiledGuestWitnessDecoder L level depth s π ++ acc
  | level, 0, s, π, acc => by
    simp only [nodesFrom, treeNodes, nodeDecodingOf_eq, List.cons_append, List.nil_append]
  | level, depth + 1, s, π, acc => by
    simp only [nodesFrom, treeNodes, nodeDecodingOf_eq, List.cons_append]
    cases nodeDecoding compiledGuestWitnessDecoder L s π with
    | none => rfl
    | some dec =>
      simp only [List.cons.injEq, true_and]
      rw [← foldr_append]
      congr 1
      funext c rest
      exact nodesFrom_eq L (level + 1) depth c.statement c.proof rest

/-- **The tree extractor computed is `extractTree`.** -/
theorem treeExtractorTop_eq (L : List Bytes) (d : ℕ) (s : NodeStatement) (π : Proof) :
    treeExtractorTop Guest.guestProgram L d s π = extractTree compiledGuestWitnessDecoder L d s π := by
  rw [treeExtractorTop, nodesFrom_eq, List.append_nil, extractTree]

cost_compile decodeExecutionC := decodeExecution
cost_compile nodeDecodingOfC := nodeDecodingOf
cost_compile nodesFromC measure fun _ _ _ _ depth _ _ _ ↦ depth := nodesFrom
cost_compile treeExtractorTopC := treeExtractorTop

end

end Recursion.TreeProgram
