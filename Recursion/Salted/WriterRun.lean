/-
  Recursion.Salted.WriterRun

  The records writer's walks and entry, run.
-/

module

public import Recursion.Salted.Writer

/-!
# The records writer's walks

For `Q` holding the records writer shifted by `w`, each walk of a list of values that parse as tree
nodes returns, within `64` a node, a value that parses as its part of the records
(`walkProofs_runs`, `walkBatchings_runs`, `walkMatrices_runs`,
`walkCollisions_runs` with `nodeCollisions_runs`), and the entry returns the records
(`writer_runs`).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

variable {Q : MachineProgram} {w : ℕ} (hQ : HoldsShifted w recordsWriter Q)
include hQ

/-- **The proof records' walk.** -/
theorem walkProofs_runs : ∀ (ys : List MachineValue) (tree : List TreeNode),
    ys.mapM decodeValue = some tree →
    ∃ r c, RunsBody Q (2 + w) [MachineValue.ofList ys] r c ∧ c ≤ 64 * (ys.length + 1) ∧
      decodeValue (α := List (NodeStatement × ℕ × Proof)) r =
        some (tree.map fun n ↦ (n.statement, n.nodeCount, n.proof))
  | [], tree, h => by
    obtain rfl := mapM_nil_inv h
    exact ⟨_, _, RunsBody.intro (hQ 2 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.ctor RunsList.nil)), by simp, rfl⟩
  | y :: ys, tree, h => by
    obtain ⟨n, tree', hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨r', c', hr', hc', hd'⟩ := walkProofs_runs ys tree' hys
    obtain ⟨lv, sv, nv, pv, dv, rfl, hs, hc, hp, -⟩ := treeNode_inv hy
    refine ⟨_, _, RunsBody.intro (hQ 2 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.ctor
      (RunsList.cons (Runs.ctor (RunsList.cons (Runs.field (Runs.var rfl) rfl)
        (RunsList.cons (Runs.ctor (RunsList.cons (Runs.field (Runs.var rfl) rfl)
          (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil))) RunsList.nil)))
      (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hr')
        RunsList.nil)))), ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]
      omega
    · exact decode_cons (decode_prod hs (decode_prod hc hp)) hd'

/-- **The batching records' walk.** -/
theorem walkBatchings_runs : ∀ (ys : List MachineValue) (tree : List TreeNode),
    ys.mapM decodeValue = some tree →
    ∃ r c, RunsBody Q (3 + w) [MachineValue.ofList ys] r c ∧ c ≤ 64 * (ys.length + 1) ∧
      decodeValue (α := List BatchingRecord) r = some (tree.flatMap nodeBatchings)
  | [], tree, h => by
    obtain rfl := mapM_nil_inv h
    exact ⟨_, _, RunsBody.intro (hQ 3 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.ctor RunsList.nil)), by simp, rfl⟩
  | y :: ys, tree, h => by
    obtain ⟨n, tree', hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨r', c', hr', hc', hd'⟩ := walkBatchings_runs ys tree' hys
    obtain ⟨lv, sv, nv, pv, dv, rfl, -, -, -, hdv⟩ := treeNode_inv hy
    rcases option_inv hdv with ⟨rfl, hn⟩ | ⟨ddv, d, rfl, hdd, hn⟩
    · refine ⟨_, _, RunsBody.intro (hQ 3 _ rfl) (Runs.case (Runs.var rfl) rfl
        (Runs.case (Runs.field (Runs.var rfl) rfl) rfl
          (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hr'))), ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
        omega
      · simp only [List.flatMap_cons, nodeBatchings, hn, List.nil_append]
        exact hd'
    · obtain ⟨sdv, stv, ncv, wv, ccv, rfl, -, -, -, hw, hcc⟩ := decoded_inv hdd
      obtain ⟨cv, xv, spv, mv, hv, rfl, hc, -, hh⟩ := witness_inv hw
      refine ⟨_, _, RunsBody.intro (hQ 3 _ rfl) (Runs.case (Runs.var rfl) rfl
        (Runs.case (Runs.field (Runs.var rfl) rfl) rfl
          (Runs.ctor (RunsList.cons (Runs.ctor (RunsList.cons
              (Runs.field (Runs.field (Runs.var rfl) rfl) rfl)
            (RunsList.cons (Runs.field (Runs.var rfl) rfl)
              (RunsList.cons (Runs.field (Runs.field (Runs.var rfl) rfl) rfl) RunsList.nil))))
          (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hr')
            RunsList.nil))))), ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
        omega
      · simp only [List.flatMap_cons, nodeBatchings, hn, List.singleton_append]
        exact decode_cons (decode_batching hc hcc hh) hd'

/-- **The matrix records' walk.** -/
theorem walkMatrices_runs : ∀ (ys : List MachineValue) (tree : List TreeNode),
    ys.mapM decodeValue = some tree →
    ∃ r c, RunsBody Q (4 + w) [MachineValue.ofList ys] r c ∧ c ≤ 64 * (ys.length + 1) ∧
      decodeValue (α := List MatrixRecord) r = some (tree.flatMap nodeMatrices)
  | [], tree, h => by
    obtain rfl := mapM_nil_inv h
    exact ⟨_, _, RunsBody.intro (hQ 4 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.ctor RunsList.nil)), by simp, rfl⟩
  | y :: ys, tree, h => by
    obtain ⟨n, tree', hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨r', c', hr', hc', hd'⟩ := walkMatrices_runs ys tree' hys
    obtain ⟨lv, sv, nv, pv, dv, rfl, -, -, -, hdv⟩ := treeNode_inv hy
    rcases option_inv hdv with ⟨rfl, hn⟩ | ⟨ddv, d, rfl, hdd, hn⟩
    · refine ⟨_, _, RunsBody.intro (hQ 4 _ rfl) (Runs.case (Runs.var rfl) rfl
        (Runs.case (Runs.field (Runs.var rfl) rfl) rfl
          (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hr'))), ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
        omega
      · simp only [List.flatMap_cons, nodeMatrices, hn, List.nil_append]
        exact hd'
    · obtain ⟨sdv, stv, ncv, wv, ccv, rfl, -, -, -, hw, -⟩ := decoded_inv hdd
      obtain ⟨cv, xv, spv, mv, hv, rfl, -, hm, -⟩ := witness_inv hw
      rcases option_inv hm with ⟨rfl, hmn⟩ | ⟨pv', p, rfl, hp, hmn⟩
      · refine ⟨_, _, RunsBody.intro (hQ 4 _ rfl) (Runs.case (Runs.var rfl) rfl
          (Runs.case (Runs.field (Runs.var rfl) rfl) rfl
            (Runs.case (Runs.field (Runs.field (Runs.var rfl) rfl) rfl) rfl
              (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hr')))), ?_, ?_⟩
        · simp only [List.length_cons, List.length_nil]
          omega
        · simp only [List.flatMap_cons, nodeMatrices, hn, hmn, List.nil_append]
          exact hd'
      · obtain ⟨clv, matv, rfl, hcl, hmat⟩ := prod_inv hp
        obtain ⟨rv, zv, rfl, hroot⟩ := daClaim_inv hcl
        refine ⟨_, _, RunsBody.intro (hQ 4 _ rfl) (Runs.case (Runs.var rfl) rfl
          (Runs.case (Runs.field (Runs.var rfl) rfl) rfl
            (Runs.case (Runs.field (Runs.field (Runs.var rfl) rfl) rfl) rfl
              (Runs.ctor (RunsList.cons (Runs.ctor (RunsList.cons
                  (Runs.field (Runs.field (Runs.var rfl) rfl) rfl)
                (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil)))
              (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hr')
                RunsList.nil)))))), ?_, ?_⟩
        · simp only [List.length_cons, List.length_nil]
          omega
        · obtain ⟨c, m⟩ := p
          simp only [List.flatMap_cons, nodeMatrices, hn, hmn, List.singleton_append]
          exact decode_cons (decode_matrix hroot hmat) hd'

/-- **A node's collision records before a list.** -/
theorem nodeCollisions_runs {y acc : MachineValue} {n : TreeNode} {L : List CollisionRecord}
    (hy : decodeValue y = some n) (hacc : decodeValue (α := List CollisionRecord) acc = some L) :
    ∃ r c, RunsBody Q (5 + w) [y, acc] r c ∧ c ≤ 48 ∧
      decodeValue (α := List CollisionRecord) r = some (nodeCollisionRecords n ++ L) := by
  obtain ⟨lv, sv, nv, pv, dv, rfl, hs, hsn, -, hdv⟩ := treeNode_inv hy
  rcases option_inv hdv with ⟨rfl, hn⟩ | ⟨ddv, d, rfl, hdd, hn⟩
  · refine ⟨_, _, RunsBody.intro (hQ 5 _ rfl) (Runs.ctor (RunsList.cons
      (Runs.ctor (RunsList.cons (Runs.field (Runs.var rfl) rfl)
        (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil)))
      (RunsList.cons (Runs.case (Runs.field (Runs.var rfl) rfl) rfl (Runs.var rfl))
        RunsList.nil))), ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]
      omega
    · simp only [nodeCollisionRecords, hn, List.cons_append, List.nil_append]
      exact decode_cons (decode_statementRecord hs hsn) hacc
  · obtain ⟨sdv, stv, ncv, wv, ccv, rfl, -, hst, hdn, hw, -⟩ := decoded_inv hdd
    obtain ⟨cv, xv, spv, mv, hv, rfl, -, hm, -⟩ := witness_inv hw
    rcases option_inv hm with ⟨rfl, hmn⟩ | ⟨pv', p, rfl, hp, hmn⟩
    · refine ⟨_, _, RunsBody.intro (hQ 5 _ rfl) (Runs.ctor (RunsList.cons
        (Runs.ctor (RunsList.cons (Runs.field (Runs.var rfl) rfl)
          (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil)))
        (RunsList.cons (Runs.case (Runs.field (Runs.var rfl) rfl) rfl
          (Runs.ctor (RunsList.cons
            (Runs.ctor (RunsList.cons (Runs.field (Runs.var rfl) rfl)
              (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil)))
            (RunsList.cons (Runs.case (Runs.field (Runs.field (Runs.var rfl) rfl) rfl) rfl
              (Runs.var rfl)) RunsList.nil)))) RunsList.nil))), ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
        omega
      · simp only [nodeCollisionRecords, hn, hmn, List.cons_append, List.nil_append]
        exact decode_cons (decode_statementRecord hs hsn)
          (decode_cons (decode_statementRecord hst hdn) hacc)
    · obtain ⟨clv, matv, rfl, hcl, -⟩ := prod_inv hp
      refine ⟨_, _, RunsBody.intro (hQ 5 _ rfl) (Runs.ctor (RunsList.cons
        (Runs.ctor (RunsList.cons (Runs.field (Runs.var rfl) rfl)
          (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil)))
        (RunsList.cons (Runs.case (Runs.field (Runs.var rfl) rfl) rfl
          (Runs.ctor (RunsList.cons
            (Runs.ctor (RunsList.cons (Runs.field (Runs.var rfl) rfl)
              (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil)))
            (RunsList.cons (Runs.case (Runs.field (Runs.field (Runs.var rfl) rfl) rfl) rfl
              (Runs.ctor (RunsList.cons
                (Runs.ctor (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil))
                (RunsList.cons (Runs.var rfl) RunsList.nil)))) RunsList.nil)))) RunsList.nil))),
        ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
        omega
      · obtain ⟨c, m⟩ := p
        simp only [nodeCollisionRecords, hn, hmn, List.cons_append, List.nil_append]
        exact decode_cons (decode_statementRecord hs hsn) (decode_cons
          (decode_statementRecord hst hdn) (decode_cons (decode_daClaimRecord hcl) hacc))

/-- **The collision records' walk.** -/
theorem walkCollisions_runs : ∀ (ys : List MachineValue) (tree : List TreeNode),
    ys.mapM decodeValue = some tree →
    ∃ r c, RunsBody Q (1 + w) [MachineValue.ofList ys] r c ∧ c ≤ 64 * (ys.length + 1) ∧
      decodeValue (α := List CollisionRecord) r = some (tree.flatMap nodeCollisionRecords)
  | [], tree, h => by
    obtain rfl := mapM_nil_inv h
    exact ⟨_, _, RunsBody.intro (hQ 1 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.ctor RunsList.nil)), by simp, rfl⟩
  | y :: ys, tree, h => by
    obtain ⟨n, tree', hy, hys, rfl⟩ := mapM_cons_inv h
    obtain ⟨r', c', hr', hc', hd'⟩ := walkCollisions_runs ys tree' hys
    obtain ⟨r'', c'', hr'', hc'', hd''⟩ := nodeCollisions_runs hQ hy hd'
    refine ⟨_, _, RunsBody.intro (hQ 1 _ rfl) (Runs.case (Runs.var rfl) rfl
      (Runs.call (RunsList.cons (Runs.var rfl) (RunsList.cons
        (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) hr') RunsList.nil)) hr'')), ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]
      omega
    · rw [List.flatMap_cons]
      exact hd''

omit hQ in
theorem mapM_length {α : Type} [MachineDecoding α] :
    ∀ (ys : List MachineValue) (l : List α), ys.mapM decodeValue = some l → ys.length = l.length
  | [], l, h => by rw [mapM_nil_inv h]; rfl
  | y :: ys, l, h => by
    obtain ⟨a, l', -, hl, rfl⟩ := mapM_cons_inv h
    simp [mapM_length ys l' hl]

/-- **List append, run** (function `6`). -/
theorem append_runs : ∀ (xs : List MachineValue) (a : List Bytes) {vy : MachineValue}
    {b : List Bytes}, xs.mapM decodeValue = some a → decodeValue (α := List Bytes) vy = some b →
    ∃ r c, RunsBody Q (6 + w) [MachineValue.ofList xs, vy] r c ∧ c ≤ 16 * (xs.length + 1) ∧
      decodeValue (α := List Bytes) r = some (a ++ b)
  | [], a, vy, b, h, hy => by
    obtain rfl := mapM_nil_inv h
    exact ⟨vy, _, RunsBody.intro (hQ 6 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.var rfl)),
      by simp, hy⟩
  | x :: xs, a, vy, b, h, hy => by
    obtain ⟨u, a', hx, hxs, rfl⟩ := mapM_cons_inv h
    obtain ⟨r', c', hr', hc', hd'⟩ := append_runs xs a' hxs hy
    refine ⟨_, _, RunsBody.intro (hQ 6 _ rfl) (Runs.case (Runs.var rfl) rfl (Runs.ctor
      (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.call
        (RunsList.cons (Runs.var rfl) (RunsList.cons (Runs.var rfl) RunsList.nil)) hr')
        RunsList.nil)))), ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]
      omega
    · exact decode_cons hx hd'

/-- **The records writer, run**: on a value that parses as a tree output and a value that parses as
a pair of a tree and its opening inputs, its entry returns a value that parses as the records of
the tree, within `64 · 5 · (|tree| + 1) + 16 · (|extra| + 1) + 128`. -/
theorem writer_runs {seed : Digest} {vA vOut : MachineValue} {o : TreeOutput}
    {tree : List TreeNode} (hA : decodeValue vA = some o)
    (hOut : decodeValue (α := List TreeNode × List Bytes) vOut =
      some (tree, treeProofInputs seed tree)) :
    ∃ r c, RunsBody Q (0 + w) [vA, vOut] r c ∧
      c ≤ 64 * 5 * (tree.length + 1) + 16 * ((treeProofInputs seed tree).length + 1) + 128 ∧
      decodeValue (α := Records) r = some (treeRecords seed o tree) := by
  obtain ⟨sv, nv, pv, lv, rv, rfl, hl, hr⟩ := treeOutput_inv hA
  obtain ⟨vT, vE, rfl, hT, hE⟩ := prod_inv hOut
  obtain ⟨ys, rfl, hys⟩ := list_inv hT
  obtain ⟨es, rfl, hes⟩ := list_inv hE
  have hlen := mapM_length ys tree hys
  have helen := mapM_length es (treeProofInputs seed tree) hes
  obtain ⟨vAll, c0, h0, hc0, hd0⟩ := append_runs hQ es (treeProofInputs seed tree) hes hl
  obtain ⟨r1, c1, h1, hc1, hd1⟩ := walkCollisions_runs hQ ys tree hys
  obtain ⟨r3, c3, h3, hc3, hd3⟩ := walkProofs_runs hQ ys tree hys
  obtain ⟨r4, c4, h4, hc4, hd4⟩ := walkBatchings_runs hQ ys tree hys
  obtain ⟨r5, c5, h5, hc5, hd5⟩ := walkMatrices_runs hQ ys tree hys
  have hp := decode_proofRecords hd0 hd3
  rcases option_inv hr with ⟨rfl, hrn⟩ | ⟨Rv, R, rfl, hR, hrn⟩
  · refine ⟨_, _, RunsBody.intro (hQ 0 _ rfl)
      (Runs.letIn (Runs.call (RunsList.cons (Runs.field (Runs.var rfl) rfl)
          (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil)) h0)
        (Runs.letIn (Runs.field (Runs.var rfl) rfl)
          (Runs.ctor (RunsList.cons
            (Runs.ctor (RunsList.cons (Runs.ctor (RunsList.cons (Runs.var rfl) RunsList.nil))
              (RunsList.cons (Runs.case (Runs.field (Runs.var rfl) rfl) rfl
                (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h1)) RunsList.nil)))
            (RunsList.cons (Runs.ctor (RunsList.cons (Runs.var rfl)
              (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h3)
                RunsList.nil)))
            (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h4)
            (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h5)
              RunsList.nil))))))), ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]
      rw [hlen] at hc1 hc3 hc4 hc5
      rw [helen] at hc0
      nlinarith
    · have hc : (treeRecords seed o tree).collisions =
          .payloads (treeProofInputs seed tree ++ o.list) :: tree.flatMap nodeCollisionRecords := by
        simp [treeRecords, hrn]
      exact decode_records (by rw [hc]; exact decode_cons (decode_payloads hd0) hd1) hp hd4 hd5
  · refine ⟨_, _, RunsBody.intro (hQ 0 _ rfl)
      (Runs.letIn (Runs.call (RunsList.cons (Runs.field (Runs.var rfl) rfl)
          (RunsList.cons (Runs.field (Runs.var rfl) rfl) RunsList.nil)) h0)
        (Runs.letIn (Runs.field (Runs.var rfl) rfl)
          (Runs.ctor (RunsList.cons
            (Runs.ctor (RunsList.cons (Runs.ctor (RunsList.cons (Runs.var rfl) RunsList.nil))
              (RunsList.cons (Runs.case (Runs.field (Runs.var rfl) rfl) rfl
                (Runs.ctor (RunsList.cons (Runs.ctor (RunsList.cons (Runs.var rfl) RunsList.nil))
                  (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h1)
                    RunsList.nil)))) RunsList.nil)))
            (RunsList.cons (Runs.ctor (RunsList.cons (Runs.var rfl)
              (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h3)
                RunsList.nil)))
            (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h4)
            (RunsList.cons (Runs.call (RunsList.cons (Runs.var rfl) RunsList.nil) h5)
              RunsList.nil))))))), ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]
      rw [hlen] at hc1 hc3 hc4 hc5
      rw [helen] at hc0
      nlinarith
    · have hc : (treeRecords seed o tree).collisions =
          .payloads (treeProofInputs seed tree ++ o.list) :: .derivedDaClaim R ::
            tree.flatMap nodeCollisionRecords := by
        simp [treeRecords, hrn]
      exact decode_records (by
        rw [hc]
        exact decode_cons (decode_payloads hd0) (decode_cons (decode_derivedRecord hR) hd1))
        hp hd4 hd5

end
end Recursion.Salted
