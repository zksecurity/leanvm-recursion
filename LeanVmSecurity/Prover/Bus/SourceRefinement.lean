/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.InputRefinement
public import LeanVmSecurity.Prover.Bus.DescentRefinement

/-! Native source dimensions and their retained bus layout. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Native source assembly has exactly the retained layout's unpadded leaf count. -/
theorem buildLeaves_size (prog : Semantics.Program) (input : Input prog)
    (weights : Array Scalar) (beta : Scalar) (side : Fin 3) :
    (buildLeaves prog input weights beta side).size = leafCount input.layout prog side := by
  simp only [buildLeaves, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [← List.foldl_hom Array.size (g₂ := fun n source => n + 2 ^ source.height input.layout prog)
    (fun leaves source => by simp only [Array.size_append, Array.size_ofFn])]
  change (sortedSources input.layout prog side).foldl
    (fun n source => n + 2 ^ source.height input.layout prog) 0 = _
  rw [← List.foldl_map, ← List.sum_eq_foldl]
  exact (List.mergeSort_perm _ _).map _ |>.sum_eq

/-- The native maximum source length gives exactly the retained common product-tree depth. -/
theorem nativeBusDepth (prog : Semantics.Program) (input : Input prog)
    (weights : Fin 3 → Array Scalar) (beta : Fin 3 → Scalar) :
    Nat.clog 2 (max 1 ((Vector.ofFn fun side => buildLeaves prog input (weights side) (beta side) side).toArray.foldl
      (fun n values => max n values.size) 0)) = input.layout.busDepth prog := by
  unfold Layout.busDepth
  apply congrArg (fun n => Nat.clog 2 (max 1 n))
  rw [← Array.foldl_toList]
  simp only [Vector.toList_toArray, Vector.toList_ofFn]
  rw [← List.foldl_map (f := @Array.size Scalar) (g := max), List.map_ofFn]
  simp only [Function.comp_def, buildLeaves_size]

/-- Successful native source/GKR assembly exports the full retained bus point dimension. -/
theorem prove_point_size (prog : Semantics.Program) (input : Input prog) (writer : Writer)
    (bus : Result) (finalWriter : Writer) (success : prove prog input writer = .ok (bus, finalWriter)) :
    bus.gkr.point.size = input.layout.busDepth prog := by
  simp only [prove, bind, Except.bind] at success
  split at success
  · cases success
  · split at success
    · cases success
    · rename_i gkrPair gkrProof
      split at success
      · cases success
      · simp only [pure, Except.pure] at success
        cases success
        have length := (proveGkr_complete _ _ _ _ gkrPair.1 gkrProof).1
        simpa only [List.length_map, Array.length_toList, nativeBusDepth] using length

/-- Capped honest logical stacks satisfy the retained bus layout, including complete padding widths. -/
theorem logicalStack_fits {prog : Semantics.Program} (w : Witness prog)
    (caps : Caps w) (valid : w.TableConstraints) :
    (Prover.logicalStack w).Fits (Prover.witnessLayout w) := by
  refine ⟨⟨fun t => caps.table_heights (tableOpcode t), caps.memory_size⟩,
    caps.memory_shape, rfl, ?_⟩
  intro t
  refine ⟨rfl, ?_, ?_⟩
  · have bounded := Instance.executed_le_height (Prover.witnessLayout w) t
    change (w.rows (tableOpcode t)).length ≤ _ at bounded
    simp only [Stack.rows, Prover.logicalStack, List.length_append, List.length_replicate]
    omega
  · intro row member
    change row ∈ w.rows (tableOpcode t) ++ List.replicate _ (Prover.paddingRow (tableOpcode t)) at member
    rcases List.mem_append.mp member with executed | padding
    · exact (valid _ row executed).1
    · rw [(List.eq_of_mem_replicate padding)]
      exact Prover.paddingRow_size _

end
end LeanVmSecurity.Prover.Bus
