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

/-- Native aligned selectors have exactly the retained protocol's high-coordinate factors. -/
theorem selector_refines (depth height offset : Nat) (point : Array Scalar) :
    (selector depth height offset point).toField =
      Protocol.Bus.selectorWeight depth height offset (point.toList.map BF64.WordExt3.toField) := by
  have read (k : Nat) :
      (point.toList.map BF64.WordExt3.toField).getD k 0 = point[k]!.toField := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, getElem!_def]
    cases point[k]? <;> rfl
  have factor (k : Nat) :
      (if (offset / 2 ^ k) % 2 == 1 then point[k]! else add one point[k]!).toField =
        eqFactor ((point.toList.map BF64.WordExt3.toField).getD k 0) (bit offset k) := by
    rw [read]
    simp only [eqFactor, bit, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
      beq_iff_eq]
    split_ifs <;> simp only [add_toField, one_toField, sub_self, mul_zero,
      mul_one, zero_add, add_zero, CharTwo.sub_eq_add]
  have fold (ks : List Nat) (acc : Scalar) :
      (ks.foldl (fun acc k => mul acc
        (if (offset / 2 ^ k) % 2 == 1 then point[k]! else add one point[k]!)) acc).toField =
      acc.toField * (ks.map fun k =>
        eqFactor ((point.toList.map BF64.WordExt3.toField).getD k 0) (bit offset k)).prod := by
    induction ks generalizing acc with
    | nil => simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
    | cons k ks ih =>
      simp only [List.foldl_cons, ih, mul_toField, factor, List.map_cons, List.prod_cons, mul_assoc]
  simp only [selector, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [fold, one_toField, one_mul]
  rw [show List.range' height (depth - height) =
    (List.range (depth - height)).map (height + ·) by
      rw [List.range_eq_range', List.map_add_range']; simp only [Nat.add_zero]]
  have prod (n : Nat) (f : Nat → E) :
      ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
    induction n with
    | zero => simp only [List.range_zero, List.map_nil, List.prod_nil, Fin.prod_univ_zero]
    | succ n ih => rw [List.prod_range_succ, Fin.prod_univ_castSucc, ih]; rfl
  rw [List.map_map, prod]
  unfold Protocol.Bus.selectorWeight
  apply Finset.prod_congr rfl
  intro k _
  simp only [Function.comp_def, bit, Nat.testBit_div_two_pow,
    Nat.add_comm]

end
end LeanVmSecurity.Prover.Bus
