/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.RootBalance
public import LeanVmSecurity.Prover.Bus.SourceTotality
/-! Native bus/table prover totality and end-to-end accepting transcripts. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Every refined capped witness with balanced semantic channels produces a native bus proof. -/
theorem prove_succeeds (prog : Semantics.Program) (input : Input prog) (w : Witness prog)
    (refines : input.Refines w) (caps : Caps w) (constraints : w.TableConstraints)
    (balanced : w.bus.Balanced) (native : 8 * 2 ^ 40 < USize.size) (writer : Writer) :
    Succeeds (prove prog input writer) := by
  have valid : input.layout.Valid := by
    rw [refines.layout]
    exact ⟨fun t => caps.table_heights (tableOpcode t), caps.memory_size⟩
  let alpha := (fingerprintAlpha writer).1
  let beta := (fingerprintAlpha writer).2.sample.1
  let leaves : Vector (Array Scalar) 3 := Vector.ofFn fun side =>
    buildLeaves prog input (if side.val = 2 then #[one] ++ Array.replicate 15 zero else equalityTable alpha.toArray)
      (if side.val = 2 then zero else beta) side
  have fields (side : Fin 3) (i : Nat) : (leaves[side][i]?.getD one).toField =
      Protocol.Bus.leaves input.layout (fun k => alpha.toArray[k.val]!.toField) beta.toField
        (Prover.logicalStack w) side i := by
    simp only [leaves, Fin.getElem_fin, Vector.getElem_ofFn]
    exact buildLeaves_refines prog input w refines caps.memory_shape alpha beta side i
  have roots : (∏ i : Fin (2 ^ input.layout.busDepth prog), (leaves[0][i.val]?.getD one).toField) =
      ∏ i : Fin (2 ^ input.layout.busDepth prog), (leaves[1][i.val]?.getD one).toField := by
    calc
      _ = ∏ i : Fin (2 ^ input.layout.busDepth prog),
          Protocol.Bus.leaves input.layout (fun k => alpha.toArray[k.val]!.toField) beta.toField
            (Prover.logicalStack w) 0 i.val := by
        apply Finset.prod_congr rfl
        intro i _
        exact fields 0 i.val
      _ = ∏ i : Fin (2 ^ input.layout.busDepth prog),
          Protocol.Bus.leaves input.layout (fun k => alpha.toArray[k.val]!.toField) beta.toField
            (Prover.logicalStack w) 1 i.val := by
        rw [refines.layout]
        exact honestRoots_balanced w caps constraints balanced
          (fun k => alpha.toArray[k.val]!.toField) beta.toField
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        exact (fields 1 i.val).symm
  obtain ⟨gkrPair, gkrSuccess⟩ := proveGkr_succeeds (input.layout.busDepth prog) leaves
    (fingerprintAlpha writer).2.sample.2 (by
      intro side
      simp only [leaves, Fin.getElem_fin, Vector.getElem_ofFn, buildLeaves_size]
      exact Protocol.Bus.leafCount_le _ _ side) (busDepth_cap prog input.layout valid) native roots
  obtain ⟨collection, collected⟩ := collectSources_succeeds prog input w refines caps native
    (input.layout.busDepth prog) gkrPair.1.point (equalityTable alpha.toArray) beta gkrPair.2
  simp only [leaves, alpha, beta] at gkrSuccess collected
  unfold Succeeds
  simp only [prove]
  rw [fingerprintAlpha_loop]
  simp only [nativeBusDepth, gkrSuccess, collected, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- Every valid capped logical witness produces both native proofs and their exact successive writers. -/
theorem prove_bus_table_total (prog : Semantics.Program) (publicInput : Semantics.PublicInput)
    (input : Input prog) (w : Witness prog) (refines : input.Refines w)
    (satisfied : SatisfiedBy prog publicInput w) (native : 8 * 2 ^ 40 < USize.size) (writer : Writer) :
    ∃ bus busWriter result finalWriter,
      prove prog input writer = .ok (bus, busWriter) ∧
      proveTables prog input bus busWriter = .ok (result, finalWriter) := by
  obtain ⟨⟨bus, busWriter⟩, busSuccess⟩ := prove_succeeds prog input w refines satisfied.caps
    satisfied.constraints satisfied.balanced native writer
  have valid : input.layout.Valid := by
    rw [refines.layout]
    exact ⟨fun t => satisfied.caps.table_heights (tableOpcode t), satisfied.caps.memory_size⟩
  obtain ⟨⟨result, finalWriter⟩, tableSuccess⟩ := proveTables_succeeds prog input bus busWriter valid
    (refines.rows_fit input w satisfied.caps native) (prove_forms_length prog input writer bus busWriter busSuccess) native
  exact ⟨bus, busWriter, result, finalWriter, busSuccess, tableSuccess⟩

end
end LeanVmSecurity.Prover.Bus
