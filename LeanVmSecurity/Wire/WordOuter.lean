/-
Copyright (c) 2026 zkSecurity.
Adapted from Verified-zkEVM/leanerVM (Apache-2.0), revision a9d42bfdae8081a4e16aef1cd8526cdaa2a8f4d6.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Wire.WordGkr
public import LeanVmSecurity.Pcs.WordSum
public import LeanVmSecurity.Protocol.Padding
public import LeanVmSecurity.Protocol.WordGrandProduct
meta import Mathlib.Tactic.DSimpPercent
/-! Shared word equality tensors for public bytecode-column evaluation. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 30000
@[expose] public section
namespace LeanVmSecurity.Wire.WordOuter
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization BF64
/-- Share the public bytecode equality tensor across its eleven columns. -/
@[macro_inline] def codeColumns (prog : Semantics.Program) (point : List E) : Vector E 11 :=
  let coordinates := Vector.ofFn fun i : Fin prog.logSize => WordExt3.ofField (point.getD i.val 0)
  let weights := Keccak.Gkr.cubeWeights (fun i : Fin prog.logSize => coordinates[i])
  let entries := Vector.ofFn fun i : Fin (2^prog.logSize) => entry (prog.code i)
  Vector.ofFn fun c : Fin 11 => WordExt3.toField (Pcs.sumFin fun i : Fin (2^prog.logSize) =>
    let value := entries[i].get c
    if value = 0 then 0 else WordExt3.mulScalar weights[i] (Word.ofField value))
/-- The shared public column image is its exact multilinear extension. -/
theorem codeColumns_get (prog : Semantics.Program) (point : List E) (c : Fin 11) :
    (codeColumns prog point)[c] = mle prog.logSize
      (fun j => ofK ((entry (prog.code ⟨j % 2^prog.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).get c)) point := by
  unfold codeColumns mle
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  rw [Pcs.sumFin_eq]
  change WordExt3.ringEquiv (∑ i : Fin (2^prog.logSize), _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.mod_eq_of_lt i.isLt]
  split_ifs with zero
  · simp only [map_zero, zero, show ofK 0 = 0 from map_zero (algebraMap K E), zero_mul]
  · change WordExt3.toField (WordExt3.mulScalar _ _) = _
    rw [WordExt3.toField_mulScalar, Word.toField_ofField]
    have tensor := Keccak.Gkr.cubeWeights_get (fun j : Fin prog.logSize => WordExt3.ofField (point.getD j.val 0)) i
    simp only [Fin.getElem_fin] at tensor
    rw [tensor]
    have weights : WordExt3.toField
        (Keccak.Gkr.eqWeight (fun j : Fin prog.logSize => WordExt3.ofField (point.getD j.val 0)) i.val) =
        Keccak.Gkr.eqWeight (fun j : Fin prog.logSize => point.getD j.val 0) i.val := by
      change WordExt3.ringEquiv _ = _
      simp only [Keccak.Gkr.eqWeight, map_prod, apply_ite, map_sub, map_one,
        show ∀ a, WordExt3.ringEquiv (WordExt3.ofField a) = a from WordExt3.toField_ofField]
    rw [weights, eqWeight_bit, Algebra.smul_def]
    rfl
/-- Evaluate the public address column while retaining word factors and powers. -/
def indexColumnWord (height : Nat) (point : List E) : E :=
  WordExt3.toField (∏ i : Fin height,
    let x := WordExt3.ofField (point.getD i.val 0)
    1-x + WordExt3.mulScalar x (Word.ofField g ^ (2^i.val)))
/-- Word address-column evaluation equals the specification for every point and height. -/
theorem indexColumnWord_eq (height : Nat) (point : List E) :
    indexColumnWord height point = Bus.indexColumn height point := by
  unfold indexColumnWord Bus.indexColumn
  change WordExt3.ringEquiv (∏ i : Fin height, _) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [map_add, map_sub, map_one]
  change 1-WordExt3.toField _ + WordExt3.toField (WordExt3.mulScalar _ _) = _
  rw [WordExt3.toField_ofField, WordExt3.toField_mulScalar, WordExt3.toField_ofField]
  have power : Word.toField (Word.ofField g ^ (2^i.val)) = g ^ (2^i.val) := by
    change Word.ringEquiv (_ ^ _) = _
    rw [map_pow]
    rw [show Word.ringEquiv (Word.ofField g) = g from Word.toField_ofField _]
  rw [power, Algebra.smul_def, mul_comm]
  rfl

/-- Public bytecode boundaries reuse one equality tensor for all column evaluations. -/
def boundaryLeafShared (prog : Semantics.Program) (layout : Layout) (alpha : Fin 4 → E) (beta : E)
    (vals : BoundaryValues) (source : Source) (point : List E) : E :=
  match source with
  | .bytecode push =>
    let columns := codeColumns prog point
    beta - fingerprintE alpha (fun i =>
      if i.val = 0 then ofK (gpow 2)
      else if i.val = 1 then indexColumnWord prog.logSize point
      else if i.val = 2 then if push then 1 else vals .bytecodeFinalize
      else if h : 3 ≤ i.val ∧ i.val < 14 then columns[(⟨i.val-3,by omega⟩ : Fin 11)]
      else 0)
  | .memory push => beta - fingerprintE alpha (fun i =>
      if i.val = 0 then ofK (gpow 1)
      else if i.val = 1 then indexColumnWord layout.memoryLog point
      else if i.val = 2 then if push then 1 else vals .memoryFinalize
      else if h : 3 ≤ i.val ∧ i.val < 6 then vals (.memory ⟨i.val - 3, by omega⟩) else 0)
  | other => Bus.boundaryLeaf prog layout alpha beta vals other point
/-- Sharing the public bytecode tensor preserves every bus boundary leaf. -/
theorem boundaryLeafShared_eq (prog : Semantics.Program) (layout : Layout) (alpha : Fin 4 → E) (beta : E)
    (vals : BoundaryValues) (source : Source) (point : List E) :
    boundaryLeafShared prog layout alpha beta vals source point =
      Bus.boundaryLeaf prog layout alpha beta vals source point := by
  cases source with
  | bytecode push => simp only [boundaryLeafShared, Bus.boundaryLeaf, codeColumns_get, indexColumnWord_eq]
  | state push => rfl
  | memory push => simp only [boundaryLeafShared, Bus.boundaryLeaf, indexColumnWord_eq]
  | table t f => rfl
  | count t c => rfl
/-- Compiled boundary checks share bytecode-column interpolation weights. -/
@[csimp] theorem boundaryLeaf_shared : Bus.boundaryLeaf = boundaryLeafShared := by
  funext prog layout alpha beta vals source point
  exact (boundaryLeafShared_eq prog layout alpha beta vals source point).symm

/-- Share public column and address images between both directions of each boundary. -/
@[macro_inline] def boundaryLeaves (prog : Semantics.Program) (layout : Layout) (alpha : Fin 4 → E) (beta : E)
    (vals : BoundaryValues) (point : List E) : Source → E :=
  let columns := codeColumns prog (point.take prog.logSize)
  let codeIndex := indexColumnWord prog.logSize (point.take prog.logSize)
  let memoryIndex := indexColumnWord layout.memoryLog (point.take layout.memoryLog)
  fun source => match source with
  | .bytecode push => beta - fingerprintE alpha (fun i =>
      if i.val = 0 then ofK (gpow 2)
      else if i.val = 1 then codeIndex
      else if i.val = 2 then if push then 1 else vals .bytecodeFinalize
      else if h : 3 ≤ i.val ∧ i.val < 14 then columns[(⟨i.val-3,by omega⟩ : Fin 11)]
      else 0)
  | .memory push => beta - fingerprintE alpha (fun i =>
      if i.val = 0 then ofK (gpow 1)
      else if i.val = 1 then memoryIndex
      else if i.val = 2 then if push then 1 else vals .memoryFinalize
      else if h : 3 ≤ i.val ∧ i.val < 6 then vals (.memory ⟨i.val-3,by omega⟩) else 0)
  | other => Bus.boundaryLeaf prog layout alpha beta vals other (point.take (other.height layout prog))
/-- Shared boundary images equal every boundary leaf at its prescribed low-coordinate point. -/
theorem boundaryLeaves_eq (prog : Semantics.Program) (layout : Layout) (alpha : Fin 4 → E) (beta : E)
    (vals : BoundaryValues) (point : List E) (source : Source) :
    boundaryLeaves prog layout alpha beta vals point source =
      Bus.boundaryLeaf prog layout alpha beta vals source (point.take (source.height layout prog)) := by
  rw [← boundaryLeafShared_eq]
  cases source <;> rfl
/-- Prepare public boundary images and source metadata once across all three bus sides. -/
@[macro_inline] def publicParts (prog : Semantics.Program) (layout : Layout) (alpha : Fin 4 → E) (beta : E)
    (point : List E) (vals : BoundaryValues) : Fin 3 → E :=
  let leaves := boundaryLeaves prog layout alpha beta vals point
  let sources := Vector.ofFn (sortedSources layout prog)
  let depth := layout.busDepth prog
  fun side =>
    (Bus.sumBlocksWord depth prog layout point (fun source => leaves source +
      Bus.paddingCorrection layout alpha beta source (point.take (source.height layout prog))) sources[side] 0).toField +
    (1 - (Bus.sumBlocksWord depth prog layout point (fun _ => 1) sources[side] 0).toField)
/-- Shared boundary and source preparation preserves each public bus contribution. -/
theorem publicParts_eq (prog : Semantics.Program) (layout : Layout) (alpha : Fin 4 → E) (beta : E)
    (point : List E) (vals : BoundaryValues) (side : Fin 3) :
    publicParts prog layout alpha beta point vals side = Bus.publicPart prog layout alpha beta point vals side := by
  simp only [publicParts, boundaryLeaves_eq, Fin.getElem_fin, Vector.getElem_ofFn,
    Bus.sumBlocksWord_eq, Bus.sumBlocksAt_eq, Bus.publicPart]
/-- Cache all public bus remainders while sharing their boundary images. -/
def busResult (prog : Semantics.Program) (layout : Layout) (alpha : Fin 4 → E) (beta : E)
    (claim : GrandProduct.Claim) (vals : BoundaryValues) (active : Bool) : Bus.Output :=
  let publicValues := publicParts prog layout alpha beta claim.point vals
  let remainders := Vector.ofFn fun side => claim.values side - publicValues side
  ⟨alpha, beta, claim.point, (fun side => remainders[side]), vals, active⟩
/-- Preparing bus remainders preserves every output field exactly. -/
theorem busResult_eq (prog : Semantics.Program) (layout : Layout) (alpha : Fin 4 → E) (beta : E)
    (claim : GrandProduct.Claim) (vals : BoundaryValues) (active : Bool) :
    busResult prog layout alpha beta claim vals active = Bus.output prog layout alpha beta claim vals active := by
  simp only [busResult, Fin.getElem_fin, Vector.getElem_ofFn, publicParts_eq, Bus.output]

/-- The compiled bus endpoint shares the exact public boundary images. -/
@[csimp] theorem busResult_code : Bus.output = busResult := by
  funext prog layout alpha beta claim vals active
  exact (busResult_eq prog layout alpha beta claim vals active).symm

/-- Evaluate the parsed bus endpoint with shared public bytecode tensors. -/
def busOutputShared (prog : Semantics.Program) (layout : Layout)
    (path : (Bus.protocol prog layout).tree.ExecutionPath) : Option Bus.Output :=
  dsimp% only [Bus.outputClaim]
    (Bus.outputClaim prog layout path)
/-- Shared boundary evaluation retains the exact bus endpoint. -/
@[csimp] theorem busOutput_shared : Wire.busOutput = busOutputShared := by
  funext prog layout path
  rfl
/-- Evaluate a terminal row using prepared source order and one shared bus depth. -/
def rowValueSources (prog : Semantics.Program) (layout : Layout) (bus : Bus.Output) (xi : E)
    (depth : Nat) (sources : Fin 3 → List Source) (t : Fin 6) (values : Nat → E) : E :=
  (∑ i : Fin (opcodeOperations (tableOpcode t)).constraints.length,
    xi ^ (constraintOffsetExec t + i.val) * rowEval t values (opcodeOperations (tableOpcode t)).constraints[i]) +
    ∑ side : Fin 3, xi ^ (constraintCountExec + side.val) *
      (Bus.sumBlocksWord depth prog layout bus.point (fun source => match source with
        | .table j _ | .count j _ => if j = t then Bus.form bus.alpha bus.beta source values else 0
        | _ => 0) (sources side) 0).toField
/-- Prepared public source metadata retains the terminal row formula exactly. -/
theorem rowValueSources_eq (prog : Semantics.Program) (layout : Layout) (bus : Bus.Output) (xi : E)
    (t : Fin 6) (values : Nat → E) :
    rowValueSources prog layout bus xi (layout.busDepth prog) (sortedSources layout prog) t values =
      TableSumcheck.rowValueExec prog layout bus xi t values := by
  simp only [rowValueSources, TableSumcheck.rowValueExec, Bus.sumBlocksWord_eq,
    Bus.sumBlocksAt_eq, Bus.tableForm]
  rfl
/-- Share all three public source lists and the bus depth across the six terminal table rows. -/
def tableFormulaSources (prog : Semantics.Program) (layout : Layout) (bus : Bus.Output) (xi : E)
    (point : List E) (values : TableSumcheck.Values) : E :=
  let sources := Vector.ofFn (sortedSources layout prog)
  let depth := layout.busDepth prog
  ∑ t : Fin 6, TableSumcheck.tableWeight layout bus t point *
    rowValueSources prog layout bus xi depth (fun side => sources[side]) t (TableSumcheck.valuesAt values t)
/-- Shared source preparation preserves the complete terminal table equation. -/
theorem tableFormulaSources_eq (prog : Semantics.Program) (layout : Layout) (bus : Bus.Output) (xi : E)
    (point : List E) (values : TableSumcheck.Values) :
    tableFormulaSources prog layout bus xi point values = TableSumcheck.formula prog layout bus xi point values := by
  simp only [tableFormulaSources, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, rowValueSources_eq,
    ← TableSumcheck.rowValue_code, TableSumcheck.formula]

/-- Parse table rounds with a prepared public source metadata. -/
def tableRoundsSources (prog : Semantics.Program) (layout : Layout) (bus : Bus.Output) (xi : E) :
    (n : Nat) → List E → E → Bool → (TableSumcheck.roundsProtocol n).tree.ExecutionPath →
      Option TableSumcheck.Output
  | 0, point, current, active, path => some
    ⟨bus, TableSumcheck.finalClaims layout point.reverse path.1,
      active && decide (tableFormulaSources prog layout bus xi point.reverse path.1 = current)⟩
  | n+1, point, current, active, path => match path with
    | ⟨_, none, _⟩ => none
    | ⟨message, some r, rest⟩ => tableRoundsSources prog layout bus xi n (point ++ [r])
      (TableSumcheck.messageOps.evaluate current message r)
      (active && TableSumcheck.messageOps.accept current message) rest

/-- Prepared terminal evaluation preserves every sumcheck round and abort branch. -/
theorem tableRoundsSources_eq (prog : Semantics.Program) (layout : Layout) (bus : Bus.Output) (xi : E)
    (n : Nat) (point : List E) (current : E) (active : Bool)
    (path : (TableSumcheck.roundsProtocol n).tree.ExecutionPath) :
    tableRoundsSources prog layout bus xi n point current active path =
      TableSumcheck.roundsOutput prog layout bus xi n point current active path := by
  induction n generalizing point current active with
  | zero => simp only [tableRoundsSources.eq_1, TableSumcheck.roundsOutput.eq_1, tableFormulaSources_eq]
  | succ n ih =>
    rcases path with ⟨message, challenge, rest⟩
    cases challenge with
    | none => rfl
    | some r => exact ih _ _ _ _

/-- Parse the table endpoint with shared public source metadata. -/
def tableOutputSources {prog : Semantics.Program} {layout : Layout} (bus : Option Bus.Output)
    (path : (TableSumcheck.protocol layout).tree.ExecutionPath) : Compose.TableOutput :=
  match bus with
  | none => none
  | some bus => tableRoundsSources prog layout bus path.1 layout.maxHeight []
      (TableSumcheck.target bus path.1) bus.active path.2

/-- The native table parser preserves its exact specification endpoint. -/
@[csimp] theorem tableOutput_sources : @Wire.tableOutput = @tableOutputSources := by
  funext prog layout bus path
  cases bus with
  | none => rfl
  | some bus => exact (tableRoundsSources_eq prog layout bus _ _ _ _ _ _).symm
/-- Compute the outer endpoint with prepared public bytecode-column evaluation. -/
def outerOutputShared (prog : Semantics.Program) (layout : Layout) (p : Nat)
    (path : (Compose.outerProtocol prog layout p).tree.ExecutionPath) : Compose.OuterOutput p :=
  dsimp% only [Wire.outerOutput] (Wire.outerOutput prog layout p path)
/-- Shared public tensors preserve every outer endpoint projection. -/
@[csimp] theorem outerOutput_shared : Wire.outerOutput = outerOutputShared := by
  funext prog layout p path
  rfl
end LeanVmSecurity.Wire.WordOuter
