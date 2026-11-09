/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Keccak.Native

/-! Consecutive repeated endpoint runs with equality weights accumulated before products. -/
@[expose] public section
set_option maxRecDepth 32768
namespace LeanVmSecurity.Prover.Keccak
open BF64
/-- Add one equality-weighted complete endpoint pair. -/
def addWeightedEndpoints (sums endpoints : W × W) (weight : W) : W × W :=
  (WordExt3.add sums.1 (WordExt3.mul weight endpoints.1),
    WordExt3.add sums.2 (WordExt3.mul weight endpoints.2))
/-- One consecutive run of equal endpoint pairs and its combined equality weight. -/
structure EndpointWeightRun where
  /-- Exact selected and leading coefficients. -/
  endpoints : W × W
  /-- Combined equality weight. -/
  weight : W
/-- Completed weighted contributions and the pending equal-endpoint run. -/
structure EndpointRunState where
  /-- Completed weighted endpoint contributions. -/
  sums : W × W
  /-- Pending consecutive endpoint run. -/
  pending : Option EndpointWeightRun
/-- Include the pending run's complete weighted contribution. -/
def finishEndpointRun (state : EndpointRunState) : W × W :=
  match state.pending with
  | none => state.sums
  | some pending => addWeightedEndpoints state.sums pending.endpoints pending.weight
/-- Accumulate logical equality weights before multiplying a repeated padding endpoint pair. -/
def pushEndpointRun (state : EndpointRunState) (endpoints : W × W) (weight : W) : EndpointRunState :=
  match state.pending with
  | none => ⟨state.sums,some ⟨endpoints,weight⟩⟩
  | some pending => if endpoints = pending.endpoints then
      ⟨state.sums,some ⟨endpoints,WordExt3.add pending.weight weight⟩⟩
    else ⟨finishEndpointRun state,some ⟨endpoints,weight⟩⟩
/-- Combining a repeated endpoint run retains both complete weighted endpoint sums. -/
theorem finish_pushEndpointRun (state : EndpointRunState) (endpoints : W × W) (weight : W) :
    finishEndpointRun (pushEndpointRun state endpoints weight) =
      addWeightedEndpoints (finishEndpointRun state) endpoints weight := by
  cases state with
  | mk sums pending =>
    cases pending with
    | none => rfl
    | some pending =>
      by_cases same : endpoints = pending.endpoints
      · subst endpoints
        simp only [pushEndpointRun,ite_true,finishEndpointRun,addWeightedEndpoints]
        apply Prod.ext <;> apply WordExt3.toField_injective <;>
          simp only [WordExt3.toField_add,WordExt3.toField_mul] <;> ring
      · simp only [pushEndpointRun,same,ite_false,finishEndpointRun]
/-- Every ordered run accumulation has the exact complete elementwise weighted sum. -/
theorem finish_endpointRuns_fold (endpoints : Nat → W × W) (eq : Array W)
    (indices : List Nat) (state : EndpointRunState) :
    finishEndpointRun (indices.foldl (fun state row => pushEndpointRun state (endpoints row) eq[row]!) state) =
      indices.foldl (fun sums row => addWeightedEndpoints sums (endpoints row) eq[row]!) (finishEndpointRun state) := by
  induction indices generalizing state with
  | nil => rfl
  | cons row indices ih => rw [List.foldl_cons,ih,finish_pushEndpointRun,List.foldl_cons]
/-- Sum the equality weights of each consecutive repeated padding pair before its field products. -/
@[specialize] def weightedEndpointRuns (count : Nat) (endpoints : Nat → W × W) (eq : Array W) : W × W :=
  finishEndpointRun ((List.range count).foldl (fun state row => pushEndpointRun state (endpoints row) eq[row]!)
    ⟨(lane 0,lane 0),none⟩)
/-- Run aggregation preserves the entire ordered equality-weighted endpoint specification. -/
theorem weightedEndpointRuns_eq (count : Nat) (endpoints : Nat → W × W) (eq : Array W) :
    weightedEndpointRuns count endpoints eq =
      (List.range count).foldl (fun sums row => addWeightedEndpoints sums (endpoints row) eq[row]!) (lane 0,lane 0) :=
  finish_endpointRuns_fold endpoints eq (List.range count) ⟨(lane 0,lane 0),none⟩
end LeanVmSecurity.Prover.Keccak
