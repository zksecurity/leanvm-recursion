/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.GkrRuns

/-! The three product trees and their common radix-four GKR descent. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
set_option maxRecDepth 16384

/-- The shared claim and writer at a product-tree layer boundary. -/
structure GkrLayerState where
  /-- Remaining binary product levels above the leaves. -/
  layer : Nat
  /-- Recycled low-variable-first evaluation point. -/
  point : Array Scalar
  /-- Three claims at the recycled point. -/
  values : Vector Scalar 3
  /-- Transcript after the completed layers. -/
  writer : Writer

/-- Descend one odd binary or even radix-four product layer. -/
def gkrLayer (depth : Nat) (levels : Vector (Array (Array Scalar)) 3) (state : GkrLayerState) :
    Except String GkrLayerState := do
  let (lambda, sampled) := state.writer.sample
  let roundCount := depth - state.layer
  if state.layer % 2 == 1 then
    let tails : Vector (Vector Scalar 2) 3 := Vector.ofFn fun s =>
      let below := (levels[s])[state.layer - 1]!
      #v[below[0]?.getD one, below[1]?.getD one]
    let writer := tails.toArray.foldl (fun w tail => w.writeAll tail.toArray) sampled
    let (r, writer) := writer.sample
    return ⟨state.layer - 1, #[r], Vector.ofFn (fun s => interpolate (tails[s])[0] (tails[s])[1] r), writer⟩
  else
    let children ← (Vector.ofFn fun s : Fin 3 =>
      let explicit := (levels[s])[state.layer - 2]!
      explicit ++ Array.replicate (4 * 2 ^ roundCount - explicit.size) one).mapM ScalarBuffer.ofArray
    let rounds ← gkrRounds state.point lambda roundCount ⟨children, #[], sampled⟩
    let writer := rounds.children.toArray.foldl (fun w tail => w.writeAll tail.toArray) rounds.writer
    let (low, writer) := writer.sample
    let (high, writer) := writer.sample
    let values := Vector.ofFn fun s =>
      let tail := rounds.children[s].toArray
      interpolate (interpolate tail[0]! tail[1]! low) (interpolate tail[2]! tail[3]! low) high
    return ⟨state.layer - 2, #[low, high] ++ rounds.point, values, writer⟩

/-- Execute the complete ordered sequence of product-tree layer descents. -/
def gkrLayers (depth : Nat) (levels : Vector (Array (Array Scalar)) 3) :
    Nat → GkrLayerState → Except String GkrLayerState
  | 0, state => .ok state
  | count + 1, state => do
    let next ← gkrLayer depth levels state
    gkrLayers depth levels count next

/-- Descend the three product trees, sending only one push/pull root. -/
def proveGkr (depth : Nat) (leaves : Vector (Array Scalar) 3) (writer : Writer) :
    Except String (GkrResult × Writer) := do
  if leaves.toArray.any (fun values => 2 ^ depth < values.size) then
    throw "leaf prefix exceeds the announced tree depth"
  let levels : Vector (Array (Array Scalar)) 3 := leaves.map (productTree depth)
  let roots : Vector Scalar 3 := Vector.ofFn fun s => (((levels[s])[depth]!)[0]?).getD one
  unless equal roots[0] roots[1] do throw "unbalanced push/pull product"
  let state ← gkrLayers depth levels ((depth + 1) / 2)
    ⟨depth, #[], roots, writer.writeAll #[roots[0], roots[2]]⟩
  return (⟨roots, state.point, state.values⟩, state.writer)

end LeanVmSecurity.Prover.Bus
