/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.PcsNativeRefinement
public import LeanVmSecurity.Prover.PcsNativeDispatch
public import LeanVmSecurity.Prover.Keccak.Native
public import LeanVmSecurity.Prover.Commitment
public import LeanVmSecurity.Wire.PublicInput

/-! Complete native proofs retaining every private commitment tree. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field BF64 Bus

/-- Serialized honest proof and complete private commitment data in transcript order. -/
structure RetainedProof where
  /-- Canonical production proof bytes. -/
  bytes : ByteArray
  /-- Complete payloads and cached nodes for every announced commitment. -/
  trees : Array CompStark.Keccak.Merkle.Subtree

/-- Run the production WHIR boundaries, retaining each freshly committed tree once. -/
def retainedWhir (logN : Nat) (initial : Commitment.Initial)
    (table weight : Array Scalar) (writer : Keccak.Writer) : Except String RetainedProof := do
  if hlog : 15 ≤ logN ∧ logN ≤ 28 then
    if hr : 1 ≤ initial.rate ∧ initial.rate ≤ 4 then
      let counts := Instance.productionQueries ⟨initial.rate-1, by omega⟩ ⟨logN-15, by omega⟩
      let mut state : PcsNative.PhaseState :=
        ⟨logN-6, initial.rate, table, weight, writer, #[],
          #[("lane rounds", writer.stream.size)], initial.tree, 64-initial.live⟩
      let mut trees := #[initial.tree]
      for (count, level) in counts.zipIdx do
        let terminal := state.vars ≤ 5
        state ← (PcsNative.phaseM (M := Id) (fun _ _ => pure ()) level count state).run
        if !terminal then trees := trees.push state.previous
      return ⟨PcsNative.serialize ⟨state.writer, state.openings, state.boundaries⟩, trees⟩
    else throw "initial inverse rate outside the production query table"
  else throw "opening dimension outside the production query table"

/-- Generate a complete proof from the source execution, retaining the prover's actual trees. -/
def proveRetained (prog : Semantics.Program) (publicInput : Semantics.PublicInput)
    (machine : Fast.Native.Machine (2 ^ 16)) (stack : ByteArray) : Except String RetainedProof := do
  let input := inputOfMachine prog 16 machine
  let log := Fast.stackLog prog input.layout
  let initial ← Commitment.fromBytes (log-6) 1 stack
  let digest : Commit.Digest :=
    ⟨initial.tree.2.root.val.data, by simpa only [ByteArray.size] using initial.tree.2.root.property⟩
  let bytecode := Commit.programBytes prog
  let statement := Wire.publicInputBytes publicInput
  let seed := Transcript.seed bytecode (Vector.ofFn fun i : Fin 32 => statement[i.val]!)
  let announcements := #[base ⟨16⟩] ++
    (Array.ofFn fun i : Fin 6 => base ⟨(input.layout.executed i).toUInt64⟩) ++ #[one]
  let writer := (Writer.mk seed #[] #[]).writeAll announcements
  let writer := writer.writeAll ((Commit.digestScalars digest).map WordExt3.ofField).toArray
  let (bus, writer) ← prove prog input writer
  let (tables, writer) ← proveTables prog input bus writer
  let (rPI, writer) := writer.sample
  let preceding := (Instance.pieces prog input.layout).take
    ((Instance.pieces prog input.layout).idxOf Instance.Piece.keccak)
  let offset := (preceding.map fun piece => 2 ^ piece.height prog input.layout).sum
  let nLog := input.layout.height 5
  let qkeccak := Array.ofFn fun i : Fin (2 ^ (nLog+6)) => Commit.readWord stack (8*(offset+i.val))
  let sliced := Keccak.buildWitness nLog qkeccak
  let gkrWriter : Keccak.Writer := ⟨PcsTransport.duplexState writer.state, writer.stream, writer.challenges⟩
  let reduction := Keccak.prove gkrWriter sliced qkeccak
    (tables.point.extract 0 nLog) ((tables.values[5]).extract 39 64)
  let points ← PcsNative.claims prog input bus tables rPI reduction offset
  let ringPoint := reduction.openings.inputPoint.extract 0 4 ++
    reduction.finalClaim.point.extract 0 (reduction.finalClaim.point.size-1) ++
    reduction.openings.inputPoint.extract 4 10
  let (prepared, laneWriter) := PcsNative.setup points.size reduction.writer
  let basis ← PcsNative.prepareOpeningBasis log stack points ringPoint offset prepared
  let (table, weight, writer) := PcsNative.factoredLaneRounds basis laneWriter
  retainedWhir log initial table weight writer

end LeanVmSecurity.Prover
