/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.PcsNativeRefinement
public import LeanVmSecurity.Prover.PcsNativeDispatch
public import LeanVmSecurity.Prover.Keccak.SharedTable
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
def retainedWhir (workers logN : Nat) (initial : Commitment.Initial)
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
        state ← (PcsNative.phaseM (M := Id) (fun _ _ => pure ()) workers level count state).run
        if !terminal then trees := trees.push state.previous
      return ⟨PcsNative.serialize ⟨state.writer, state.openings, state.boundaries⟩, trees⟩
    else throw "initial inverse rate outside the production query table"
  else throw "opening dimension outside the production query table"

/-- Generate a complete proof with phase observation, retaining the prover's actual trees. -/
def proveRetainedM {M : Type → Type} [Monad M] (mark : String → Bool → M Unit) (workers : Nat)
    (memoryLog : Nat) (loaded : Commit.LoadedProgram) (publicInput : Semantics.PublicInput)
    (machine : Fast.Native.Machine (2 ^ memoryLog)) (stack : ByteArray) : ExceptT String M RetainedProof := do
  let prog := loaded.program
  let input ← PcsNative.measured mark "logical rows" fun _ => .ok (inputOfMachine prog memoryLog machine)
  let log := Fast.stackLog prog input.layout
  let initial ← PcsNative.measured mark "Commit" fun _ => Commitment.fromBytes workers (log-6) 1 stack
  let digest : Commit.Digest :=
    ⟨initial.tree.2.root.val.data, by simpa only [ByteArray.size] using initial.tree.2.root.property⟩
  let seed ← PcsNative.measured mark "transcript seed" fun _ =>
    let bytecode := loaded.bytes
    let statement := Wire.publicInputBytes publicInput
    .ok (Transcript.seed bytecode (Vector.ofFn fun i : Fin 32 => statement[i.val]!))
  let announcements := #[base ⟨memoryLog.toUInt64⟩] ++
    (Array.ofFn fun i : Fin 6 => base ⟨(input.layout.executed i).toUInt64⟩) ++ #[one]
  let writer := (Writer.mk seed #[] #[]).writeAll announcements
  let writer := writer.writeAll ((Commit.digestScalars digest).map WordExt3.ofField).toArray
  let (bus, writer) ← PcsNative.measured mark "Prove bus" fun _ => prove prog input writer
  let (tables, writer) ← PcsNative.measured mark "Prove constraints" fun _ => proveTables prog input bus writer
  let (rPI, writer) := writer.sample
  let preceding := (Instance.pieces prog input.layout).take
    ((Instance.pieces prog input.layout).idxOf Instance.Piece.keccak)
  let offset := (preceding.map fun piece => 2 ^ piece.height prog input.layout).sum
  let nLog := input.layout.height 5
  let reduction ← PcsNative.measured mark "Keccak reduction" fun _ =>
    let qkeccak := Array.ofFn fun i : Fin (2 ^ (nLog+6)) => Commit.readWord stack (8*(offset+i.val))
    let sliced := Keccak.buildWitness nLog qkeccak
    let gkrWriter : Keccak.Writer := ⟨PcsTransport.duplexState writer.state, writer.stream, writer.challenges⟩
    .ok (Keccak.prove gkrWriter sliced qkeccak
      (tables.point.extract 0 nLog) ((tables.values[5]).extract 39 64))
  let points ← PcsNative.measured mark "opening claims" fun _ => PcsNative.claims prog input bus tables rPI reduction offset
  let ringPoint := reduction.openings.inputPoint.extract 0 4 ++
    reduction.finalClaim.point.extract 0 (reduction.finalClaim.point.size-1) ++
    reduction.openings.inputPoint.extract 4 10
  let (prepared, laneWriter) := PcsNative.setup points.size reduction.writer
  let basis ← PcsNative.measured mark "Basis" fun _ =>
    PcsNative.prepareOpeningBasis log stack points ringPoint offset prepared
  let (table, weight, writer) ← PcsNative.measured mark "lane rounds" fun _ =>
    .ok (PcsNative.factoredLaneRounds basis laneWriter)
  PcsNative.measured mark "WHIR" fun _ => retainedWhir workers log initial table weight writer

/-- Generate a complete proof from the source execution, retaining the prover's actual trees. -/
def proveRetained (workers memoryLog : Nat) (loaded : Commit.LoadedProgram) (publicInput : Semantics.PublicInput)
    (machine : Fast.Native.Machine (2 ^ memoryLog)) (stack : ByteArray) : Except String RetainedProof :=
  (proveRetainedM (M := Id) (fun _ _ => pure ()) workers memoryLog loaded publicInput machine stack).run

end LeanVmSecurity.Prover
