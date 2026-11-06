/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.FinalMemory
public import LeanVmSecurity.Arithmetization.Statement

/-! Typed decoding of canonical logical row encodings. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- A canonical typed row decodes to its original value. -/
theorem valueFromOffset_encoded {M : TypeMap} [ProvableType M] (row : M K) (data : ProverData K) :
    valueFromOffset M 0 (Environment.fromArray (toElements row).toArray data) = row := by
  unfold valueFromOffset
  have coordinates : (Vector.mapRange (size M) (fun i =>
      (Environment.fromArray (toElements row).toArray data).get (0 + i))) = toElements row := by
    ext i hi
    simp only [Vector.getElem_mapRange, Nat.zero_add,
      getElem?_pos (toElements row).toArray i (by simpa using hi), Option.getD_some]
    rfl
  rw [coordinates, ProvableType.fromElements_toElements]

/-- Keccak's typed encoder uses the production metadata, counts and lane order. -/
theorem keccakRow_array (r : KeccakRow K) :
    (toElements r).toArray = #[r.pc, r.fp] ++ r.om.toArray ++
      #[r.otail, r.ob8, r.ocap, r.oout, r.oddIn, r.oddOut, r.free] ++ r.counts.toArray ++
      r.input.toArray ++ r.middle.toArray ++ r.output.toArray := by
  obtain ⟨pc, fp, om, tail, b8, cap, out, oi, oo, free, counts, input, middle, output⟩ := r
  apply Array.toList_inj.mp
  simp only [Vector.toList_toArray, circuit_norm, Array.toList_append]
  rfl

/-- The generator's Keccak row is the canonical encoding of its typed metadata and lanes. -/
theorem keccak_step_row (memory : Memory) (source : Regs K) (om : Fin 4 → K)
    (tail b8 cap out : K) (oi oo : Bool) (counts : Array K) (rbc : K)
    (shape : counts.size = 26) :
    let inputs := fun c : Fin 13 => finalWord memory
      ((keccakAddresses source.fp om tail b8 cap)[c.val]'(by simp [keccakAddresses]))
    let input := cellsToState oi inputs
    let row : KeccakRow K := ⟨source.pc, source.fp, Vector.ofFn om, tail, b8, cap, out,
      if oi then 1 else 0, if oo then 1 else 0,
      if oi then (inputs 0).limb 0 else (inputs 8).limb 1,
      ⟨counts.push rbc, by simp only [Array.size_push, shape]⟩,
      Vector.ofFn (fun i => wordLane (input i)),
      Vector.ofFn (fun i => wordLane (keccakMiddle input i)),
      Vector.ofFn (fun i => wordLane (keccakState input i))⟩
    (Step.row memory ⟨source, .keccak om tail b8 cap out oi oo, counts, rbc⟩) =
      (toElements row).toArray := by
  dsimp only
  rw [keccakRow_array]
  simp only [Step.row, keccakAddresses_read, Id.run_pure, Vector.toArray_ofFn,
    Array.push_eq_append, Array.append_assoc]

/-- Encoding a complete word-state as field lanes preserves the whole state function. -/
theorem keccakLaneState_ofFn (state : KeccakState) :
    keccakLaneState (Vector.ofFn (fun i => wordLane (state i))) = state := by
  funext i
  simp only [keccakLaneState, Vector.getElem_ofFn, laneWord_wordLane]

end LeanVmSecurity.Prover
