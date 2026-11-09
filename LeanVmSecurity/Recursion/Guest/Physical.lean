/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Recursion.Guest.Reader
public import LeanVmSecurity.Instance.Cached
set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization
/-- The interpreted execution has exactly the announced number of opcode rows. -/
theorem interpreted_occurrence_count (prog : Program) (layout : Layout)
    (q : Whir.Table K (Instance.stackVars prog layout)) :
    (Instance.interpret prog layout q).execution.occurrences.length =
      (opcodes.map fun op => layout.executed (Instance.opcodeTable op)).sum := by
  simp only [Witness.occurrences, List.length_flatMap, List.length_map, List.length_finRange,
    Instance.interpret, List.length_take, Instance.logicalRows, List.length_ofFn,
    Nat.min_eq_left (Instance.executed_le_height _ _)]
/-- Decode physical memory with its exact replay bound without constructing logical opcode cells. -/
def decodePhysical (setup : Setup) (bytecode : ByteArray) (layout : Layout)
    (q : Whir.Table K (Instance.stackVars setup.program layout)) : Except String (Decoded setup) :=
  let memory := Instance.memoryRowsShared setup.program layout q
  let image := Commit.leafBytes (memory.toList.flatMap fun row => row.toList)
  let fuel := (opcodes.map fun op => layout.executed (Instance.opcodeTable op)).sum + 1
  decodeImage setup bytecode (min layout.memoryLog maxLogMem) fuel (imageInput image) image
/-- Physical decoding preserves every reader check, error and decoded record. -/
theorem decodePhysical_eq (setup : Setup) (bytecode : ByteArray) (layout : Layout)
    (q : Whir.Table K (Instance.stackVars setup.program layout)) :
    decodePhysical setup bytecode layout q =
      decodeStack setup bytecode (Instance.interpretShared setup.program layout q) := by
  rw [Instance.interpretShared_eq, decodeStack, interpreted_occurrence_count]
  simp only [decodePhysical, stackImage, Instance.interpret, Instance.memoryRowsShared_eq,
    Instance.memRows_proverData, imageOf, Instance.memoryRows, Array.size_ofFn,
    Nat.log_pow (by decide : 1 < 2)]
/-- Decode one extracted witness in physical coordinate order. -/
def decodeWitness (setup : Setup) (bytecode : ByteArray) (witness : Witness setup) :
    Except String (Decoded setup) :=
  let permutation := Compose.initialPermutation witness.node.base.schedule
  decodePhysical setup bytecode witness.announcement.val.layout
    (fun u => witness.stack (u ∘ permutation))

/-- Direct witness decoding agrees with the guest reader on its full interpreted stack. -/
theorem decodeWitness_eq (setup : Setup) (bytecode : ByteArray) (witness : Witness setup) :
    decodeWitness setup bytecode witness = decodeStack setup bytecode witness.interpret := by
  unfold decodeWitness
  rw [decodePhysical_eq]
  rfl

/-- The concrete guest data read directly from an extracted witness's physical memory. -/
def readWitness (setup : Setup) (bytecode : ByteArray) (witness : Witness setup) : GuestData setup :=
  match decodeWitness setup bytecode witness with
  | .ok decoded => decoded.data
  | .error _ => rejectedData setup

/-- Physical witness reads preserve the concrete guest interface, including rejection. -/
theorem readWitness_eq (setup : Setup) (witness : Witness setup) :
    readWitness setup setup.bytecode witness = (interface setup).read witness.interpret := by
  simp only [readWitness, decodeWitness_eq, interface]
  rfl

end LeanVmSecurity.Recursion.GuestReader
