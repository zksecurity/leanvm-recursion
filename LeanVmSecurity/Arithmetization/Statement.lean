/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Clean.Circuit.Extensions
public import LeanVmSecurity.Arithmetization.Bus
public import LeanVmSecurity.Arithmetization.Tables.Xor
public import LeanVmSecurity.Arithmetization.Tables.MulNative
public import LeanVmSecurity.Arithmetization.Tables.SetConstant
public import LeanVmSecurity.Arithmetization.Tables.Deref
public import LeanVmSecurity.Arithmetization.Tables.Jump
public import LeanVmSecurity.Arithmetization.Tables.Keccak

/-! The semantic witness retained by the outer knowledge certificate: the six table assignments, one committed memory image, public bytecode, finalize counters, and the separate Keccak permutation relation. The bytecode and memory boundary blocks are constructed from those arrays, with no prover-selected seed values. -/

@[expose] public section

namespace LeanVmSecurity.Arithmetization

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The six instruction tables, in opcode order. -/
def opcodes : List Opcode := [.xor, .mulNative, .setConstant, .deref, .jump, .keccak]

/-- Flatten a Clean component's row operations with its input at zero and its local witnesses following the input. -/
def operationsOf {Input : TypeMap} [ProvableType Input]
    (circuit : GeneralFormalCircuit K Input Regs) : Operations K :=
  (circuit.main (varFromOffset Input 0)).operations (size Input)

/-- The actual Clean operations for each opcode, including memory/bytecode flushes. -/
def opcodeOperations : Opcode → Operations K
  | .xor => operationsOf xorTable
  | .mulNative => operationsOf mulTable
  | .setConstant => operationsOf setTable
  | .deref => operationsOf derefTable
  | .jump => operationsOf jumpTable
  | .keccak => operationsOf keccakTable

/-- Total logical row width; `JUMP` includes its inverse/indicator witnesses and Keccak includes virtual output lanes. -/
def opcodeWidth : Opcode → ℕ
  | .xor => size XorRow
  | .mulNative => size MulRow
  | .setConstant => size SetRow
  | .deref => size DerefRow
  | .jump => size JumpRow + 2
  | .keccak => size KeccakRow

/-- A concrete assignment for all six tables. Keccak output coordinates are logical witness values, with their opening claims deferred to GKR rather than included in the committed 90-column prefix. -/
structure Witness (prog : Program) where
  /-- Prover data containing the three-limb committed memory array. -/
  data : ProverData K
  /-- Row arrays, including each circuit's local witnesses. -/
  rows : Opcode → List (Array K)
  /-- Memory finalize-count column, indexed by the same image as the seed block. -/
  memoryFinalize : Fin (2 ^ (imageOf data).1) → K
  /-- Public bytecode finalize-count column. -/
  bytecodeFinalize : Fin (2 ^ prog.logSize) → K

/-- The specification places JUMP's inverse and indicator before its four counts. Clean places those two local witnesses after the twelve input columns. -/
def jumpCircuitColumn (j : ℕ) : ℕ :=
  if j < 8 then j else if j < 12 then j + 2 else if j < 14 then j - 4 else j

/-- The row environment uses one shared committed image and the specification's physical column order. JUMP's inverse/indicator are routed to Clean's local witness slots. -/
def Witness.environment {prog : Program} (w : Witness prog) (op : Opcode)
    (row : Array K) : Environment K :=
  if op = .jump then ⟨fun j ↦ row[jumpCircuitColumn j]?.getD 0, w.data⟩
  else Environment.fromArray row w.data

/-- All row-local constraints hold, without granting any lookup or state guarantee. -/
def Witness.TableConstraints {prog : Program} (w : Witness prog) : Prop :=
  ∀ op, ∀ row ∈ w.rows op,
    row.size = opcodeWidth op ∧
      (opcodeOperations op).ConstraintsHold (w.environment op row)

/-- Evaluated interactions from all six instruction tables. Each occurrence retains its natural multiplicity. -/
def Witness.interactions {prog : Program} (w : Witness prog) : List (Interaction K) :=
  opcodes.flatMap fun op ↦ (w.rows op).flatMap fun row ↦
    (opcodeOperations op).interactionValues (w.environment op row)

/-- Decode the coordinates of an evaluated interaction to its typed message. The concrete opcode operations fix its arity. -/
def interactionMessage {Message : TypeMap} [ProvableType Message]
    (i : Interaction K) : Message K :=
  fromElements (.ofFn fun j ↦ i.msg[j.val]?.getD 0)

/-- Instruction-row messages on the named channel and explicit Clean direction. Direction never comes from a field-valued multiplicity. -/
def Witness.messages {prog : Program} (w : Witness prog)
    {Message : TypeMap} [ProvableType Message] (channel : Channel K Message)
    (direction : Channel.Direction) : List (Message K) :=
  (w.interactions.filter fun i ↦ i.channel.name = channel.name ∧ i.direction = direction).map
    interactionMessage

/-- The bus determined by table flushes and canonical public/image seed and finalize blocks. Memory is write-once: both sides refer to the same value at each address. -/
def Witness.bus {prog : Program} (w : Witness prog) : Bus where
  state :=
    ⟨Regs.initial :: w.messages StatePush .push,
      Regs.final prog :: w.messages StatePull .pull⟩
  memory :=
    ⟨(List.ofFn fun i ↦ (⟨gpow i, 1, #v[((imageOf w.data).2 i).limb 0,
        ((imageOf w.data).2 i).limb 1, ((imageOf w.data).2 i).limb 2]⟩ : MemMsg K)) ++
        w.messages MemPush .push,
      w.messages MemPull .pull ++
        (List.ofFn fun i ↦ (⟨gpow i, w.memoryFinalize i,
          #v[((imageOf w.data).2 i).limb 0, ((imageOf w.data).2 i).limb 1,
            ((imageOf w.data).2 i).limb 2]⟩ : MemMsg K))⟩
  bytecode :=
    ⟨(List.ofFn fun i ↦ (⟨gpow i, 1, (entry (prog.code i))[0],
        .ofFn fun j ↦ (entry (prog.code i))[j.val + 1]⟩ : BytecodeMsg K)) ++
        w.messages BytecodePush .push,
      w.messages BytecodePull .pull ++
        (List.ofFn fun i ↦ (⟨gpow i, w.bytecodeFinalize i, (entry (prog.code i))[0],
          .ofFn fun j ↦ (entry (prog.code i))[j.val + 1]⟩ : BytecodeMsg K))⟩

/-- Nonzero counters for all instruction-row lookup reads, excluding finalize blocks. -/
def Witness.CountsNonzero {prog : Program} (w : Witness prog) : Prop :=
  (∀ m ∈ w.messages MemPull .pull, m.count ≠ 0) ∧
    (∀ m ∈ w.messages BytecodePull .pull, m.count ≠ 0)

/-- The total number of memory and bytecode reads, counted in natural numbers. -/
def Witness.readCount {prog : Program} (w : Witness prog) : ℕ :=
  (w.messages MemPull .pull).length + (w.messages BytecodePull .pull).length

/-- Public size caps, exact power-of-two table heights, and a nontruncated memory data array. -/
structure Caps {prog : Program} (w : Witness prog) : Prop where
  /-- Memory contains between `2^16` and `2^32` cells. -/
  memory_size : minLogMem ≤ (imageOf w.data).1 ∧ (imageOf w.data).1 ≤ maxLogMem
  /-- No memory row is discarded by the data-to-image interface. -/
  memory_shape : WellShapedData w.data
  /-- Each of the six tables has power-of-two height at most `2^32`. -/
  table_heights : ∀ op, ∃ logHeight ≤ maxLogRows, (w.rows op).length = 2 ^ logHeight
  /-- The strict read cap required by lookup correctness. -/
  read_cap : w.readCount < 2 ^ 64 - 1

/-- Keccak GKR's separate semantic obligation on all rows, including the round-twelve state. -/
def Witness.KeccakRowsValid {prog : Program} (w : Witness prog) : Prop :=
  ∀ row ∈ w.rows .keccak,
    KeccakRelation (valueFromOffset KeccakRow 0 (w.environment .keccak row))

/-- Public boundary conditions: both the memory size and the two canonical public-input words. State boundaries are fixed in `Witness.bus`. -/
def Witness.PublicBoundary {prog : Program} (w : Witness prog) (input : PublicInput) : Prop :=
  minLogMem ≤ (imageOf w.data).1 ∧ (imageOf w.data).1 ≤ maxLogMem ∧
    (imageOf w.data).2.read (gpow 0) = some input.word0 ∧
    (imageOf w.data).2.read (gpow 1) = some input.word1

/-- Supported public bytecode uses canonical typed instruction encodings, hence legal exclusive DEREF modes and Boolean Keccak layouts, and a non-JUMP final slot. No termination or reachability premise is assumed. -/
def WellFormedBytecode (prog : Program) : Prop :=
  SentinelSafe prog ∧ ∀ i, decode (entry (prog.code i)) = some (prog.code i)

/-- The precise recovered arithmetization relation, with bus balance over natural multiplicities and Keccak correctness supplied separately from AIR constraints. -/
structure SatisfiedBy (prog : Program) (input : PublicInput) (w : Witness prog) : Prop where
  /-- All actual row-local Clean constraints hold. -/
  constraints : w.TableConstraints
  /-- The three channels balance, including seed, finalize, and state boundaries. -/
  balanced : w.bus.Balanced
  /-- Every read counter is nonzero. -/
  counts : w.CountsNonzero
  /-- Public instance sizes satisfy the lookup and table caps. -/
  caps : Caps w
  /-- External Keccak GKR obligations hold. -/
  keccak : w.KeccakRowsValid
  /-- The committed image has the required public-input words. -/
  boundary : w.PublicBoundary input

/-- One actual instruction-row occurrence, identified by table and index. -/
abbrev RowOccurrence {prog : Program} (w : Witness prog) :=
  (op : Opcode) × Fin (w.rows op).length

/-- The state messages emitted by a particular row occurrence. -/
def Witness.rowStates {prog : Program} (w : Witness prog) (occ : RowOccurrence w)
    (direction : Channel.Direction) : List (Regs K) :=
  let channel := if direction = .pull then StatePull else StatePush
  (((opcodeOperations occ.1).interactionValues (w.environment occ.1 (w.rows occ.1)[occ.2])).filter
    fun i ↦ i.channel.name = channel.name ∧ i.direction = direction).map interactionMessage

/-- A recovered trace uses the identical committed image, and injects its steps into actual row occurrences. Closed-walk padding is excluded from this selected first-hit execution. -/
structure AssignmentRepresents {prog : Program} (w : Witness prog) (trace : Trace prog) : Prop where
  /-- The memory log-size and every memory word are exactly those of the recovered trace. -/
  image_eq : imageOf w.data = ⟨trace.κ, trace.image⟩
  /-- Distinct execution steps use distinct row occurrences. -/
  steps_embed : ∃ embed : Fin trace.steps → RowOccurrence w, Function.Injective embed ∧
    ∀ j, ∃ source target,
      run prog trace.image j.val Regs.initial = some source ∧
      run prog trace.image (j.val + 1) Regs.initial = some target ∧
      w.rowStates (embed j) .pull = [source] ∧ w.rowStates (embed j) .push = [target]

/-- Legal typed programs satisfy the canonical-encoding part of well-formedness by the decoder round trip. -/
theorem wellFormedBytecode_iff (prog : Program) : WellFormedBytecode prog ↔ SentinelSafe prog := by
  exact ⟨And.left, fun h ↦ ⟨h, fun _ ↦ decode_entry _⟩⟩

/-- Six capped tables with at most 27 reads per row are below the strict lookup read cap. -/
theorem instance_read_cap {prog : Program} (w : Witness prog)
    (hheights : ∀ op, (w.rows op).length ≤ 2 ^ maxLogRows) :
    w.readCount ≤ 27 * 6 * 2 ^ 32 ∧ w.readCount < 2 ^ 64 - 1 := by
  sorry

end LeanVmSecurity.Arithmetization
