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

/-- Every row environment refers to the witness's single committed prover data. -/
@[simp] theorem Witness.environment_data {prog : Program} (w : Witness prog) (op : Opcode)
    (row : Array K) : (w.environment op row).data = w.data := by
  unfold Witness.environment
  split <;> rfl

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

/-- Typed evaluation recovers the message carried by a raw Clean interaction. -/
theorem interactionMessage_eval {Message : TypeMap} [ProvableType Message]
    (channel : Channel K Message) (i : ChannelInteraction channel) (env : Environment K) :
    interactionMessage (i.toRaw.eval env) = eval env i.msg := by
  unfold interactionMessage
  have hv : (Vector.ofFn fun j : Fin (size Message) ↦
      (i.toRaw.eval env).msg[j.val]?.getD 0) = (toElements i.msg).map env := by
    ext j
    simp [ChannelInteraction.toRaw, AbstractInteraction.eval, Channel.toRaw]
  rw [hv, ProvableType.fromElements_eval_toElements]

/-- Evaluated typed messages of a circuit's operations on one channel and direction. -/
def operationMessages {Message : TypeMap} [ProvableType Message] (ops : Operations K)
    (env : Environment K) (channel : Channel K Message) (direction : Channel.Direction) :
    List (Message K) :=
  ((ops.interactionValues env).filter
    fun i ↦ i.channel.name = channel.name ∧ i.direction = direction).map interactionMessage

/-- The evaluated messages of a single row on a typed channel. -/
def Witness.rowMessages {prog : Program} (w : Witness prog) (op : Opcode) (row : Array K)
    {Message : TypeMap} [ProvableType Message] (channel : Channel K Message)
    (direction : Channel.Direction) : List (Message K) :=
  operationMessages (opcodeOperations op) (w.environment op row) channel direction

/-- Collecting messages preserves each table and row occurrence. -/
theorem Witness.messages_eq_flatMap {prog : Program} (w : Witness prog)
    {Message : TypeMap} [ProvableType Message] (channel : Channel K Message)
    (direction : Channel.Direction) :
    w.messages channel direction = opcodes.flatMap (fun op ↦ (w.rows op).flatMap
      (fun row ↦ w.rowMessages op row channel direction)) := by
  simp only [Witness.messages, Witness.interactions, Witness.rowMessages, operationMessages,
    List.filter_flatMap, List.map_flatMap]

/-- A message emitted by a row is present in the complete witness message list. -/
theorem Witness.rowMessages_subset {prog : Program} (w : Witness prog) (op : Opcode)
    {row : Array K} (hr : row ∈ w.rows op)
    {Message : TypeMap} [ProvableType Message] (channel : Channel K Message)
    (direction : Channel.Direction) :
    w.rowMessages op row channel direction ⊆ w.messages channel direction := by
  rw [w.messages_eq_flatMap]
  intro m hm
  exact List.mem_flatMap.mpr ⟨op, by cases op <;> simp [opcodes],
    List.mem_flatMap.mpr ⟨row, hr, hm⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Every table advances the memory counter once for each memory pull. -/
theorem Witness.row_memory_advances {prog : Program} (w : Witness prog) (op : Opcode)
    (row : Array K) :
    w.rowMessages op row MemPush .push =
      (w.rowMessages op row MemPull .pull).map (fun m ↦ { m with count := g * m.count }) := by
  cases op <;> simp only [Witness.rowMessages, operationMessages, opcodeOperations, operationsOf,
    xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
    instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
    List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
    StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Every table advances the bytecode counter once for each bytecode pull. -/
theorem Witness.row_bytecode_advances {prog : Program} (w : Witness prog) (op : Opcode)
    (row : Array K) :
    w.rowMessages op row BytecodePush .push =
      (w.rowMessages op row BytecodePull .pull).map (fun m ↦ { m with count := g * m.count }) := by
  cases op <;> simp only [Witness.rowMessages, operationMessages, opcodeOperations, operationsOf,
    xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
    instructionStep, memRead, bytecodeRead, circuit_norm, List.filter_cons,
    List.filter_nil, List.map_cons, List.map_nil, interactionMessage_eval,
    StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Table interactions are pushes or pulls from one of the three typed VM channels. -/
theorem opcode_interaction_channel (op : Opcode)
    (i : AbstractInteraction K) (hi : i ∈ (opcodeOperations op).interactions) :
    i.direction = .push ∨ i.channel = StatePull.toRaw ∨
      i.channel = MemPull.toRaw ∨ i.channel = BytecodePull.toRaw := by
  cases op <;> simp only [opcodeOperations, operationsOf,
    xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
    instructionStep, memRead, bytecodeRead, circuit_norm, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  all_goals repeat' rcases hi with rfl | hi
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

/-- Raw vector messages decode through the typed channel without losing coordinates. -/
theorem interactionMessage_vector {Message : TypeMap} [ProvableType Message]
    (channel : Channel K Message) (direction : Channel.Direction) (mult : K)
    (v : Vector K (size Message)) :
    interactionMessage (⟨channel.toRaw, direction, mult, v.toArray, by simp [Channel.toRaw]⟩ :
      Interaction K) = fromElements v := by
  unfold interactionMessage
  congr 1
  apply Vector.ext
  intro j hj
  simp

/-- A selected raw row interaction occurs in the witness's typed message collection. -/
theorem Witness.message_of_interaction {prog : Program} (w : Witness prog) (op : Opcode)
    {row : Array K} (hr : row ∈ w.rows op) (i : AbstractInteraction K)
    (hi : i ∈ (opcodeOperations op).interactions)
    {Message : TypeMap} [ProvableType Message] (channel : Channel K Message)
    (hc : i.channel = channel.toRaw) (direction : Channel.Direction)
    (hd : i.direction = direction) :
    interactionMessage (i.eval (w.environment op row)) ∈ w.messages channel direction := by
  apply w.rowMessages_subset op hr channel direction
  apply List.mem_map.mpr
  refine ⟨i.eval (w.environment op row), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · exact List.mem_map.mpr ⟨i, hi, rfl⟩
  · simp only [AbstractInteraction.eval_channel, AbstractInteraction.eval_direction,
      hc, Channel.toRaw_name, hd, and_self, decide_true]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- A table row emits at most twenty-seven memory and bytecode reads. -/
theorem Witness.row_read_count_bound {prog : Program} (w : Witness prog) (op : Opcode)
    (row : Array K) :
    (w.rowMessages op row MemPull .pull).length +
      (w.rowMessages op row BytecodePull .pull).length ≤ 27 := by
  cases op <;> simp [Witness.rowMessages, operationMessages, opcodeOperations, operationsOf,
    xorTable, mulTable, setTable, derefTable, jumpTable, keccakTable,
    instructionStep, memRead, bytecodeRead, circuit_norm,
    StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush]

/-- The bus fixes every memory access to one committed image, so closed-walk padding cannot change the recovered execution. -/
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

/-- Every memory push advances the corresponding pull counter once. -/
theorem Witness.memory_advances {prog : Program} (w : Witness prog) :
    w.messages MemPush .push = (w.messages MemPull .pull).map
      (fun m ↦ { m with count := g * m.count }) := by
  simp only [w.messages_eq_flatMap, List.map_flatMap, w.row_memory_advances]

/-- Every bytecode push advances the corresponding pull counter once. -/
theorem Witness.bytecode_advances {prog : Program} (w : Witness prog) :
    w.messages BytecodePush .push = (w.messages BytecodePull .pull).map
      (fun m ↦ { m with count := g * m.count }) := by
  simp only [w.messages_eq_flatMap, List.map_flatMap, w.row_bytecode_advances]

/-- A memory message viewed through the generic counted-lookup interface. -/
def MemMsg.lookup (m : MemMsg K) : LookupRead 3 := ⟨m.addr, m.count, m.v⟩

/-- A bytecode message viewed through the generic counted-lookup interface. -/
def BytecodeMsg.lookup (b : BytecodeMsg K) : LookupRead 11 :=
  ⟨b.pc, b.count, #v[b.opcode] ++ b.op⟩

set_option maxHeartbeats 800000 in
/-- Splitting an entry into its opcode and ten operands preserves every coordinate. -/
theorem bytecode_entry_head_tail (v : Vector K 11) :
    #v[v[0]] ++ Vector.ofFn (fun j : Fin 10 ↦ v[j.val + 1]) = v := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rw [Vector.getElem_append] <;> simp

/-- Concrete memory balance instantiates the generic counted lookup over the committed image. -/
theorem Witness.memory_lookup_balanced {prog : Program} (w : Witness prog)
    (h : BalancedPair w.bus.memory) :
    BalancedPair (lookupMessages (fun i ↦ #v[((imageOf w.data).2 i).limb 0,
      ((imageOf w.data).2 i).limb 1, ((imageOf w.data).2 i).limb 2])
      w.memoryFinalize ((w.messages MemPull .pull).map MemMsg.lookup)) := by
  have hm := h.map MemMsg.lookup
  simpa only [BalancedPair, Witness.bus, List.map_append, List.map_ofFn,
    w.memory_advances, List.map_map, Function.comp_def, MemMsg.lookup,
    lookupMessages, LookupRead.advance] using hm

/-- Concrete bytecode balance instantiates the generic counted lookup over the public program. -/
theorem Witness.bytecode_lookup_balanced {prog : Program} (w : Witness prog)
    (h : BalancedPair w.bus.bytecode) :
    BalancedPair (lookupMessages (fun i ↦ entry (prog.code i))
      w.bytecodeFinalize ((w.messages BytecodePull .pull).map BytecodeMsg.lookup)) := by
  have hm := h.map BytecodeMsg.lookup
  simpa only [BalancedPair, Witness.bus, List.map_append, List.map_ofFn,
    w.bytecode_advances, List.map_map, Function.comp_def, BytecodeMsg.lookup,
    bytecode_entry_head_tail, lookupMessages, LookupRead.advance] using hm

/-- Nonzero counters for all instruction-row lookup reads, excluding finalize blocks. -/
def Witness.CountsNonzero {prog : Program} (w : Witness prog) : Prop :=
  (∀ m ∈ w.messages MemPull .pull, m.count ≠ 0) ∧
    (∀ m ∈ w.messages BytecodePull .pull, m.count ≠ 0)

/-- The total number of memory and bytecode reads, counted in natural numbers. -/
def Witness.readCount {prog : Program} (w : Witness prog) : ℕ :=
  (w.messages MemPull .pull).length + (w.messages BytecodePull .pull).length

/-- Public size caps on executed rows and a nontruncated memory data array. -/
structure Caps {prog : Program} (w : Witness prog) : Prop where
  /-- Memory contains between `2^16` and `2^32` cells. -/
  memory_size : minLogMem ≤ (imageOf w.data).1 ∧ (imageOf w.data).1 ≤ maxLogMem
  /-- No memory row is discarded by the data-to-image interface. -/
  memory_shape : WellShapedData w.data
  /-- Each table contains at most `2^32` executed rows (specification §6.2, “Instance caps”; §8.5, “Setup”). Commitment padding is separate. -/
  table_heights : ∀ op, (w.rows op).length ≤ 2 ^ maxLogRows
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

/-- The sole program-side assumption is canonical typed bytecode with legal flags and a non-JUMP final slot. -/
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
  have local_bound (op : Opcode) (rows : List (Array K)) :
      (rows.flatMap (fun row ↦ w.rowMessages op row MemPull .pull)).length +
      (rows.flatMap (fun row ↦ w.rowMessages op row BytecodePull .pull)).length ≤
        27 * rows.length := by
    induction rows with
    | nil => simp
    | cons row rows ih =>
      have hr := w.row_read_count_bound op row
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        Nat.mul_add, Nat.mul_one]
      omega
  have capped (op : Opcode) := (local_bound op (w.rows op)).trans
    (Nat.mul_le_mul_left 27 (hheights op))
  have hc : w.readCount ≤ 27 * 6 * 2 ^ 32 := by
    have h0 := capped .xor
    have h1 := capped .mulNative
    have h2 := capped .setConstant
    have h3 := capped .deref
    have h4 := capped .jump
    have h5 := capped .keccak
    simp only [Witness.readCount, w.messages_eq_flatMap, opcodes, List.flatMap_cons,
      List.flatMap_nil, List.length_append, List.length_nil]
    change _ ≤ 27 * 2 ^ 32 at h0 h1 h2 h3 h4 h5
    omega
  exact ⟨hc, lt_of_le_of_lt hc (by norm_num)⟩

end LeanVmSecurity.Arithmetization
