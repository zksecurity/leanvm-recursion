/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
-/
module

public import LeanVmSecurity.Prover.Memory
public import LeanVmSecurity.Arithmetization.Statement

/-! Witness-producing execution of fixed typed bytecode over write-once memory. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Compiled allocation advice, executed before its associated public instruction. -/
inductive Hint where
  | frameAddress (offset : Nat)
  | alloc (pointer size : Nat)
  | allocDyn (pointer sizeCell : Nat)
  | allocFrames (pointer size endCell : Nat) (startInverse : K) (tail : Nat)

/-- Fixed typed bytecode and its compiled allocation schedule; no source-language compiler runs in the prover. -/
structure Executable where
  /-- The canonical public instructions. -/
  program : Program
  /-- Reserved cells in the initial main frame. -/
  mainFrame : Nat
  /-- Fixed allocation advice before each bytecode instruction. -/
  hints : Fin (2 ^ program.logSize) → List Hint

/-- Registers, fetched instruction and access counts retained for one executed row. -/
structure Step where
  /-- Source registers. -/
  source : Regs K
  /-- The public instruction fetched at the source counter. -/
  instruction : Instr
  /-- Memory access counts in the table's flush order. -/
  counts : Array K
  /-- Bytecode access count before this step. -/
  bytecodeCount : K

/-- A witness-producing machine state. -/
structure Machine where
  /-- The evolving write-once memory. -/
  memory : Memory
  /-- Current public-machine registers. -/
  regs : Regs K
  /-- Natural per-bytecode access multiplicities. -/
  bytecodeCounts : Array Nat
  /-- The chronological executed instruction records. -/
  steps : Array Step
  /-- First unreserved cell after main and allocated regions. -/
  nextFree : Nat

/-- Reject extension-field words used where the ISA requires a base-field word. -/
def requireK (value : E) : Except Error K :=
  if IsInK value then .ok (value.limb 0) else .error .notInK

/-- Resolve all addresses before executing an instruction. -/
def resolveAll (memory : Memory) (addresses : Array K) : Except Error (Array Nat) :=
  addresses.mapM memory.resolve

/-- Read all initialized input cells. -/
def readAll (memory : Memory) (cells : Array Nat) : Except Error (Array E) :=
  cells.mapM memory.read

/-- Consume all accesses sequentially, retaining alias-sensitive natural counts. -/
def bumpAll (memory : Memory) (cells : Array Nat) : Except Error (Array K × Memory) := do
  let mut memory := memory
  let mut counts := #[]
  for i in cells do
    let (count, next) ← memory.bump i
    memory := next
    counts := counts.push count
  return (counts, memory)

/-- Arithmetic execution, including Rust's unique-unknown MUL back-solve rule. -/
def performArithmetic (memory : Memory) (r : Regs K) (isXor : Bool) (a b c : K) :
    Except Error (Memory × Array Nat × Regs K) := do
  let cells ← resolveAll memory #[r.fp * a, r.fp * b, r.fp * c]
  let mut memory := memory
  if !isXor then
    let va := memory.cells[cells[0]!]!.value
    let vb := memory.cells[cells[1]!]!.value
    let vc := memory.cells[cells[2]!]!.value
    match va, vb, vc with
    | some known, none, some result | none, some known, some result =>
      if known = 0 then throw .zeroDivisor
      let missing := if va.isSome then cells[1]! else cells[0]!
      memory ← memory.write missing (result * known⁻¹)
    | _, _, _ => pure ()
  let values ← readAll memory (cells.extract 0 2)
  let value := if isXor then values[0]! + values[1]! else values[0]! * values[1]!
  memory ← memory.write cells[2]! value
  return (memory, cells, r.next)

/-- Execute the write-producing arms of the six instructions, returning accessed cells and successor registers. -/
def perform (memory : Memory) (r : Regs K) : Instr →
    Except Error (Memory × Array Nat × Regs K)
  | .xor a b c => performArithmetic memory r true a b c
  | .mulNative a b c => performArithmetic memory r false a b c
  | .setConstant o value => do
    let i ← memory.resolve (r.fp * o)
    let next ← memory.write i value
    return (next, #[i], r.next)
  | .deref o1 o2 o3 mode => do
    let a1 ← memory.resolve (r.fp * o1)
    let pointer ← requireK (← memory.read a1)
    let a2 ← memory.resolve (pointer * o2)
    let a3 ← memory.resolve (r.fp * o3)
    let memory ← match mode with
      | .cell => memory.equate a2 a3
      | .pc => memory.write a2 (ofK (g ^ 2 * r.pc))
      | .fp => memory.write a2 (ofK r.fp)
    return (memory, #[a1, a2, a3], r.next)
  | .jump oc od of => do
    let cells ← resolveAll memory #[r.fp * oc, r.fp * od, r.fp * of]
    let words ← readAll memory cells
    let values ← words.mapM requireK
    let next := if values[0]! = 0 then r.next else ⟨values[1]!, values[2]!⟩
    return (memory, cells, next)
  | .keccak om tail b8 cap out oddIn oddOut => do
    let inputAddresses := Array.ofFn fun c : Fin 13 =>
      if h : c.val < 4 then r.fp * om ⟨c.val, h⟩
      else if c.val < 8 then gpow (c.val - 4) * r.fp * tail
      else if c.val = 8 then r.fp * b8
      else gpow (c.val - 9) * r.fp * cap
    let inputs ← resolveAll memory inputAddresses
    let words ← readAll memory inputs
    if !(words.all fun value => decide (IsCanonical128 value)) then throw .notCanonical
    let output := stateToCells oddOut (keccakState (cellsToState oddIn (fun c => words[c.val]!)))
    let outputs ← resolveAll memory (Array.ofFn fun c : Fin 13 => gpow c.val * r.fp * out)
    let mut memory := memory
    for c in List.finRange 13 do
      memory ← memory.write outputs[c.val]! (output c)
    return (memory, inputs ++ outputs, r.next)

/-- Resolve the optional allocation requested by one compiled hint. -/
def hintAllocation (frame : Nat) (hint : Hint) (machine : Machine) : Except Error (Option (Nat × Nat)) := do
  match hint with
  | .frameAddress offset =>
    if frame + offset < machine.memory.cells.size then pure none else throw .address
  | .alloc pointer size => pure (some (pointer, size))
  | .allocDyn pointer sizeCell => do
    let value ← requireK (← machine.memory.read (frame + sizeCell))
    let some count := machine.memory.addresses.lookup value | throw .address
    pure (some (pointer, count.val))
  | .allocFrames pointer size endCell startInverse tail => do
    let value ← requireK (← machine.memory.read (frame + endCell))
    let some count := machine.memory.addresses.lookup (value * startInverse) | throw .address
    pure (some (pointer, size * count.val + tail))

/-- Reserve one region and initialize its pointer if it is unwritten. -/
def allocateAt (frame pointer size : Nat) (machine : Machine) : Except Error (Machine) := do
  let mut machine := machine
  let i := frame + pointer
  let some cell := machine.memory.cells[i]? | throw .address
  if cell.value.isNone then
    let endIndex := machine.nextFree + size
    if endIndex ≥ machine.memory.cells.size then throw .address
    let memory ← machine.memory.write i (ofK (gpow machine.nextFree))
    machine := {machine with memory := memory, nextFree := endIndex}
  return machine

/-- Apply one allocation hint at a resolved frame index. -/
def applyHintAt (frame : Nat) (hint : Hint) (machine : Machine) : Except Error (Machine) := do
  let allocation ← hintAllocation frame hint machine
  match allocation with
  | none => pure machine
  | some (pointer, size) => allocateAt frame pointer size machine

/-- Apply the compiled allocation schedule without emitting memory-bus reads for advice. -/
def applyHints (hints : List Hint) (machine : Machine) : Except Error Machine := do
  let some frame := machine.memory.addresses.lookup machine.regs.fp | throw .address
  let mut machine := machine
  for hint in hints do
    machine ← applyHintAt frame.val hint machine
  return machine

/-- Fetch one instruction through the checked shared index, execute it, and append its record. -/
def advance (code : Executable) (machine : Machine) : Except Error Machine := do
  let prog := code.program
  let some pc := machine.memory.addresses.lookup machine.regs.pc | throw .address
  if hpc : pc.val < 2 ^ prog.logSize then
    let machine ← applyHints (code.hints ⟨pc.val, hpc⟩) machine
    let ins := prog.code ⟨pc.val, hpc⟩
    let (memory, cells, regs) ← perform machine.memory machine.regs ins
    let (counts, memory) ← bumpAll memory cells
    let some count := machine.bytecodeCounts[pc.val]? | throw .address
    return { memory := memory
             regs := regs
             bytecodeCounts := machine.bytecodeCounts.set! pc.val (count + 1)
             steps := machine.steps.push ⟨machine.regs, ins, counts, gpow count⟩
             nextFree := machine.nextFree }
  else throw .address

/-- Execute until the complete final register pair, with an explicit finite step budget. -/
def run (code : Executable) : Nat → Machine → Except Error Machine
  | fuel, machine =>
    if machine.regs = Regs.final code.program then .ok machine
    else match fuel with
    | 0 => .error .fuel
    | fuel + 1 => do run code fuel (← advance code machine)

/-- Execute fixed bytecode from its two public-input cells; unwritten cells remain untrusted until constrained. -/
def execute (code : Executable) (input : PublicInput) (memoryLog fuel : Nat) : Except Error Machine := do
  if !(minLogMem ≤ memoryLog && memoryLog ≤ maxLogMem && code.program.logSize ≤ memoryLog &&
      2 ≤ code.mainFrame && code.mainFrame < 2 ^ memoryLog) then throw .shape
  let memory := Memory.empty memoryLog
  let memory ← memory.write 0 input.word0
  let memory ← memory.write 1 input.word1
  run code fuel ⟨memory, Regs.initial, Array.replicate (2 ^ code.program.logSize) 0, #[], code.mainFrame⟩

/-- Materialize a word's three extension-field coordinates. -/
def limbs (value : E) : Vector K 3 := #v[value.limb 0, value.limb 1, value.limb 2]

/-- Read final values without changing the execution's counts. -/
def finalWord (memory : Memory) (address : K) : E :=
  ((memory.resolve address).toOption.bind fun i => (memory.read i).toOption).getD 0

/-- Expand an executed record into the complete logical row, including local witnesses and virtual Keccak outputs. -/
def Step.row (memory : Memory) (step : Step) : Array K := Id.run do
  let r := step.source
  let value := fun o => finalWord memory (r.fp * o)
  let count := fun i => step.counts[i]?.getD 0
  match step.instruction with
  | .xor a b c | .mulNative a b c =>
    return #[r.pc, r.fp, a, b, c] ++ (limbs (value a)).toArray ++ (limbs (value b)).toArray ++
      #[count 0, count 1, count 2, step.bytecodeCount]
  | .setConstant o k =>
    return (toElements (setRowOf r.pc r.fp o k (count 0) step.bytecodeCount)).toArray
  | .deref o1 o2 o3 mode =>
    let flags := derefFlags mode
    return #[r.pc, r.fp, o1, o2, o3, flags.1, flags.2, (value o1).limb 0] ++
      (limbs (value o3)).toArray ++ #[count 0, count 1, count 2, step.bytecodeCount]
  | .jump oc od of =>
    let c := (value oc).limb 0
    return #[r.pc, r.fp, oc, od, of, c, (value od).limb 0, (value of).limb 0,
      count 0, count 1, count 2, step.bytecodeCount, c⁻¹, if c = 0 then 0 else 1]
  | .keccak om tail b8 cap out oddIn oddOut =>
    let some inputs := readKeccakInputs (fun a => some (finalWord memory a)) r.fp om tail b8 cap
      | return #[]
    let input := cellsToState oddIn inputs
    let middle := keccakMiddle input
    let output := keccakState input
    let free := if oddIn then (inputs 0).limb 0 else (inputs 8).limb 1
    return #[r.pc, r.fp] ++ (Array.ofFn om) ++
      #[tail, b8, cap, out, if oddIn then 1 else 0, if oddOut then 1 else 0, free] ++
      step.counts ++ #[step.bytecodeCount] ++ (Array.ofFn fun i => wordLane (input i)) ++
      (Array.ofFn fun i => wordLane (middle i)) ++ (Array.ofFn fun i => wordLane (output i))

/-- Retain the final image as the Clean memory table. -/
def Memory.data (memory : Memory) : ProverData K :=
  let rows := memory.words.map limbs
  { tables := fun name width => if h : name = memDataName ∧ width = 3 then
    h.2.symm ▸ rows else #[]
    publicInput := #[] }

/-- The six executed tables and both finalization blocks produced from one run. -/
def Machine.witness (prog : Program) (machine : Machine) : Witness prog :=
  let rows := opcodes.toArray.map fun op =>
    (machine.steps.toList.filter fun step => step.instruction.opcode = op).map (Step.row machine.memory)
  { data := machine.memory.data
    rows := fun op => rows[match op with
      | .xor => 0 | .mulNative => 1 | .setConstant => 2 | .deref => 3 | .jump => 4 | .keccak => 5]!
    memoryFinalize := fun i => gpow (machine.memory.cells[i.val]?.getD {}).count
    bytecodeFinalize := fun i => gpow (machine.bytecodeCounts[i.val]?.getD 0) }

end LeanVmSecurity.Prover
