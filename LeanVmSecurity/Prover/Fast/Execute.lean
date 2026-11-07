/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
-/
module

public import LeanVmSecurity.Prover.Fast.Powers

/-! Witness-producing execution using proved word arithmetic and scalar Keccak. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Build the address index once, advancing consecutive powers by multiplication by `g`. -/
def buildAddresses (logSize : Nat) : Addresses := Id.run do
  let mut index : Std.HashMap Nat Nat := {}
  let mut power : K := 1
  for i in [0:2 ^ logSize] do
    index := index.insert power.toBitVec.toNat i
    power := nextPower power
  return ⟨logSize, index⟩

/-- Check both the range and the exact address of every reverse-index hit. -/
def lookup (cache : Powers) (book : Addresses) (address : K) : Option (Fin (2 ^ book.logSize)) := do
  let i ← book.index[address.toBitVec.toNat]?
  if h : i < 2 ^ book.logSize ∧ cache.get i = address then some ⟨i, h.1⟩ else none

/-- The accelerated address construction preserves the complete reference index. -/
@[simp] theorem buildAddresses_eq (logSize : Nat) : buildAddresses logSize = Addresses.build logSize := by
  simp only [buildAddresses, Addresses.build, nextPower_eq]

/-- Word-power validation accepts exactly the reference lookup results. -/
@[simp] theorem lookup_eq (cache : Powers) (book : Addresses) (address : K) : lookup cache book address = book.lookup address := by
  simp only [lookup, Addresses.lookup, Powers.get_eq]

/-- Allocate the shared address book and reference-shaped cells with word arithmetic. -/
def empty (logSize : Nat) : Memory :=
  ⟨buildAddresses logSize, Array.replicate (2 ^ logSize) {}, 0⟩

/-- Fast allocation preserves every initial cell and address-index entry. -/
@[simp] theorem empty_eq (logSize : Nat) : empty logSize = Memory.empty logSize := by
  simp only [empty, Memory.empty, buildAddresses_eq]

/-- Resolve an address using word-power validation and the allocated cell bound. -/
def resolve (cache : Powers) (memory : Memory) (address : K) : Except Error Nat := do
  let some i := lookup cache memory.addresses address | throw .address
  if i.val < memory.cells.size then return i.val else throw .address

/-- Accelerated resolution preserves errors and successful indices. -/
@[simp] theorem resolve_eq (cache : Powers) (memory : Memory) (address : K) : resolve cache memory address = memory.resolve address := by
  simp only [resolve, Memory.resolve, lookup_eq]
  rfl

/-- Advance a natural memory multiplicity using word exponentiation. -/
def bump (cache : Powers) (memory : Memory) (i : Nat) : Except Error (K × Memory) := do
  let some cell := memory.cells[i]? | throw .address
  return (cache.get cell.count, {memory with cells := memory.cells.set! i {cell with count := cell.count + 1}})

/-- Accelerated multiplicities preserve alias-sensitive counts and memory. -/
@[simp] theorem bump_eq (cache : Powers) (memory : Memory) (i : Nat) : bump cache memory i = memory.bump i := by
  simp only [bump, Memory.bump, Powers.get_eq]
  rfl

/-- Resolve a list of operands using accelerated checked lookup. -/
def resolveAll (cache : Powers) (memory : Memory) (addresses : Array K) : Except Error (Array Nat) :=
  addresses.mapM (resolve cache memory)

/-- Read all initialized input cells. -/
def readAll (memory : Memory) (cells : Array Nat) : Except Error (Array E) :=
  cells.mapM memory.read

/-- Consume all accesses sequentially, retaining alias-sensitive natural counts. -/
def bumpAll (cache : Powers) (memory : Memory) (cells : Array Nat) : Except Error (Array K × Memory) := do
  let mut memory := memory
  let mut counts := #[]
  for i in cells do
    let (count, next) ← bump cache memory i
    memory := next
    counts := counts.push count
  return (counts, memory)

/-- Arithmetic execution, including Rust's unique-unknown MUL back-solve rule. -/
def performArithmetic (cache : Powers) (memory : Memory) (r : Regs K) (isXor : Bool) (a b c : K) :
    Except Error (Memory × Array Nat × Regs K) := do
  let cells ← resolveAll cache memory #[mulK r.fp a, mulK r.fp b, mulK r.fp c]
  let mut memory := memory
  if !isXor then
    let va := memory.cells[cells[0]!]!.value
    let vb := memory.cells[cells[1]!]!.value
    let vc := memory.cells[cells[2]!]!.value
    match va, vb, vc with
    | some known, none, some result | none, some known, some result =>
      if known = 0 then throw .zeroDivisor
      let missing := if va.isSome then cells[1]! else cells[0]!
      memory ← memory.write missing (mulE result (invE known))
    | _, _, _ => pure ()
  let values ← readAll memory (cells.extract 0 2)
  let value := if isXor then addE values[0]! values[1]! else mulE values[0]! values[1]!
  memory ← memory.write cells[2]! value
  return (memory, cells, ⟨nextPower r.pc, r.fp⟩)

/-- Execute the write-producing arms of the six instructions, returning accessed cells and successor registers. -/
def perform (cache : Powers) (memory : Memory) (r : Regs K) : Instr →
    Except Error (Memory × Array Nat × Regs K)
  | .xor a b c => performArithmetic cache memory r true a b c
  | .mulNative a b c => performArithmetic cache memory r false a b c
  | .setConstant o value => do
    let i ← resolve cache memory (mulK r.fp o)
    let next ← memory.write i value
    return (next, #[i], ⟨nextPower r.pc, r.fp⟩)
  | .deref o1 o2 o3 mode => do
    let a1 ← resolve cache memory (mulK r.fp o1)
    let pointer ← requireK (← memory.read a1)
    let a2 ← resolve cache memory (mulK pointer o2)
    let a3 ← resolve cache memory (mulK r.fp o3)
    let memory ← match mode with
      | .cell => memory.equate a2 a3
      | .pc => memory.write a2 (ofK (mulK (powK g 2) r.pc))
      | .fp => memory.write a2 (ofK r.fp)
    return (memory, #[a1, a2, a3], ⟨nextPower r.pc, r.fp⟩)
  | .jump oc od of => do
    let cells ← resolveAll cache memory #[mulK r.fp oc, mulK r.fp od, mulK r.fp of]
    let words ← readAll memory cells
    let values ← words.mapM requireK
    let next := if values[0]! = 0 then ⟨nextPower r.pc, r.fp⟩ else ⟨values[1]!, values[2]!⟩
    return (memory, cells, next)
  | .keccak om tail b8 cap out oddIn oddOut => do
    let inputAddresses := Array.ofFn fun c : Fin 13 =>
      if h : c.val < 4 then mulK r.fp (om ⟨c.val, h⟩)
      else if c.val < 8 then mulK (mulK (powK g (c.val - 4)) r.fp) tail
      else if c.val = 8 then mulK r.fp b8
      else mulK (mulK (powK g (c.val - 9)) r.fp) cap
    let inputs ← resolveAll cache memory inputAddresses
    let words ← readAll memory inputs
    if !(words.all fun value => decide (IsCanonical128 value)) then throw .notCanonical
    let output := stateToCells oddOut (keccak (cellsToState oddIn (fun c => words[c.val]!)))
    let outputs ← resolveAll cache memory (Array.ofFn fun c : Fin 13 => mulK (mulK (powK g c.val) r.fp) out)
    let mut memory := memory
    for c in List.finRange 13 do
      memory ← memory.write outputs[c.val]! (output c)
    return (memory, inputs ++ outputs, ⟨nextPower r.pc, r.fp⟩)

/-- Resolve the optional allocation requested by one compiled hint. -/
def hintAllocation (cache : Powers) (frame : Nat) (hint : Hint) (machine : Machine) : Except Error (Option (Nat × Nat)) := do
  match hint with
  | .frameAddress offset =>
    if frame + offset < machine.memory.cells.size then pure none else throw .address
  | .alloc pointer size => pure (some (pointer, size))
  | .allocDyn pointer sizeCell => do
    let value ← requireK (← machine.memory.read (frame + sizeCell))
    let some count := lookup cache machine.memory.addresses value | throw .address
    pure (some (pointer, count.val))
  | .allocFrames pointer size endCell startInverse tail => do
    let value ← requireK (← machine.memory.read (frame + endCell))
    let some count := lookup cache machine.memory.addresses (mulK value startInverse) | throw .address
    pure (some (pointer, size * count.val + tail))

/-- Reserve one region and initialize its pointer if it is unwritten. -/
def allocateAt (cache : Powers) (frame pointer size : Nat) (machine : Machine) : Except Error (Machine) := do
  let mut machine := machine
  let i := frame + pointer
  let some cell := machine.memory.cells[i]? | throw .address
  if cell.value.isNone then
    let endIndex := machine.nextFree + size
    if endIndex ≥ machine.memory.cells.size then throw .address
    let memory ← machine.memory.write i (ofK (cache.get machine.nextFree))
    machine := {machine with memory := memory, nextFree := endIndex}
  return machine

/-- Apply one allocation hint at a resolved frame index. -/
def applyHintAt (cache : Powers) (frame : Nat) (hint : Hint) (machine : Machine) : Except Error (Machine) := do
  let allocation ← hintAllocation cache frame hint machine
  match allocation with
  | none => pure machine
  | some (pointer, size) => allocateAt cache frame pointer size machine

/-- Apply the compiled allocation schedule without emitting memory-bus reads for advice. -/
def applyHints (cache : Powers) (hints : List Hint) (machine : Machine) : Except Error Machine := do
  let some frame := lookup cache machine.memory.addresses machine.regs.fp | throw .address
  let mut machine := machine
  for hint in hints do
    machine ← applyHintAt cache frame.val hint machine
  return machine

/-- Fetch one instruction through the checked shared index, execute it, and append its record. -/
def advance (cache : Powers) (code : Executable) (machine : Machine) : Except Error Machine := do
  let prog := code.program
  let some pc := lookup cache machine.memory.addresses machine.regs.pc | throw .address
  if hpc : pc.val < 2 ^ prog.logSize then
    let machine ← applyHints cache (code.hints ⟨pc.val, hpc⟩) machine
    let ins := prog.code ⟨pc.val, hpc⟩
    let (memory, cells, regs) ← perform cache machine.memory machine.regs ins
    let (counts, memory) ← bumpAll cache memory cells
    let some count := machine.bytecodeCounts[pc.val]? | throw .address
    return { memory := memory
             regs := regs
             bytecodeCounts := machine.bytecodeCounts.set! pc.val (count + 1)
             steps := machine.steps.push ⟨machine.regs, ins, counts, cache.get count⟩
             nextFree := machine.nextFree }
  else throw .address

/-- Execute until the complete final register pair, with an explicit finite step budget. -/
def runTo (cache : Powers) (code : Executable) (target : Regs K) : Nat → Machine → Except Error Machine
  | fuel, machine =>
    if machine.regs = target then .ok machine
    else match fuel with
    | 0 => .error .fuel
    | fuel + 1 => do runTo cache code target fuel (← advance cache code machine)

/-- Compute the halt pair once and execute the scalar arithmetic loop against it. -/
def run (cache : Powers) (code : Executable) (fuel : Nat) (machine : Machine) : Except Error Machine :=
  runTo cache code ⟨cache.get (2 ^ code.program.logSize - 1), 1⟩ fuel machine

/-- Decode the fixed bytecode and allocation advice once into arrays. -/
def prepare (code : Executable) : Executable :=
  let instructions := Array.ofFn code.program.code
  let hints := Array.ofFn code.hints
  { program := { code.program with code := fun i => instructions[i.val]'(by simpa only [instructions, Array.size_ofFn] using i.isLt) }
    mainFrame := code.mainFrame
    hints := fun (i : Fin (2 ^ code.program.logSize)) =>
      hints[i.val]'(by simpa only [hints, Array.size_ofFn] using i.isLt) }

/-- Preparing bytecode preserves every instruction and advice row. -/
@[simp] theorem prepare_eq (code : Executable) : prepare code = code := by
  cases code with
  | mk program mainFrame hints =>
    cases program
    dsimp only [prepare]
    congr 2 <;> funext i <;> exact Array.getElem_ofFn _

/-- Execute fixed bytecode from its two public-input cells; unwritten cells remain untrusted until constrained. -/
def execute (code : Executable) (input : PublicInput) (memoryLog fuel : Nat) : Except Error Machine := do
  if !(minLogMem ≤ memoryLog && memoryLog ≤ maxLogMem && code.program.logSize ≤ memoryLog &&
      2 ≤ code.mainFrame && code.mainFrame < 2 ^ memoryLog) then throw .shape
  let cache := Powers.build (2 ^ memoryLog)
  let memory := empty memoryLog
  let memory ← memory.write 0 input.word0
  let memory ← memory.write 1 input.word1
  run cache (prepare code) fuel ⟨memory, Regs.initial, Array.replicate (2 ^ code.program.logSize) 0, #[], code.mainFrame⟩

/-- Materialize a word's three extension-field coordinates. -/
def limbs (value : E) : Vector K 3 := #v[value.limb 0, value.limb 1, value.limb 2]

/-- Read final values without changing the execution's counts. -/
def finalWord (cache : Powers) (memory : Memory) (address : K) : E :=
  ((resolve cache memory address).toOption.bind fun i => (memory.read i).toOption).getD 0

/-- Expand an executed record into the complete logical row, including local witnesses and virtual Keccak outputs. -/
def row (cache : Powers) (memory : Memory) (step : Step) : Array K := Id.run do
  let r := step.source
  let value := fun o => finalWord cache memory (mulK r.fp o)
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
      count 0, count 1, count 2, step.bytecodeCount, invK c, if c = 0 then 0 else 1]
  | .keccak om tail b8 cap out oddIn oddOut =>
    let some inputs := readKeccakInputs (fun a => some (finalWord cache memory a)) r.fp om tail b8 cap
      | return #[]
    let input := cellsToState oddIn inputs
    let middle := middle input
    let output := keccak input
    let free := if oddIn then (inputs 0).limb 0 else (inputs 8).limb 1
    return #[r.pc, r.fp] ++ (Array.ofFn om) ++
      #[tail, b8, cap, out, if oddIn then 1 else 0, if oddOut then 1 else 0, free] ++
      step.counts ++ #[step.bytecodeCount] ++ (Array.ofFn fun i => wordLane (input i)) ++
      (Array.ofFn fun i => wordLane (middle i)) ++ (Array.ofFn fun i => wordLane (output i))


/-- Address-array resolution has exactly the reference behavior. -/
@[simp] theorem resolveAll_eq (cache : Powers) (memory : Memory) (addresses : Array K) :
    resolveAll cache memory addresses = Prover.resolveAll memory addresses := by
  simp only [resolveAll, Prover.resolveAll]
  rw [show resolve cache memory = memory.resolve from funext (resolve_eq cache memory)]

/-- The input read loop retains the reference behavior. -/
@[simp] theorem readAll_eq (memory : Memory) (cells : Array Nat) :
    readAll memory cells = Prover.readAll memory cells := rfl

/-- The accelerated access-count loop preserves all aliases and errors. -/
@[simp] theorem bumpAll_eq (cache : Powers) (memory : Memory) (cells : Array Nat) :
    bumpAll cache memory cells = Prover.bumpAll memory cells := by
  simp only [bumpAll, Prover.bumpAll, bump_eq]

/-- Accelerated arithmetic preserves the write-once and unique-unknown semantics. -/
@[simp] theorem performArithmetic_eq (cache : Powers) (memory : Memory) (r : Regs K) (isXor : Bool) (a b c : K) :
    performArithmetic cache memory r isXor a b c = Prover.performArithmetic memory r isXor a b c := by
  simp only [performArithmetic, Prover.performArithmetic, resolveAll_eq, readAll_eq,
    mulK_eq, mulE_eq, invE_eq, addE_eq, nextPower_eq, Regs.next]
  rfl

/-- Every accelerated instruction returns exactly the reference state or error. -/
@[simp] theorem perform_eq (cache : Powers) (memory : Memory) (r : Regs K) (ins : Instr) :
    perform cache memory r ins = Prover.perform memory r ins := by
  cases ins <;> simp only [perform, Prover.perform, performArithmetic_eq, mulK_eq,
    powK_eq, resolve_eq, resolveAll_eq, readAll_eq, keccak_eq, nextPower_eq, Regs.next]
  all_goals rfl

/-- Allocation advice preserves the reference state and failure modes. -/
@[simp] theorem applyHints_eq (cache : Powers) (hints : List Hint) (machine : Machine) :
    applyHints cache hints machine = Prover.applyHints hints machine := by
  simp only [applyHints, Prover.applyHints, applyHintAt, Prover.applyHintAt,
    hintAllocation, Prover.hintAllocation, allocateAt, Prover.allocateAt, lookup_eq, mulK_eq, Powers.get_eq]
  rfl

/-- One accelerated fetch and step is exactly its reference counterpart. -/
@[simp] theorem advance_eq (cache : Powers) (code : Executable) (machine : Machine) :
    advance cache code machine = Prover.advance code machine := by
  simp only [advance, Prover.advance, lookup_eq, applyHints_eq, perform_eq, bumpAll_eq, Powers.get_eq]
  rfl

/-- Caching the halt registers preserves every bounded execution. -/
theorem runTo_eq (cache : Powers) (code : Executable) (fuel : Nat) (machine : Machine) :
    runTo cache code (Regs.final code.program) fuel machine = Prover.run code fuel machine := by
  induction fuel generalizing machine with
  | zero => simp only [runTo, Prover.run]
  | succ fuel ih => simp only [runTo, Prover.run, advance_eq, ih]

/-- Acceleration preserves every bounded execution, successful or rejected. -/
@[simp] theorem run_eq (cache : Powers) (code : Executable) (fuel : Nat) (machine : Machine) :
    run cache code fuel machine = Prover.run code fuel machine := by
  unfold run
  rw [Powers.get_eq]
  exact runTo_eq _ _ _ _

/-- The accelerated generator executes exactly the reference on every program and input. -/
@[simp] theorem execute_eq (code : Executable) (input : PublicInput) (memoryLog fuel : Nat) :
    execute code input memoryLog fuel = Prover.execute code input memoryLog fuel := by
  simp only [execute, Prover.execute, empty_eq, run_eq, prepare_eq]

/-- Final-memory lookup is unchanged by word-power address validation. -/
@[simp] theorem finalWord_eq (cache : Powers) (memory : Memory) (address : K) :
    finalWord cache memory address = Prover.finalWord memory address := by
  simp only [finalWord, Prover.finalWord, resolve_eq]

/-- Every logical row, including its virtual Keccak lanes, is byte-identical to the reference. -/
@[simp] theorem row_eq (cache : Powers) (memory : Memory) (step : Step) : row cache memory step = step.row memory := by
  cases step with
  | mk source instruction counts bytecodeCount =>
    cases instruction <;> simp only [row, Step.row, mulK_eq, finalWord_eq, invK_eq,
      middle_eq, keccak_eq, limbs, Prover.limbs]
    all_goals rfl

/-- Build the six chronological table prefixes and finalization blocks with word kernels. -/
def witness (prog : Program) (machine : Machine) : Witness prog :=
  let cache := Powers.build machine.memory.cells.size
  let rows := opcodes.toArray.map fun op =>
    (machine.steps.toList.filter fun step => step.instruction.opcode = op).map (row cache machine.memory)
  { data := machine.memory.data
    rows := fun op => rows[match op with
      | .xor => 0 | .mulNative => 1 | .setConstant => 2 | .deref => 3 | .jump => 4 | .keccak => 5]!
    memoryFinalize := fun i => cache.get (machine.memory.cells[i.val]?.getD {}).count
    bytecodeFinalize := fun i => cache.get (machine.bytecodeCounts[i.val]?.getD 0) }

/-- The complete accelerated witness equals the reference, including both count tables. -/
@[simp] theorem witness_eq (prog : Program) (machine : Machine) :
    witness prog machine = machine.witness prog := by
  simp only [witness, Machine.witness, Powers.get_eq]
  rw [show row (Powers.build machine.memory.cells.size) machine.memory = Step.row machine.memory from funext (row_eq _ machine.memory)]
  rfl

end LeanVmSecurity.Prover.Fast
