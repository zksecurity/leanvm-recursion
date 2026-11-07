/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
-/
module

public import LeanVmSecurity.Prover.Fast.Memory
public import LeanVmSecurity.Prover.Fast.Execute
public import LeanVmSecurity.Prover.Fast.WordBook
public import LeanVmSecurity.Prover.Fast.WordCode

/-! Execution of decoded bytecode over packed write-once memory. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

namespace Native
open BF64

/-- Multiply addresses, eliminating the identity-frame product before the masked kernel. -/
@[inline] def addressProduct (a b : Word) : Word :=
  if a.val = 1 then b else if b.val = 1 then a else Word.mulMasked a b

/-- Identity-frame specialization preserves field address multiplication. -/
@[simp] theorem addressProduct_eq (a b : Word) :
    (addressProduct a b).toField = a.toField * b.toField := by
  unfold addressProduct
  split
  · next h => have ha : a = Word.ofField 1 := by cases a; cases h; rfl
              simp only [ha, Word.toField_ofField, one_mul]
  · split
    · next h => have hb : b = Word.ofField 1 := by cases b; cases h; rfl
                simp only [hb, Word.toField_ofField, mul_one]
    · exact Word.toField_mulMasked a b

/-- Reject extension words outside the base field using their two upper coordinates. -/
@[inline] def requireWord (value : WordExt3) : Except Error Word :=
  if value.c1.val = 0 ∧ value.c2.val = 0 then .ok value.c0 else .error .notInK

/-- Embed a base-field word in the cubic extension without allocating a coefficient vector. -/
@[inline] def base (value : Word) : WordExt3 := ⟨value, ⟨0⟩, ⟨0⟩⟩

/-- Multiply extension words, specializing the subfield when both upper pairs vanish. -/
@[inline] def product (a b : WordExt3) : WordExt3 :=
  if a.c1.val = 0 ∧ a.c2.val = 0 ∧ b.c1.val = 0 ∧ b.c2.val = 0 then
    base (Word.mulMasked a.c0 b.c0)
  else WordExt3.mul a b

/-- Invert in the base field whenever possible, retaining extension inversion for general words. -/
@[inline] def inverse (a : WordExt3) : WordExt3 :=
  if a.c1.val = 0 ∧ a.c2.val = 0 then base (Word.invMasked a.c0) else WordExt3.invWord a

/-- Resolve a machine-word address through the native reverse index. -/
@[inline] def resolve (book : WordBook n) (address : Word) : Except Error Nat :=
  match book.lookup address with
  | some i => .ok i
  | none => .error .address

/-- Specialized register storage with both coordinates held as unboxed word fields. -/
structure Registers where
  /-- Current polynomial-coordinate program counter. -/
  pc : Word
  /-- Current polynomial-coordinate frame pointer. -/
  fp : Word

/-- One chronological row record with unboxed registers and field counts. -/
structure WordStep where
  /-- The source program counter. -/
  pc : Word
  /-- The source frame pointer. -/
  fp : Word
  /-- Decoded instruction shared with the fixed bytecode. -/
  instruction : WordInstr
  /-- Memory pre-access counters in bus order. -/
  counts : Array Word
  /-- Resolved operand indices in memory-bus order. -/
  cells : Array Nat
  /-- Bytecode pre-access counter. -/
  bytecodeCount : Word

/-- Reference row interpretation used by diagnostics and the specification builder. -/
def WordStep.view (step : WordStep) : Step :=
  ⟨⟨step.pc.toField, step.fp.toField⟩, step.instruction.view,
    step.counts.map Word.toField, step.bytecodeCount.toField⟩

/-- Native execution state with packed values and machine-word register coordinates. -/
structure Machine (n : Nat) where
  /-- Shared address index and powers retained for witness construction. -/
  book : WordBook n
  /-- Packed write-once memory. -/
  memory : WordMemory n
  /-- Program counter as an unboxed polynomial word. -/
  pc : Word
  /-- Frame pointer as an unboxed polynomial word. -/
  fp : Word
  /-- Natural bytecode multiplicities. -/
  bytecodeCounts : Array Nat
  /-- Chronological records. -/
  steps : Array WordStep
  /-- First unreserved cell. -/
  nextFree : Nat

/-- Reference interpretation, constructing the specification's complete address index for diagnostics. -/
def Machine.view (memoryLog : Nat) (machine : Machine n) : Prover.Machine :=
  ⟨{machine.memory.view with addresses := Addresses.build memoryLog},
    ⟨machine.pc.toField, machine.fp.toField⟩, machine.bytecodeCounts,
    machine.steps.map WordStep.view, machine.nextFree⟩



/-- Resolve all operands without any specification-field conversions. -/
@[inline] def resolveAll (book : WordBook n) (addresses : Array Word) : Except Error (Array Nat) :=
  addresses.mapM (resolve book)

/-- Bump one packed-memory natural count and return its word power. -/
@[inline] def bump (book : WordBook n) (memory : WordMemory n) (i : Nat) : Except Error (Word × WordMemory n) :=
  if hi : i < n then
    .ok (book.power memory.counts[i], memory.setCount ⟨i, hi⟩ (memory.counts[i] + 1))
  else .error .address

/-- Pack canonical two-limb input cells into the Keccak lane order. -/
def cellsToWordState (odd : Bool) (cells : Array WordExt3) : Array UInt64 :=
  Array.ofFn fun i : Fin 25 =>
    if i.val < 17 then
      if odd then
        let j := (i.val + 1) / 2
        if i.val % 2 = 0 then cells[j]!.c1.val else cells[j]!.c0.val
      else
        let j := i.val / 2
        if i.val % 2 = 0 then cells[j]!.c0.val else cells[j]!.c1.val
    else
      let j := 9 + (i.val - 17) / 2
      if (i.val - 17) % 2 = 0 then cells[j]!.c0.val else cells[j]!.c1.val

/-- Pack one output cell from the scalar permutation lanes. -/
def wordStateToCell (odd : Bool) (lanes : Array UInt64) (c : Nat) : WordExt3 :=
  if c < 9 then
    if odd then
      if c = 0 then ⟨⟨0⟩, ⟨lanes[0]!⟩, ⟨0⟩⟩
      else ⟨⟨lanes[2 * c - 1]!⟩, ⟨lanes[2 * c]!⟩, ⟨0⟩⟩
    else if c = 8 then ⟨⟨lanes[16]!⟩, ⟨0⟩, ⟨0⟩⟩
      else ⟨⟨lanes[2 * c]!⟩, ⟨lanes[2 * c + 1]!⟩, ⟨0⟩⟩
  else ⟨⟨lanes[17 + 2 * (c - 9)]!⟩, ⟨lanes[18 + 2 * (c - 9)]!⟩, ⟨0⟩⟩

/-- Read all initialized input cells. -/
@[inline] def readAll (memory : WordMemory n) (cells : Array Nat) : Except Error (Array WordExt3) :=
  cells.mapM memory.read

/-- Consume all accesses sequentially, retaining alias-sensitive natural counts. -/
@[inline] def bumpAll (book : WordBook n) (memory : WordMemory n) (cells : Array Nat) : Except Error (Array Word × WordMemory n) := do
  if cells.size = 3 then
    let (c0, memory) ← bump book memory cells[0]!
    let (c1, memory) ← bump book memory cells[1]!
    let (c2, memory) ← bump book memory cells[2]!
    return (#[c0, c1, c2], memory)
  if cells.size = 1 then
    let (c0, memory) ← bump book memory cells[0]!
    return (#[c0], memory)
  let mut memory := memory
  let mut counts := #[]
  for i in cells do
    let (count, next) ← bump book memory i
    memory := next
    counts := counts.push count
  return (counts, memory)

/-- Arithmetic execution, including Rust's unique-unknown MUL back-solve rule. -/
@[inline] def performArithmetic (book : WordBook n) (memory : WordMemory n) (r : Registers) (cached : Option (Array Nat)) (isXor : Bool) (a b c : Word) :
    Except Error (WordMemory n × Array Nat × Registers) := do
  let cells ← match cached with
    | some cells => pure cells
    | none => do
      let ia ← resolve book (addressProduct r.fp a)
      let ib ← resolve book (addressProduct r.fp b)
      let ic ← resolve book (addressProduct r.fp c)
      pure #[ia, ib, ic]
  let ia := cells[0]!
  let ib := cells[1]!
  let ic := cells[2]!
  let (va, vb, memory) ←
    match memory.peek ia, memory.peek ib with
    | some va, some vb => pure (va, vb, memory)
    | some known, none => do
      if isXor then throw .uninitialized
      let result ← memory.read ic
      if known = base ⟨0⟩ then throw .zeroDivisor
      let missing := product result (inverse known)
      let memory ← memory.write ib missing
      pure (known, missing, memory)
    | none, some known => do
      if isXor then throw .uninitialized
      let result ← memory.read ic
      if known = base ⟨0⟩ then throw .zeroDivisor
      let missing := product result (inverse known)
      let memory ← memory.write ia missing
      pure (missing, known, memory)
    | none, none => throw .uninitialized
  let value := if isXor then WordExt3.add va vb else product va vb
  let memory ← memory.write ic value
  return (memory, cells, ⟨Word.mk (Word.xtime r.pc.val), r.fp⟩)

/-- Execute the write-producing arms of the six instructions, returning accessed cells and successor registers. -/
@[inline] def perform (book : WordBook n) (memory : WordMemory n) (r : Registers) (cached : Option (Array Nat)) : WordInstr →
    Except Error (WordMemory n × Array Nat × Registers)
  | .xor a b c => performArithmetic book memory r cached true a b c
  | .mulNative a b c => performArithmetic book memory r cached false a b c
  | .setConstant o value => do
    let i ← match cached with
      | some cells => pure cells[0]!
      | none => resolve book (addressProduct r.fp o)
    let next ← memory.write i value
    return (next, #[i], ⟨Word.mk (Word.xtime r.pc.val), r.fp⟩)
  | .deref o1 o2 o3 mode => do
    let a1 ← resolve book (addressProduct r.fp o1)
    let pointer ← requireWord (← memory.read a1)
    let a2 ← resolve book (addressProduct pointer o2)
    let a3 ← resolve book (addressProduct r.fp o3)
    let memory ← match mode with
      | .cell => memory.equate a2 a3
      | .pc => memory.write a2 (base (Word.mulMasked ((book.power 2)) r.pc))
      | .fp => memory.write a2 (base r.fp)
    return (memory, #[a1, a2, a3], ⟨Word.mk (Word.xtime r.pc.val), r.fp⟩)
  | .jump oc od of => do
    let cells ← match cached with
      | some cells => pure cells
      | none => resolveAll book #[addressProduct r.fp oc, addressProduct r.fp od, addressProduct r.fp of]
    let words ← readAll memory cells
    let values ← words.mapM requireWord
    let next := if values[0]!.val = 0 then ⟨Word.mk (Word.xtime r.pc.val), r.fp⟩ else ⟨values[1]!, values[2]!⟩
    return (memory, cells, next)
  | .keccak om tail b8 cap out oddIn oddOut => do
    let inputAddresses := Array.ofFn fun c : Fin 13 =>
      if h : c.val < 4 then addressProduct r.fp om[c.val]
      else if c.val < 8 then Word.mulMasked (Word.mulMasked (book.power (c.val - 4)) r.fp) tail
      else if c.val = 8 then addressProduct r.fp b8
      else Word.mulMasked (Word.mulMasked (book.power (c.val - 9)) r.fp) cap
    let inputs ← resolveAll book inputAddresses
    let words ← readAll memory inputs
    if !(words.all fun value => value.c2.val == 0) then throw .notCanonical
    let state := cellsToWordState oddIn words
    let output := CompStark.Keccak.f1600 state
    let outputs ← resolveAll book (Array.ofFn fun c : Fin 13 => Word.mulMasked (Word.mulMasked (book.power c.val) r.fp) out)
    let mut memory := memory
    for c in List.finRange 13 do
      memory ← memory.write outputs[c.val]! (wordStateToCell oddOut output c.val)
    return (memory, inputs ++ outputs, ⟨⟨Word.xtime r.pc.val⟩, r.fp⟩)

/-- Resolve the optional allocation requested by one compiled hint. -/
@[inline] def hintAllocation (book : WordBook n) (frame : Nat) (hint : WordHint) (machine : Machine n) : Except Error (Option (Nat × Nat)) := do
  match hint with
  | .frameAddress offset =>
    if frame + offset < n then pure none else throw .address
  | .alloc pointer size => pure (some (pointer, size))
  | .allocDyn pointer sizeCell => do
    let value ← requireWord (← machine.memory.read (frame + sizeCell))
    let some count := book.lookup value | throw .address
    pure (some (pointer, count))
  | .allocFrames pointer size endCell startInverse tail => do
    let value ← requireWord (← machine.memory.read (frame + endCell))
    let some count := book.lookup (Word.mulMasked value startInverse) | throw .address
    pure (some (pointer, size * count + tail))

/-- Reserve one region and initialize its pointer if it is unwritten. -/
@[inline] def allocateAt (book : WordBook n) (frame pointer size : Nat) (machine : Machine n) : Except Error (Machine n) := do
  let mut machine := machine
  let i := frame + pointer
  if i ≥ n then throw .address
  if (machine.memory.peek i).isNone then
    let endIndex := machine.nextFree + size
    if endIndex ≥ n then throw .address
    let memory ← machine.memory.write i (base (book.power machine.nextFree))
    machine := {machine with memory := memory, nextFree := endIndex}
  return machine

/-- Apply one allocation hint at a resolved frame index. -/
@[inline] def applyHintAt (book : WordBook n) (frame : Nat) (hint : WordHint) (machine : Machine n) : Except Error (Machine n) := do
  let allocation ← hintAllocation book frame hint machine
  match allocation with
  | none => pure machine
  | some (pointer, size) => allocateAt book frame pointer size machine

/-- Apply the compiled allocation schedule without emitting memory-bus reads for advice. -/
@[inline] def applyHints (book : WordBook n) (frame : Nat) (hints : List WordHint) (machine : Machine n) : Except Error (Machine n) := do
  if frame ≥ n then throw .address
  let mut machine := machine
  for hint in hints do
    machine ← applyHintAt book frame hint machine
  return machine

/-- Execute one decoded instruction at the retained PC and frame indices and append its record. -/
@[inline] def advance (book : WordBook n) (code : WordCode) (pc frame : Nat) (machine : Machine n) : Except Error (Machine n) := do
  let length := code.instructions.size
  if hpc : pc < length then
    let machine ← applyHints book frame ((code.hints[pc]?.getD [])) machine
    let ins := code.instructions[pc]'hpc
    let cached := do
      let operands ← code.operands[pc]?.join
      let cells := operands.map (frame + ·)
      if cells.all (fun i => decide (i < n)) then some cells else none
    let (memory, cells, regs) ← perform book machine.memory ⟨machine.pc, machine.fp⟩ cached ins
    let (counts, memory) ← bumpAll book memory cells
    let some count := machine.bytecodeCounts[pc]? | throw .address
    return { book := book
             memory := memory
             pc := regs.pc
             fp := regs.fp
             bytecodeCounts := machine.bytecodeCounts.set! pc (count + 1)
             steps := machine.steps.push ⟨machine.pc, machine.fp, ins, counts, cells, book.power count⟩
             nextFree := machine.nextFree }
  else throw .address

/-- Tail-recursive execution with scalar registers and exponent indices, resolving only changed control flow. -/
def loop (book : WordBook n) (code : WordCode) (targetPc targetFp : UInt64) :
    Nat → WordMemory n → UInt64 → UInt64 → Nat → Nat → Array Nat → Array WordStep → Nat → Except Error (Machine n)
  | fuel, memory, pc, fp, pcIndex, frame, bytecodeCounts, steps, nextFree =>
    if pc = targetPc ∧ fp = targetFp then .ok ⟨book, memory, ⟨pc⟩, ⟨fp⟩, bytecodeCounts, steps, nextFree⟩
    else match fuel with
    | 0 => .error .fuel
    | fuel + 1 => do
      let machine ← advance book code pcIndex frame ⟨book, memory, ⟨pc⟩, ⟨fp⟩, bytecodeCounts, steps, nextFree⟩
      let nextPc := if machine.pc.val = Word.xtime pc then pcIndex + 1
        else (book.lookup machine.pc).getD n
      let nextFrame := if machine.fp.val = fp then frame
        else (book.lookup machine.fp).getD n
      loop book code targetPc targetFp fuel machine.memory machine.pc.val machine.fp.val nextPc nextFrame
        machine.bytecodeCounts machine.steps machine.nextFree

/-- Execute to the fixed halt pair using the scalar-register loop. -/
def runTo (book : WordBook n) (code : WordCode) (target : Registers) (fuel : Nat) (machine : Machine n) :
    Except Error (Machine n) :=
  loop book code target.pc.val target.fp.val fuel machine.memory machine.pc.val machine.fp.val
    ((book.lookup machine.pc).getD n) ((book.lookup machine.fp).getD n) machine.bytecodeCounts machine.steps machine.nextFree

/-- Execute decoded fixed bytecode with machine-word arithmetic throughout the instruction loop. -/
def execute (code : Executable) (input : PublicInput) (memoryLog fuel : Nat) : Except Error (Machine (2 ^ memoryLog)) := do
  if !(minLogMem ≤ memoryLog && memoryLog ≤ maxLogMem && code.program.logSize ≤ memoryLog &&
      2 ≤ code.mainFrame && code.mainFrame < 2 ^ memoryLog) then throw .shape
  if hf : 8 * (3 * 2 ^ memoryLog) < USize.size then
    let book ← WordBook.build (2 ^ memoryLog) (by omega)
    let decoded := WordCode.decode code book
    let memory := WordMemory.empty ⟨memoryLog, {}⟩ (2 ^ memoryLog) hf
    let memory ← memory.write 0 (.ofField input.word0)
    let memory ← memory.write 1 (.ofField input.word1)
    let target : Registers := ⟨book.power (2 ^ code.program.logSize - 1), ⟨1⟩⟩
    runTo book decoded target fuel ⟨book, memory, ⟨1⟩, ⟨1⟩,
      Array.replicate decoded.instructions.size 0, #[], code.mainFrame⟩
  else throw .shape

end Native
end LeanVmSecurity.Prover.Fast
