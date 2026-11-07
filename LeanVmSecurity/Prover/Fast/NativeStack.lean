/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeExecute
public import LeanVmSecurity.Prover.Fast.Stack

/-! Word-carrier row expansion and preallocated physical-column storage. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization
open LeanVmSecurity.Protocol LeanVmSecurity.Instance BF64

/-- Physical table index of a decoded instruction. -/
@[inline] def table : WordInstr → Nat
  | .xor .. => 0 | .mulNative .. => 1 | .setConstant .. => 2
  | .deref .. => 3 | .jump .. => 4 | .keccak .. => 5

/-- Twelve scalar rounds of Keccak, retaining the same lane order as the full permutation. -/
def middleState (s : Array UInt64) : Array UInt64 :=
  CompStark.Keccak.permute 12 0
    s[0]! s[1]! s[2]! s[3]! s[4]! s[5]! s[6]! s[7]! s[8]! s[9]! s[10]!
    s[11]! s[12]! s[13]! s[14]! s[15]! s[16]! s[17]! s[18]! s[19]!
    s[20]! s[21]! s[22]! s[23]! s[24]!

/-- Expand a chronological record using only word arithmetic and final packed-memory reads. -/
@[inline] def row (machine : Machine n) (step : WordStep) : Array Word := Id.run do
  let value := fun i => (machine.memory.peek (step.cells[i]?.getD n)).getD ⟨⟨0⟩, ⟨0⟩, ⟨0⟩⟩
  let count := fun i => step.counts[i]?.getD ⟨0⟩
  let pc := step.pc
  let fp := step.fp
  let bc := step.bytecodeCount
  match step.instruction with
  | .xor a b c | .mulNative a b c =>
    let va := value 0
    let vb := value 1
    return #[pc, fp, a, b, c, va.c0, va.c1, va.c2, vb.c0, vb.c1, vb.c2,
      count 0, count 1, count 2, bc]
  | .setConstant o k =>
    return #[pc, fp, o, k.c0, k.c1, k.c2, count 0, bc]
  | .deref a b c mode =>
    let (fpc, ffp) : Word × Word := match mode with
      | .cell => (⟨0⟩, ⟨0⟩) | .pc => (⟨1⟩, ⟨0⟩) | .fp => (⟨0⟩, ⟨1⟩)
    let va := value 0
    let vc := value 2
    return #[pc, fp, a, b, c, fpc, ffp, va.c0, vc.c0, vc.c1, vc.c2,
      count 0, count 1, count 2, bc]
  | .jump c d f =>
    let condition := (value 0).c0
    return #[pc, fp, c, d, f, condition, (value 1).c0, (value 2).c0,
      count 0, count 1, count 2, bc, Word.invMasked condition,
      if condition.val = 0 then ⟨0⟩ else ⟨1⟩]
  | .keccak om tail b8 cap out oddIn oddOut =>
    let inputs := Array.ofFn fun c : Fin 13 => value c.val
    let input := cellsToWordState oddIn inputs
    let middle := middleState input
    let output := CompStark.Keccak.f1600 input
    let free := if oddIn then inputs[0]!.c0 else inputs[8]!.c1
    return #[pc, fp] ++ om.toArray ++
      #[tail, b8, cap, out, if oddIn then ⟨1⟩ else ⟨0⟩,
        if oddOut then ⟨1⟩ else ⟨0⟩, free] ++ step.counts ++ #[bc] ++
      input.map Word.mk ++ middle.map Word.mk ++ output.map Word.mk

/-- A packed byte buffer whose offsets are representable by the machine-size index carrier. -/
structure Bytes where
  /-- Contiguous physical-column bytes. -/
  data : ByteArray
  /-- The byte length fits the native index width. -/
  fits : data.size < USize.size

/-- Store a word in the preallocated stack using machine-size byte indexing. -/
@[inline] def store (buffer : Bytes) (offset : USize) (value : Word) : Bytes :=
  let bytes := buffer.data
  if h : offset.toNat + 8 ≤ bytes.size then
    let first := bytes.usetUInt32LE offset value.val.toUInt32 (by omega)
    let next := first.usetUInt32LE (offset + 4) (value.val >>> 32).toUInt32 (by
      have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt' (lt_of_lt_of_le (by decide) USize.le_size)
      rw [USize.toNat_add, h4]
      change (offset.toNat + 4) % USize.size + 4 ≤ first.size
      rw [Nat.mod_eq_of_lt (by have hf : bytes.size < USize.size := buffer.fits; omega), ByteArray.size_usetUInt32LE]
      omega)
    ⟨next, by simpa only [next, first, ByteArray.size_usetUInt32LE] using buffer.fits⟩
  else buffer

/-- Fill a contiguous column prefix, leaving the already-zero padding untouched. -/
@[specialize] def column (f : Nat → Word) : Nat → USize → Bytes → Bytes
  | 0, _, bytes => bytes
  | count + 1, offset, bytes =>
    column f count (offset + 8) (store bytes offset (f count))

/-- Fill a column in chronological row order. -/
@[inline] def writeColumn (bytes : Bytes) (offset count : Nat) (f : Nat → Word) : Bytes :=
  column (fun i => f (count - 1 - i)) count (8 * offset).toUSize bytes

/-- Write a logical coordinate directly at its final physical column and row. -/
@[inline] def emit (offsets : Array USize) (row : USize) (bytes : Bytes) (column : Nat) (value : Word) : Bytes :=
  store bytes (offsets[column]! + row * 8) value

/-- Emit one executed row without allocating a row array for the arithmetic and control tables. -/
@[inline] def emitRow (machine : Machine n) (step : WordStep) (offsets : Array USize) (index : USize)
    (bytes : Bytes) : Bytes := Id.run do
  let value := fun i => (machine.memory.peek (step.cells[i]?.getD n)).getD ⟨⟨0⟩, ⟨0⟩, ⟨0⟩⟩
  let count := fun i => step.counts[i]?.getD ⟨0⟩
  let pc := step.pc
  let fp := step.fp
  let bc := step.bytecodeCount
  match step.instruction with
  | .xor a b c | .mulNative a b c =>
    let va := value 0
    let vb := value 1
    let bytes := emit offsets index bytes 0 (pc)
    let bytes := emit offsets index bytes 1 (fp)
    let bytes := emit offsets index bytes 2 (a)
    let bytes := emit offsets index bytes 3 (b)
    let bytes := emit offsets index bytes 4 (c)
    let bytes := emit offsets index bytes 5 (va.c0)
    let bytes := emit offsets index bytes 6 (va.c1)
    let bytes := emit offsets index bytes 7 (va.c2)
    let bytes := emit offsets index bytes 8 (vb.c0)
    let bytes := emit offsets index bytes 9 (vb.c1)
    let bytes := emit offsets index bytes 10 (vb.c2)
    let bytes := emit offsets index bytes 11 (count 0)
    let bytes := emit offsets index bytes 12 (count 1)
    let bytes := emit offsets index bytes 13 (count 2)
    let bytes := emit offsets index bytes 14 (bc)
    return bytes
  | .setConstant o k =>
    let bytes := emit offsets index bytes 0 (pc)
    let bytes := emit offsets index bytes 1 (fp)
    let bytes := emit offsets index bytes 2 (o)
    let bytes := emit offsets index bytes 3 (k.c0)
    let bytes := emit offsets index bytes 4 (k.c1)
    let bytes := emit offsets index bytes 5 (k.c2)
    let bytes := emit offsets index bytes 6 (count 0)
    let bytes := emit offsets index bytes 7 (bc)
    return bytes
  | .deref a b c mode =>
    let (fpc, ffp) : Word × Word := match mode with
      | .cell => (⟨0⟩, ⟨0⟩) | .pc => (⟨1⟩, ⟨0⟩) | .fp => (⟨0⟩, ⟨1⟩)
    let va := value 0
    let vc := value 2
    let bytes := emit offsets index bytes 0 (pc)
    let bytes := emit offsets index bytes 1 (fp)
    let bytes := emit offsets index bytes 2 (a)
    let bytes := emit offsets index bytes 3 (b)
    let bytes := emit offsets index bytes 4 (c)
    let bytes := emit offsets index bytes 5 (fpc)
    let bytes := emit offsets index bytes 6 (ffp)
    let bytes := emit offsets index bytes 7 (va.c0)
    let bytes := emit offsets index bytes 8 (vc.c0)
    let bytes := emit offsets index bytes 9 (vc.c1)
    let bytes := emit offsets index bytes 10 (vc.c2)
    let bytes := emit offsets index bytes 11 (count 0)
    let bytes := emit offsets index bytes 12 (count 1)
    let bytes := emit offsets index bytes 13 (count 2)
    let bytes := emit offsets index bytes 14 (bc)
    return bytes
  | .jump c d f =>
    let condition := (value 0).c0
    let bytes := emit offsets index bytes 0 (pc)
    let bytes := emit offsets index bytes 1 (fp)
    let bytes := emit offsets index bytes 2 (c)
    let bytes := emit offsets index bytes 3 (d)
    let bytes := emit offsets index bytes 4 (f)
    let bytes := emit offsets index bytes 5 (condition)
    let bytes := emit offsets index bytes 6 ((value 1).c0)
    let bytes := emit offsets index bytes 7 ((value 2).c0)
    let bytes := emit offsets index bytes 8 (count 0)
    let bytes := emit offsets index bytes 9 (count 1)
    let bytes := emit offsets index bytes 10 (count 2)
    let bytes := emit offsets index bytes 11 (bc)
    let bytes := emit offsets index bytes 12 (Word.invMasked condition)
    let bytes := emit offsets index bytes 13 (if condition.val = 0 then ⟨0⟩ else ⟨1⟩)
    return bytes
  | .keccak .. =>
    let expanded := row machine step
    let mut bytes := bytes
    for c in [0:90] do
      bytes := emit offsets index bytes c expanded[c]!
    return bytes

/-- Build every physical column directly in its final packed placement. -/
def stack (memoryLog : Nat) (prog : Program) (machine : Machine n) : Except Error ByteArray := do
  let mut counts := Array.replicate 6 0
  for step in machine.steps do
    counts := counts.modify (table step.instruction) (· + 1)
  let layout : Layout := ⟨fun t => counts[t.val]!, memoryLog⟩
  let ordered := pieces prog layout
  let total := (ordered.map fun p => 2 ^ p.height prog layout).sum
  let block := 2 ^ (Fast.stackLog prog layout - 6)
  let committed := (total + block - 1) / block * block
  let initial := ByteArray.zeros (8 * committed)
  if hf : initial.size < USize.size then
    let mut bytes : Bytes := ⟨initial, hf⟩
    let mut offset := 0
    let mut routes : Array (Array USize) :=
      #[Array.replicate 15 0, Array.replicate 15 0, Array.replicate 8 0,
        Array.replicate 15 0, Array.replicate 14 0, Array.replicate 90 0]
    for piece in ordered do
      let length := 2 ^ piece.height prog layout
      match piece with
      | .column table col =>
        let c := if table.val = 5 then col.val + 14 else col.val
        routes := routes.modify table.val (fun cols => cols.set! c (8 * offset).toUSize)
      | .memory limb =>
        bytes := writeColumn bytes offset n fun i =>
          if hi : i < n then
            if machine.memory.initialized[i]! = 0 then ⟨0⟩
            else Packed.read machine.memory.values ⟨3 * i + limb.val, by omega⟩
          else ⟨0⟩
      | .memoryFinalize =>
        bytes := writeColumn bytes offset n fun i => machine.book.power machine.memory.counts[i]!
      | .bytecodeFinalize =>
        bytes := writeColumn bytes offset length fun i => machine.book.power (machine.bytecodeCounts[i]?.getD 0)
      | .keccak =>
        let executed := counts[5]!
        let height := 2 ^ layout.height 5
        let middle := middleState (Array.replicate 25 0)
        for slot in [0:64] do
          let c := if slot < 50 then slot + 40 else slot - 50
          routes := routes.modify 5 (fun cols => cols.set! c (8 * (offset + slot * height)).toUSize)
          if 25 ≤ slot ∧ slot < 50 then
            bytes := writeColumn bytes (offset + slot * height + executed) (height - executed)
              fun _ => ⟨middle[slot - 25]!⟩
      offset := offset + length
    let mut positions := Array.replicate 6 0
    for step in machine.steps do
      let t := table step.instruction
      let i := positions[t]!
      bytes := emitRow machine step routes[t]! i.toUSize bytes
      positions := positions.set! t (i + 1)
    return bytes.data
  else throw .shape

end LeanVmSecurity.Prover.Fast.Native
