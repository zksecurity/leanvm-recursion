/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.Kernels
public import LeanVmSecurity.Prover.Fast.WordBook

/-! Decoded instruction and allocation operands in the machine-word carriers. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Decoded instruction operands stored as unboxed polynomial-coordinate words. -/
inductive WordInstr where
  | xor (a b c : BF64.Word)
  | mulNative (a b c : BF64.Word)
  | setConstant (offset : BF64.Word) (value : BF64.WordExt3)
  | deref (a b c : BF64.Word) (mode : DerefMode)
  | jump (condition destination frame : BF64.Word)
  | keccak (message : Vector BF64.Word 4) (tail b8 capacity output : BF64.Word) (oddIn oddOut : Bool)

/-- Convert one typed public instruction to machine-word operands before dispatch. -/
def WordInstr.decode : Instr → WordInstr
  | .xor a b c => .xor (.ofField a) (.ofField b) (.ofField c)
  | .mulNative a b c => .mulNative (.ofField a) (.ofField b) (.ofField c)
  | .setConstant offset value => .setConstant (.ofField offset) (.ofField value)
  | .deref a b c mode => .deref (.ofField a) (.ofField b) (.ofField c) mode
  | .jump c d f => .jump (.ofField c) (.ofField d) (.ofField f)
  | .keccak om tail b8 capacity output oi oo =>
    .keccak (Vector.ofFn fun i => .ofField (om i)) (.ofField tail) (.ofField b8)
      (.ofField capacity) (.ofField output) oi oo

/-- Interpret a decoded instruction in the reference carriers. -/
def WordInstr.view : WordInstr → Instr
  | .xor a b c => .xor a.toField b.toField c.toField
  | .mulNative a b c => .mulNative a.toField b.toField c.toField
  | .setConstant offset value => .setConstant offset.toField value.toField
  | .deref a b c mode => .deref a.toField b.toField c.toField mode
  | .jump c d f => .jump c.toField d.toField f.toField
  | .keccak om tail b8 capacity output oi oo =>
    .keccak (fun i => om[i.val].toField) tail.toField b8.toField capacity.toField output.toField oi oo

/-- Decoding preserves every instruction operand and flag exactly. -/
@[simp] theorem WordInstr.view_decode (instruction : Instr) : (WordInstr.decode instruction).view = instruction := by
  cases instruction <;> simp only [decode, view, BF64.Word.toField_ofField,
    BF64.WordExt3.toField_ofField, Vector.getElem_ofFn, Fin.eta]

/-- Allocation advice with its single field operand held as an unboxed word. -/
inductive WordHint where
  | frameAddress (offset : Nat)
  | alloc (pointer size : Nat)
  | allocDyn (pointer sizeCell : Nat)
  | allocFrames (pointer size endCell : Nat) (startInverse : BF64.Word) (tail : Nat)

/-- Decode allocation advice once beside its instruction. -/
def WordHint.decode : Hint → WordHint
  | .frameAddress offset => .frameAddress offset
  | .alloc pointer size => .alloc pointer size
  | .allocDyn pointer sizeCell => .allocDyn pointer sizeCell
  | .allocFrames pointer size endCell startInverse tail =>
    .allocFrames pointer size endCell (.ofField startInverse) tail

/-- Reference interpretation of decoded allocation advice. -/
def WordHint.view : WordHint → Hint
  | .frameAddress offset => .frameAddress offset
  | .alloc pointer size => .alloc pointer size
  | .allocDyn pointer sizeCell => .allocDyn pointer sizeCell
  | .allocFrames pointer size endCell startInverse tail =>
    .allocFrames pointer size endCell startInverse.toField tail

/-- Advice decoding preserves every natural and field operand. -/
@[simp] theorem WordHint.view_decode (hint : Hint) : (WordHint.decode hint).view = hint := by
  cases hint <;> rfl

/-- Finite arrays used by the machine-word dispatcher. -/
structure WordCode where
  /-- The reference program retained for specification interpretation. -/
  program : Program
  /-- Reserved cells in the initial frame. -/
  mainFrame : Nat
  /-- Decoded instructions in bytecode-index order. -/
  instructions : Array WordInstr
  /-- Decoded allocation advice in the same order. -/
  hints : Array (List WordHint)
  /-- Checked nonnegative frame-relative memory operands. -/
  operands : Array (Option (Array Nat))

/-- Decode the compiled bytecode and allocation schedule before entering the execution loop. -/
def WordCode.decode (code : Executable) (book : WordBook n) : WordCode :=
  let instructions := Array.ofFn fun i => WordInstr.decode (code.program.code i)
  ⟨code.program, code.mainFrame, instructions,
    Array.ofFn (fun i => (code.hints i).map WordHint.decode),
    instructions.map fun instruction =>
      let operands := match instruction with
        | .xor a b c | .mulNative a b c | .jump a b c => some #[a, b, c]
        | .setConstant o _ => some #[o]
        | _ => none
      operands.bind (fun words => words.mapM book.lookup)⟩

/-- Decoding allocates precisely one instruction per public bytecode slot. -/
@[simp] theorem WordCode.instructions_size (code : Executable) (book : WordBook n) :
    (decode code book).instructions.size = 2 ^ code.program.logSize :=
  Array.size_ofFn

/-- Reading a decoded instruction recovers the exact public typed instruction. -/
@[simp] theorem WordCode.instruction_decode (code : Executable) (book : WordBook n)
    (i : Fin (2 ^ code.program.logSize)) :
    ((decode code book).instructions[i.val]'(by simpa only [instructions_size] using i.isLt)).view =
      code.program.code i := by
  simp only [decode, Array.getElem_ofFn, WordInstr.view_decode]

/-- Reading decoded advice recovers every scheduled hint in its original order. -/
@[simp] theorem WordCode.hints_decode (code : Executable) (book : WordBook n)
    (i : Fin (2 ^ code.program.logSize)) :
    (((decode code book).hints[i.val]'(by simpa only [decode, Array.size_ofFn] using i.isLt)).map
      WordHint.view) = code.hints i := by
  simp only [decode, Array.getElem_ofFn, List.map_map, Function.comp_def,
    WordHint.view_decode]
  exact List.map_id _

end LeanVmSecurity.Prover.Fast
