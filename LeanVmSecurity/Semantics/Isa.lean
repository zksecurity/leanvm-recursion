/-
Copyright (c) 2026 zkSecurity.
Adapted from leanerVM (Apache-2.0).
  LeanVmSecurity.Semantics.Isa

  The six opcodes with their bus codes, and the instance caps the verifier checks announced
  sizes against.
-/

module

public import LeanVmSecurity.Field.Generator

/-!
# Opcodes and instance bounds

The six opcode tags are consecutive powers of `g`; memory and bytecode sizes use exponent addressing.
-/

namespace LeanVmSecurity.Semantics

open LeanVmSecurity.Field

@[expose] public section

/-! ## Opcodes -/

/-- The six instructions, in bus-code order (specification §6.4). -/
inductive Opcode
  | xor
  | mulNative
  | setConstant
  | deref
  | jump
  | keccak
  deriving DecidableEq, Repr

/-- The bus code of an opcode: `g^0, …, g^5` in constructor order (specification §6.4). -/
def Opcode.code : Opcode → K
  | .xor => gpow 0
  | .mulNative => gpow 1
  | .setConstant => gpow 2
  | .deref => gpow 3
  | .jump => gpow 4
  | .keccak => gpow 5

/-- Distinct opcodes have distinct codes. -/
theorem Opcode.code_injective : Function.Injective Opcode.code := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide +kernel)

/-! ## Instance caps -/

/-- The least memory log-size, `2^16` cells (specification §2). -/
def minLogMem : ℕ := 16

/-- The greatest memory log-size, `2^32` cells (specification §2). -/
def maxLogMem : ℕ := 32

/-- The executed-row cap exponent: at most `2^32` rows per opcode table (specification §6.2, “Instance caps”; §8.5, “Setup”). -/
def maxLogRows : ℕ := 32

/-- The greatest bytecode log-size (specification §6.4). -/
def maxLogBytecode : ℕ := 32

end
end LeanVmSecurity.Semantics
