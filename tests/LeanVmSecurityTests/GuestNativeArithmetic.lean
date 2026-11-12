/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NativeArithmetic
public import LeanVmSecurity.Field.Generator
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NativeInstructions
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NativeArithmetic
public meta import LeanVmSecurity.Field.Generator
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NativeInstructions

/-! Generator offsets retain their specification value through certified word powers. -/

open LeanVmSecurity.Field
open LeanVmSecurity.Recursion.Translation.Dsl.NativeArithmetic

@[expose] public section

/-- A representative compiler offset exercises the original generator abbreviation. -/
def generatorOffset (n : Nat) : K := gpow n

example (a : K) (n : Nat) : power a n = a ^ n := power_eq a n
example (n : Nat) : generatorOffset n = gpow n := rfl

#guard power (gpow 3) 9 == gpow 27
#guard power 0 0 == 1
#guard power 0 31 == 0
#guard power (gpow 19) 0 == 1

/-- A raw decoder caller exercises the certified instruction compiler replacement. -/
def decodedInstruction (raw : LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction) :
    LeanVmSecurity.Semantics.Instr := raw.instruction

example (raw : LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction) :
    LeanVmSecurity.Recursion.Translation.Dsl.NativeInstructions.instruction raw = raw.instruction :=
  congrFun LeanVmSecurity.Recursion.Translation.Dsl.NativeInstructions.instruction_eq.symm raw
