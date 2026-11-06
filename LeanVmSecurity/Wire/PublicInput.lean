/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Wire.Codec
public import LeanVmSecurity.Compiled.Transcript

/-! The verifier reads a 32-byte public input as four little-endian 64-bit words. -/

@[expose] public section
namespace LeanVmSecurity.Wire
open LeanVmSecurity.Field

/-- The deployed public-input bytes have four unrestricted base-field words. -/
def publicInput : Codec Semantics.PublicInput UInt8 := (vector word 4).map
  { toFun := fun lanes => ⟨lanes⟩
    invFun := Semantics.PublicInput.lanes
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Canonical production public-input bytes, without a bincode length field. -/
def publicInputBytes (input : Semantics.PublicInput) : ByteArray :=
  ⟨(publicInput.write input).toArray⟩

/-- Parse exactly four public-input words; short inputs and trailing bytes reject. -/
def parsePublicInput (input : ByteArray) : Option Semantics.PublicInput :=
  (publicInput.read input.data.toList).bind fun (value, rest) =>
    if rest.isEmpty then some value else none

/-- Public-input bytes retain all four limbs, in source order. -/
theorem parsePublicInput_bytes (input : Semantics.PublicInput) :
    parsePublicInput (publicInputBytes input) = some input := by
  have parsed : publicInput.read (publicInput.write input) = some (input, []) := by
    simpa only [List.append_nil] using publicInput.read_write input []
  change (publicInput.read (publicInput.write input)).bind _ = _
  rw [parsed]
  rfl

/-- Total statement projection used by same-coins adversaries; malformed statements reject. -/
def statementInput (input : ByteArray) : Semantics.PublicInput :=
  (parsePublicInput input).getD ⟨fun _ => 0⟩

/-- Successful public-input parsing determines the total projection exactly. -/
theorem statementInput_of_parse {input : ByteArray} {value : Semantics.PublicInput}
    (parsed : parsePublicInput input = some value) : statementInput input = value := by
  simp only [statementInput, parsed, Option.getD_some]

end LeanVmSecurity.Wire
