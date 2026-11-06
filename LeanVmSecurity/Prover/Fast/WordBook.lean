/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.Buffer
public import LeanVmSecurity.Prover.Fast.Kernels

/-! Packed exponent-address indexing and consecutive powers. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field BF64

/-- Checked reverse exponent lookup with packed forward powers and packed open-addressed slots. -/
structure WordBook (n : Nat) where
  /-- Packed powers in exponent order. -/
  powers : Packed.Buffer n
  /-- A slot holds its exponent plus one; zero denotes an empty slot. -/
  slots : Packed.Buffer (2 * n)
  /-- All packed byte offsets fit the native index carrier. -/
  fits : 24 * n < USize.size

namespace WordBook

/-- Mix all address bits into the initial packed reverse-index slot. -/
@[inline] def initialSlot (n : Nat) (address : UInt64) : USize :=
  let x := (address ^^^ (address >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  ((x ^^^ (x >>> 31)).toUSize % (2 * n).toUSize)

/-- Advance a probe by one slot, wrapping at the allocated capacity. -/
@[inline] def nextSlot (n : Nat) (slot : USize) : USize :=
  let next := slot + 1
  if next < (2 * n).toUSize then next else 0

/-- Fill consecutive powers without allocating a boxed field element. -/
def fillPowers : (remaining start : Nat) → start + remaining ≤ n → UInt64 → Packed.Buffer n →
    24 * n < USize.size → Packed.Buffer n
  | 0, _, _, _, powers, _ => powers
  | remaining + 1, start, h, power, powers, hf =>
    fillPowers remaining (start + 1) (by omega) (Word.xtime power)
      (writeWord powers ⟨start, by omega⟩ ⟨power⟩ (by omega)) hf

/-- Insert one exponent, checking both the sentinel and each collision's full forward word. -/
@[inline] def insert (powers : Packed.Buffer n) (hf : 24 * n < USize.size) (address : UInt64) (index : Nat) :
    Nat → USize → Packed.Buffer (2 * n) → Except Error (Packed.Buffer (2 * n))
  | 0, _, _ => .error .shape
  | fuel + 1, slot, slots =>
    if hs : slot.toNat < 2 * n then
      let candidate := (readWord slots ⟨slot.toNat, hs⟩ (by omega)).val.toNat
      if candidate = 0 then
        .ok (writeWord slots ⟨slot.toNat, hs⟩ ⟨UInt64.ofNat (index + 1)⟩ (by omega))
      else if hc : candidate - 1 < n then
        if (readWord powers ⟨candidate - 1, hc⟩ (by omega)).val = address then
          .ok (writeWord slots ⟨slot.toNat, hs⟩ ⟨UInt64.ofNat (index + 1)⟩ (by omega))
        else insert powers hf address index fuel (nextSlot n slot) slots
      else .error .shape
    else .error .shape

/-- Build the packed reverse index from the complete consecutive-power buffer. -/
def build (n : Nat) (hf : 24 * n < USize.size) : Except Error (WordBook n) := do
  let powers := fillPowers n 0 (by omega) 1 (zeros n) hf
  let mut slots : Packed.Buffer (2 * n) := zeros (2 * n)
  for hi : i in [0:n] do
    let power := readWord powers ⟨i, hi.upper⟩ (by omega)
    slots ← insert powers hf power.val i (2 * n) (initialSlot n power.val) slots
  return ⟨powers, slots, hf⟩

/-- Follow a bounded linear-probe chain and validate every hit against the full forward word. -/
@[inline] def probe (book : WordBook n) (address : UInt64) : Nat → USize → Option Nat
  | 0, _ => none
  | fuel + 1, slot =>
    if hs : slot.toNat < 2 * n then
      let candidate := (readWord book.slots ⟨slot.toNat, hs⟩ (by have := book.fits; omega)).val.toNat
      if candidate = 0 then none
      else if hc : candidate - 1 < n then
        if (readWord book.powers ⟨candidate - 1, hc⟩ (by have := book.fits; omega)).val = address then
          some (candidate - 1)
        else probe book address fuel (nextSlot n slot)
      else none
    else none

/-- Resolve an address only after checking its packed forward coordinate. -/
@[inline] def lookup (book : WordBook n) (address : Word) : Option Nat :=
  probe book address.val (2 * n) (initialSlot n address.val)

/-- Return an exponent power, with word exponentiation beyond the stored prefix. -/
@[inline] def power (book : WordBook n) (i : Nat) : Word :=
  if hi : i < n then readWord book.powers ⟨i, hi⟩ (by have := book.fits; omega)
  else BF64.wordPow ⟨1⟩ Word.mulMasked ⟨2⟩ i

end WordBook
end LeanVmSecurity.Prover.Fast
