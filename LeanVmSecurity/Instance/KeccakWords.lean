/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.Bits
public import LeanVmSecurity.Arithmetization.Tables.Keccak

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-! Agreement between Annex C's Boolean rounds and the VM's word permutation. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A polynomial-basis bit of a wire word. -/
def wireBit (word : UInt64) (bit : Fin 64) : ZMod 2 := wordBits (wordLane word) bit

/-- Wire XOR is addition of binary coefficients. -/
theorem wireBit_xor (a b : UInt64) (bit : Fin 64) :
    wireBit (a ^^^ b) bit = wireBit a bit + wireBit b bit :=
  congrFun (wordBits_add (wordLane a) (wordLane b)) bit

/-- Wire AND is multiplication of binary coefficients. -/
theorem wireBit_and (a b : UInt64) (bit : Fin 64) :
    wireBit (a &&& b) bit = wireBit a bit * wireBit b bit := by
  dsimp [wireBit, wordBits, wordLane]
  simp only [UInt64.toBitVec_and, BitVec.getElem_and]
  have binary (x y : Bool) :
      (if x && y then (1 : ZMod 2) else 0) = (if x then 1 else 0) * (if y then 1 else 0) := by
    cases x <;> cases y <;> decide
  exact binary _ _

/-- Wire complementation is addition of the binary unit. -/
theorem wireBit_not (a : UInt64) (bit : Fin 64) :
    wireBit (~~~a) bit = 1 + wireBit a bit := by
  dsimp [wireBit, wordBits, wordLane]
  simp only [UInt64.toBitVec_not, BitVec.getElem_not]
  have binary (x : Bool) : (if !x then (1 : ZMod 2) else 0) = 1 + (if x then 1 else 0) := by
    cases x <;> decide
  exact binary _

/-- The source rotation at zero is the identity, including UInt64's masked shifts. -/
theorem rotl64_zero (a : UInt64) : VCVio.Algorithms.Keccak.rotl64 a 0 = a := by
  change (a <<< (0 : UInt64) ||| (a >>> (64 : UInt64))) = a
  rw [UInt64.shiftLeft_zero]
  change (a ||| a) = a
  exact UInt64.or_self

/-- A source rotation is the standard little-endian cyclic bit permutation. -/
theorem wireBit_rotl (a : UInt64) (rotation : ℕ) (hr : rotation < 64) (bit : Fin 64) :
    wireBit (VCVio.Algorithms.Keccak.rotl64 a rotation) bit =
      wireBit a ⟨(bit.val + 64 - rotation) % 64, Nat.mod_lt _ (by decide)⟩ := by
  by_cases hz : rotation = 0
  · subst rotation
    rw [rotl64_zero]
    congr 1
    apply Fin.ext
    simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt bit.isLt]
  · have hrpos : 0 < rotation := by omega
    have hother : 64 - rotation < 64 := by omega
    have shifts :
        (VCVio.Algorithms.Keccak.rotl64 a rotation).toBitVec =
          a.toBitVec.rotateLeft rotation := by
      have left : (rotation.toUInt64.toBitVec % (64 : BitVec 64)).toNat = rotation := by
        change (rotation % 2 ^ 64) % 64 = rotation
        omega
      have right : ((64 - rotation).toUInt64.toBitVec % (64 : BitVec 64)).toNat = 64 - rotation := by
        change ((64 - rotation) % 2 ^ 64) % 64 = 64 - rotation
        omega
      simp only [VCVio.Algorithms.Keccak.rotl64, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
        BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', left, right]
      rw [BitVec.rotateLeft_eq_rotateLeftAux_of_lt hr]
      rfl
    have bit_eq : (a.toBitVec.rotateLeft rotation)[bit.val] =
        a.toBitVec[(bit.val + 64 - rotation) % 64] := by
      simp only [BitVec.getElem_rotateLeft, Nat.mod_eq_of_lt hr]
      split_ifs with h
      · congr 1; omega
      · congr 1; omega
    simp only [wireBit, wordBits, wordLane, BF64.toBitVec_ofBitVec, shifts, bit_eq]

/-- The binary state in the Annex C position order `bit + 64*lane`. -/
def stateBits (state : KeccakState) (position : Fin 1600) : ZMod 2 :=
  wireBit (state ⟨position.val / 64, by omega⟩) ⟨position.val % 64, by omega⟩

/-- Splitting an Annex C position recovers its lane and bit. -/
theorem stateBits_mk (state : KeccakState) (lane bit : ℕ) (hl : lane < 25) (hb : bit < 64) :
    stateBits state ⟨64 * lane + bit, by omega⟩ = wireBit (state ⟨lane, hl⟩) ⟨bit, hb⟩ := by
  have hd : (64 * lane + bit) / 64 = lane := by omega
  have hm : (64 * lane + bit) % 64 = bit := by omega
  simp only [stateBits, hd, hm]

/-- The parity of one five-lane column in the source's XOR association. -/
def columnParity (state : KeccakState) (x : ℕ) : UInt64 :=
  state ⟨x % 5, by omega⟩ ^^^ state ⟨x % 5 + 5, by omega⟩ ^^^
    state ⟨x % 5 + 10, by omega⟩ ^^^ state ⟨x % 5 + 15, by omega⟩ ^^^
    state ⟨x % 5 + 20, by omega⟩

/-- A wire column parity is the sum of its five binary coefficients. -/
theorem columnParity_bit (state : KeccakState) (x : ℕ) (bit : Fin 64) :
    wireBit (columnParity state x) bit =
      ∑ y : Fin 5, wireBit (state ⟨x % 5 + 5 * y.val, by omega⟩) bit := by
  simp only [columnParity, wireBit_xor, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Nat.mul_zero, Nat.add_zero, Finset.univ_eq_empty, Finset.sum_empty]
  ring

/-- Theta, rho and pi in lane form, using Annex C's inverse pi. -/
def linearWords (state : KeccakState) (lane : Fin 25) : UInt64 :=
  let old := Keccak.Gkr.inversePi lane.val
  VCVio.Algorithms.Keccak.rotl64
    (state old ^^^ (columnParity state ((old.val % 5 + 4) % 5) ^^^
      VCVio.Algorithms.Keccak.rotl64 (columnParity state ((old.val % 5 + 1) % 5)) 1))
    (Keccak.Gkr.rho old)

/-- Every rho rotation fits a wire lane. -/
theorem rho_lt (lane : Fin 25) : Keccak.Gkr.rho lane < 64 := by revert lane; decide

/-- Annex C's linear bit map is theta, rho and pi of the source wire round. -/
theorem linear_bits (state : KeccakState) (lane : Fin 25) (bit : Fin 64) :
    Keccak.Gkr.linear (stateBits state) ⟨64 * lane.val + bit.val, by omega⟩ =
      wireBit (linearWords state lane) bit := by
  have hd : (64 * lane.val + bit.val) / 64 = lane.val := by omega
  have hm : (64 * lane.val + bit.val) % 64 = bit.val := by omega
  rw [linearWords, wireBit_rotl _ _ (rho_lt _)]
  simp only [Keccak.Gkr.linear, hd, hm, wireBit_xor]
  rw [wireBit_rotl _ 1 (by decide)]
  simp only [columnParity_bit]
  simp (disch := omega) only [stateBits_mk]
  have shift (z : ℕ) : z + 64 - 1 = z + 63 := by omega
  simp only [shift, Nat.mod_mod]
  ring

/-- One word round with its lane permutation made explicit. -/
def wordRound (round : Fin 24) (state : KeccakState) (lane : Fin 25) : UInt64 :=
  let b := linearWords state
  let nonlinear := b lane ^^^
    ((~~~b ⟨5 * (lane.val / 5) + (lane.val % 5 + 1) % 5, by omega⟩) &&&
      b ⟨5 * (lane.val / 5) + (lane.val % 5 + 2) % 5, by omega⟩)
  if lane.val = 0 then nonlinear ^^^ VCVio.Algorithms.Keccak.roundConstants[round.val]! else nonlinear

/-- The explicit lane round is definitionally the source array implementation. -/
theorem wordRound_source (round : Fin 24) (state : KeccakState) (lane : Fin 25) :
    wordRound round state lane =
      (VCVio.Algorithms.Keccak.round (Array.ofFn state)
        VCVio.Algorithms.Keccak.roundConstants[round.val]!)[lane.val]! := by
  fin_cases lane <;>
    simp [wordRound, linearWords, columnParity, Keccak.Gkr.inversePi, Keccak.Gkr.rho,
      VCVio.Algorithms.Keccak.round, VCVio.Algorithms.Keccak.piLUT,
      VCVio.Algorithms.Keccak.rhoLUT, List.range_succ]

end LeanVmSecurity.Instance
