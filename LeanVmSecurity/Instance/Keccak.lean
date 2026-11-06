/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Instance.KeccakWords

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-! Agreement between Annex C's Boolean rounds and the VM's word permutation. -/

@[expose] public section

namespace LeanVmSecurity.Instance

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Arithmetization

/-- Both presentations use exactly the same twenty-four iota words. -/
theorem roundConstant_bits (round : Fin 24) (bit : Fin 64) :
    wireBit VCVio.Algorithms.Keccak.roundConstants[round.val]! bit =
      if (Keccak.Gkr.roundConstants round).testBit bit.val then 1 else 0 := by
  revert round bit
  decide +kernel

/-- The Annex C row shift preserves the lane's bit coordinate. -/
theorem along_position (lane : Fin 25) (bit : Fin 64) (k : ℕ) :
    Keccak.Gkr.along ⟨64 * lane.val + bit.val, by omega⟩ k =
      ⟨64 * (5 * (lane.val / 5) + (lane.val % 5 + k) % 5) + bit.val, by omega⟩ := by
  apply Fin.ext
  simp only [Keccak.Gkr.along]
  have hd : (64 * lane.val + bit.val) / 64 = lane.val := by omega
  have hm : (64 * lane.val + bit.val) % 64 = bit.val := by omega
  rw [hd, hm, Nat.add_comm ((lane.val % 5 + k) % 5)]

/-- One binary round agrees with the wire round at every lane and bit. -/
theorem round_bits_lane (round : Fin 24) (state : KeccakState)
    (lane : Fin 25) (bit : Fin 64) :
    Keccak.Gkr.round round (stateBits state) ⟨64 * lane.val + bit.val, by omega⟩ =
      wireBit (wordRound round state lane) bit := by
  simp only [Keccak.Gkr.round, along_position]
  rw [linear_bits state lane bit,
    linear_bits state ⟨5 * (lane.val / 5) + (lane.val % 5 + 1) % 5, by omega⟩ bit,
    linear_bits state ⟨5 * (lane.val / 5) + (lane.val % 5 + 2) % 5, by omega⟩ bit]
  unfold wordRound
  by_cases h : lane.val = 0
  · simp only [h, Nat.mul_zero, Nat.zero_add, bit.isLt, true_and, ↓reduceIte,
      wireBit_xor, wireBit_and, wireBit_not, roundConstant_bits]
  · have hn : ¬ 64 * lane.val + bit.val < 64 := by omega
    simp only [h, hn, false_and, ↓reduceIte, add_zero, wireBit_xor, wireBit_and, wireBit_not]

/-- The full binary state after one round is the bit decomposition of its wire state. -/
theorem round_bits (round : Fin 24) (state : KeccakState) :
    Keccak.Gkr.round round (stateBits state) = stateBits (wordRound round state) := by
  funext position
  let lane : Fin 25 := ⟨position.val / 64, by omega⟩
  let bit : Fin 64 := ⟨position.val % 64, by omega⟩
  have hp : position = ⟨64 * lane.val + bit.val, by omega⟩ := by
    apply Fin.ext
    dsimp [lane, bit]
    omega
  rw [hp, round_bits_lane, stateBits_mk]

/-- The wire implementation returns exactly twenty-five lanes after every round. -/
theorem source_round_size (state : Array UInt64) (constant : UInt64) :
    (VCVio.Algorithms.Keccak.round state constant).size = 25 := by
  simp only [VCVio.Algorithms.Keccak.round, Array.size_set!, Array.size_map,
    List.size_toArray, List.length_range]

/-- Reifying the explicit lane round recovers the source's complete array. -/
theorem wordRound_array (round : Fin 24) (state : KeccakState) :
    Array.ofFn (wordRound round state) = VCVio.Algorithms.Keccak.round (Array.ofFn state)
      VCVio.Algorithms.Keccak.roundConstants[round.val]! := by
  apply Array.ext (by rw [Array.size_ofFn, source_round_size])
  intro i hi hj
  rw [Array.getElem_ofFn]
  exact (wordRound_source round state ⟨i, by simpa only [Array.size_ofFn] using hi⟩).trans
    (getElem!_pos _ i hj)

/-- Consecutive wire rounds, retaining a bounded FIPS round index at each step. -/
def wordRounds (start : ℕ) : (count : ℕ) → start + count ≤ 24 → KeccakState → KeccakState
  | 0, _, state => state
  | count + 1, cap, state => wordRound ⟨start + count, by omega⟩
      (wordRounds start count (by omega) state)

/-- Reifying consecutive lane rounds is the source array fold over the same constants. -/
theorem wordRounds_array (start count : ℕ) (cap : start + count ≤ 24) (state : KeccakState) :
    Array.ofFn (wordRounds start count cap state) =
      (List.range count).foldl (fun s r => VCVio.Algorithms.Keccak.round s
        VCVio.Algorithms.Keccak.roundConstants[start + r]!) (Array.ofFn state) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [wordRounds, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [wordRound_array, ih]

/-- A twelve-round binary segment is exactly the bits of twelve consecutive source rounds. -/
theorem segmentState_bits {p : ℕ} (q : Keccak.Gkr.Witness p) (b : Fin (2 ^ (p + 4)))
    (segment : Fin 2) (state : KeccakState) (initial : Keccak.Gkr.startState q b segment = stateBits state)
    (count : ℕ) (cap : count ≤ 12) :
    Keccak.Gkr.segmentState q b segment count cap =
      stateBits (wordRounds (12 * segment.val) count (by omega) state) := by
  induction count with
  | zero => exact initial
  | succ count ih =>
    rw [Keccak.Gkr.segmentState, ih (by omega), round_bits]
    rfl

/-- Equal bits determine equal wire states. -/
theorem stateBits_injective : Function.Injective stateBits := by
  intro a b equal
  funext lane
  apply (show Function.Injective wordLane from fun x y h => by
    simpa only [laneWord_wordLane] using congrArg laneWord h)
  apply wordBits_injective
  funext bit
  have h := congrFun equal ⟨64 * lane.val + bit.val, by omega⟩
  exact ((stateBits_mk a lane.val bit.val lane.isLt bit.isLt).symm.trans h).trans
    (stateBits_mk b lane.val bit.val lane.isLt bit.isLt)

/-- Reifying a wire state preserves each lane, including default-array access. -/
theorem array_ofFn_lane (state : KeccakState) (lane : Fin 25) :
    (Array.ofFn state)[lane.val]! = state lane := by
  rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using lane.isLt), Array.getElem_ofFn]

/-- Twelve rounds from zero are exactly the committed semantic middle state. -/
theorem wordRounds_middle (state : KeccakState) :
    wordRounds 0 12 (by decide) state = keccakMiddle state := by
  have equal := wordRounds_array 0 12 (by decide) state
  funext lane
  have h := congrArg (fun s : Array UInt64 => s[lane.val]!) equal
  simpa only [array_ofFn_lane, keccakMiddle, Nat.zero_add] using h

/-- Joining both twelve-round segments is the complete source permutation. -/
theorem wordRounds_full (state : KeccakState) :
    wordRounds 12 12 (by decide) (wordRounds 0 12 (by decide) state) = keccakState state := by
  have equal := wordRounds_array 12 12 (by decide) (wordRounds 0 12 (by decide) state)
  rw [wordRounds_array 0 12 (by decide) state] at equal
  simp only [Nat.zero_add] at equal
  have ranges : List.range 24 = List.range 12 ++ (List.range 12).map (12 + ·) :=
    List.range_add (n := 12) (m := 12)
  have hs : Array.ofFn (wordRounds 12 12 (by decide) (wordRounds 0 12 (by decide) state)) =
      VCVio.Algorithms.Keccak.f1600 (Array.ofFn state) := by
    rw [VCVio.Algorithms.Keccak.f1600, ranges, List.foldl_append, List.foldl_map]
    exact equal
  funext lane
  have h := congrArg (fun s : Array UInt64 => s[lane.val]!) hs
  simpa only [array_ofFn_lane, keccakState] using h

end LeanVmSecurity.Instance
