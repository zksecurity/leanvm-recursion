/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Encoding
public import LeanVmSecurity.Prover.PcsTransport
public import LeanVmSecurity.Prover.PcsNativeRows
public import CompPoly.Fields.Binary.BF64.Packed.Ext
public import LeanVmSecurity.Prover.NttCommit

/-! Native initial commitment with lane-major witness input and production leaf framing. -/
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Prover.Commitment
open LeanVmSecurity.Field BF64 AdditiveNTT

/-- Place lane-major witness words in reversed full-width physical leaf order. -/
def initialRows (vars live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live)) : Bitsliced.Rows (2 ^ vars) :=
  Packed.tabulate _ fun index =>
    let lane := index.val % 64
    let row := index.val / 64
    if h : 64 - live ≤ lane then
      BF64.Packed.read stack ⟨(63 - lane) * 2 ^ vars + row, by
        have hr : row < 2 ^ vars := by have := index.isLt; dsimp [row]; omega
        have hc : lane < 64 := Nat.mod_lt _ (by decide)
        have hp : 0 < 2 ^ vars := Nat.two_pow_pos _
        have hb : 63 - lane < live := by omega
        nlinarith⟩
    else ⟨0⟩

/-- Every initial physical row has its exact reversed live word or its determined leading zero. -/
theorem initialRows_read (vars live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live)) (row : Fin (2 ^ vars)) (lane : Fin 64) :
    BF64.Packed.read (initialRows vars live hlive stack) (Bitsliced.wordIndex row lane) =
      if h : 64 - live ≤ lane.val then
        BF64.Packed.read stack ⟨(63 - lane.val) * 2 ^ vars + row.val, by
          have hr := row.isLt
          have hb : 63 - lane.val < live := by omega
          nlinarith⟩ else ⟨0⟩ := by
  simp only [initialRows, Packed.read_tabulate, Bitsliced.wordIndex]
  have hm : (row.val * 64 + lane.val) % 64 = lane.val := by omega
  have hd : (row.val * 64 + lane.val) / 64 = row.val := by omega
  simp only [hm, hd]

/-- Encode every complete initial leaf through one native bit-plane transform. -/
def encodeInitial {vars rate : Nat} (h : vars + rate < 64)
    (plan : Bitsliced.Plan Packed.flatBasis (vars + rate) h) (live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live))
    (hn : 8 * (2 ^ (vars + rate) * 64) < 4294967296) : Bitsliced.Rows (2 ^ (vars + rate)) :=
  Bitsliced.encode plan vars (by omega) (Packed.tileRows vars rate 64
    (initialRows vars live hlive stack)) hn

/-- Encode reversed witness columns directly into contiguous physical word rows. -/
def encodeInitialScalar {vars rate : Nat} (h : vars + rate < 64)
    (plan : Bitsliced.Plan Packed.flatBasis (vars + rate) h) (live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live))
    (hn : 8 * (2 ^ (vars + rate) * 64) < 4294967296) : Bitsliced.Rows (2 ^ (vars + rate)) :=
  let columns : BF64.Packed.Buffer (live * 2 ^ vars) :=
    ⟨stack.val, stack.property.trans (Nat.mul_comm _ _)⟩
  Packed.Scalar.forward plan vars (by omega) 64 (by decide)
    (Packed.Scalar.tileLanes vars rate live 64 (by decide) hlive columns hn) hn

/-- Direct lane tiling preserves every padded and reversed input word. -/
theorem initialRows_tile {vars rate : Nat} (live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live)) :
    Packed.tileLanes vars rate live 64 hlive
      ⟨stack.val, stack.property.trans (Nat.mul_comm _ _)⟩ =
      Packed.tileRows vars rate 64 (initialRows vars live hlive stack) := by
  apply BF64.Packed.read_ext
  intro j
  simp only [Packed.tileLanes, Packed.tileRows, Packed.read_tabulate, initialRows]
  have hp : 0 < 2 ^ vars := by positivity
  have hm : j.val % (2 ^ vars * 64) % 64 = j.val % 64 := by
    rw [Nat.mul_comm (2 ^ vars) 64, Nat.mod_mul_right_mod]
  have hd : j.val % (2 ^ vars * 64) / 64 = j.val / 64 % 2 ^ vars := by
    rw [Nat.mul_comm (2 ^ vars) 64, Nat.mod_mul_right_div_self]
  simp only [hm, hd]
  split <;> split
  · omega
  · rfl
  · rfl
  · omega

/-- Scalar initial encoding is exactly the certified physical leaf encoding. -/
@[csimp] theorem encodeInitial_code : @encodeInitial = @encodeInitialScalar := by
  funext vars rate h plan live hlive stack hn
  simp only [encodeInitialScalar, Packed.Scalar.forward_eq, Packed.Scalar.tileLanes_eq,
    initialRows_tile, encodeInitial, ← Bitsliced.encodeScalar_eq, Bitsliced.encodeScalar,
    Packed.Scalar.forward_eq]

/-- Each initial lane is the generic additive encoding of its exactly framed witness coefficients. -/
theorem encodeInitial_refines {vars rate : Nat} (h : vars + rate < 64)
    (plan : Bitsliced.Plan Packed.flatBasis (vars + rate) h) (live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live))
    (hn : 8 * (2 ^ (vars + rate) * 64) < 4294967296) (lane : Fin 64) :
    Packed.laneView (encodeInitial h plan live hlive stack hn) lane =
      computableAdditiveNTT (𝔽q := ZMod 2) Packed.flatBasis h
        (Packed.laneView (initialRows vars live hlive stack) lane) := by
  let : Fintype Word := Fintype.ofFinite Word
  rw [encodeInitial, CompStark.Pcs.bitsliced_encode_lane,
    Packed.laneView_encodeRows (F := ZMod 2) h plan.toPacked]

/-- Hash all full leaf images while retaining the complete private Merkle tree. -/
def commitInitial {vars rate : Nat} (h : vars + rate < 64)
    (plan : Bitsliced.Plan Packed.flatBasis (vars + rate) h) (live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live))
    (hn : 8 * (2 ^ (vars + rate) * 64) < 4294967296) :
    Except String CompStark.Keccak.Merkle.Subtree :=
  let encoded := encodeInitial h plan live hlive stack hn
  let rows := Array.ofFn fun row : Fin (2 ^ (vars + rate)) =>
    PcsTransport.merkleRow ((List.finRange 64).map fun lane =>
      (BF64.Packed.read encoded (Bitsliced.wordIndex row lane)).toField) (by
        simp only [List.length_map, List.length_finRange]
        exact lt_of_lt_of_le (by decide : 8 * 64 < 4294967296) USize.le_size)
  CompStark.Keccak.Merkle.commit rows

/-- Slice complete physical leaves directly from the encoded byte buffer. -/
def commitInitialPacked {vars rate : Nat} (h : vars + rate < 64)
    (plan : Bitsliced.Plan Packed.flatBasis (vars + rate) h) (live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live))
    (hn : 8 * (2 ^ (vars + rate) * 64) < 4294967296) :
    Except String CompStark.Keccak.Merkle.Subtree :=
  let encoded := encodeInitial h plan live hlive stack hn
  CompStark.Keccak.Merkle.commitGenerated (vars + rate) (fun row =>
    PcsNative.packedMerkleRow encoded (row.val * 64) 64 (by have := row.isLt; omega)
      (lt_of_lt_of_le (by decide : 8 * 64 < 4294967296) USize.le_size))

/-- Contiguous leaf slicing preserves every retained Merkle payload and digest. -/
@[csimp] theorem commitInitial_code : @commitInitial = @commitInitialPacked := by
  funext vars rate h plan live hlive stack hn
  simp only [commitInitial, commitInitialPacked, CompStark.Keccak.Merkle.commitGenerated_eq,
    PcsNative.packedMerkleRow_eq,
    Bitsliced.wordIndex]

/-- Slice complete physical leaves directly from the encoded byte buffer. -/
def commitInitialStreamed (workers : Nat) {vars rate : Nat} (h : vars + rate < 64)
    (plan : Bitsliced.Plan Packed.flatBasis (vars + rate) h) (live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live))
    (hn : 8 * (2 ^ (vars + rate) * 64) < 4294967296) :
    Except String CompStark.Keccak.Merkle.Subtree :=
  let columns : BF64.Packed.Buffer (live * 2 ^ vars) :=
    ⟨stack.val, stack.property.trans (Nat.mul_comm _ _)⟩
  let input := Packed.Scalar.tileLanes vars rate live 64 (by decide) hlive columns hn
  .ok (NttCommit.commit workers plan vars 64 (by omega) (by decide)
    (lt_of_lt_of_le (by decide : 8 * 64 < 4294967296) USize.le_size) input hn).2

/-- Contiguous leaf slicing preserves every retained Merkle payload and digest. -/
theorem commitInitialStreamed_eq (workers : Nat) : @commitInitial = @commitInitialStreamed workers := by
  funext vars rate h plan live hlive stack hn
  simp only [commitInitialStreamed, NttCommit.commit_eq]
  change commitInitial h plan live hlive stack hn =
    CompStark.Keccak.Merkle.commitGenerated (vars + rate)
      (NttCommit.row (encodeInitialScalar h plan live hlive stack hn) _)
  rw [← encodeInitial_code]
  rw [commitInitial, CompStark.Keccak.Merkle.commitGenerated_eq]
  apply congrArg CompStark.Keccak.Merkle.commit
  apply congrArg Array.ofFn
  funext i
  simp only [NttCommit.row, PcsNative.packedMerkleRow_eq, Bitsliced.wordIndex]

/-- Select the certified commitment schedule for the executing pool. -/
def commitInitialScheduled (workers : Nat) {vars rate : Nat} (h : vars + rate < 64)
    (plan : Bitsliced.Plan Packed.flatBasis (vars + rate) h) (live : Nat) (hlive : live ≤ 64)
    (stack : BF64.Packed.Buffer (2 ^ vars * live))
    (hn : 8 * (2 ^ (vars + rate) * 64) < 4294967296) :=
  if workers ≤ 1 then commitInitial h plan live hlive stack hn
  else commitInitialStreamed workers h plan live hlive stack hn

/-- Pool size changes scheduling alone. -/
theorem commitInitialScheduled_eq (workers : Nat) : @commitInitialScheduled workers = @commitInitial := by
  funext vars rate h plan live hlive stack hn
  simp only [commitInitialScheduled, ← commitInitialStreamed_eq]
  split <;> rfl

/-- Retained private initial commitment, including the exact native witness buffer. -/
structure Initial where
  /-- Message-column dimension after the six initial lane variables. -/
  vars : Nat
  /-- Initial inverse-rate exponent. -/
  rate : Nat
  /-- Number of physically present witness lanes. -/
  live : Nat
  /-- Complete committed lane-major witness, including the live-lane tail padding. -/
  stack : BF64.Packed.Buffer (2 ^ vars * live)
  /-- Complete authenticated tree, including the determined zero prefix. -/
  tree : CompStark.Keccak.Merkle.Subtree

/-- Validate the native buffer shape and build the production initial commitment. -/
def fromBytes (workers vars rate : Nat) (bytes : ByteArray) : Except String Initial := do
  let live := bytes.size / (8 * 2 ^ vars)
  if hlive : live ≤ 64 then
    if 0 < live then
      if hbytes : bytes.size = 8 * (2 ^ vars * live) then
        if hd : vars + rate < 64 then
          if hn : 8 * (2 ^ (vars + rate) * 64) < 4294967296 then
            let stack : BF64.Packed.Buffer (2 ^ vars * live) :=
              ⟨⟨2 ^ vars * live, bytes, hbytes⟩, rfl⟩
            let plan := Bitsliced.Plan.create Packed.flatBasis (vars + rate) hd
            let tree ← commitInitialScheduled workers hd plan live hlive stack hn
            return ⟨vars, rate, live, stack, tree⟩
          else throw "initial encoding exceeds the native bit-plane address range"
        else throw "initial encoding exceeds the binary-field dimension"
      else throw "initial witness buffer does not contain complete lane blocks"
    else throw "initial witness buffer must contain at least one live lane"
  else throw "initial witness buffer exceeds the sixty-four initial lanes"

/-- Validated inputs and retained commitments are independent of the worker pool. -/
theorem fromBytes_workers_eq (workers : Nat) : fromBytes workers = fromBytes 1 := by
  funext vars rate bytes
  simp only [fromBytes, commitInitialScheduled_eq]

end LeanVmSecurity.Prover.Commitment
