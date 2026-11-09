/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.PcsNativeRows
public import CompPoly.Fields.Binary.AdditiveNTT.Packed.Gathered
public import CompStark.Keccak.MerkleRows

/-! Parallel cache-window transforms with flat leaf-hash sinks and consumer-owned trees. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
@[expose] public section
namespace LeanVmSecurity.Prover.NttCommit
open BF64 AdditiveNTT
open CompStark.Keccak.Merkle

/-- Frame a complete row of a contiguous encoder buffer. -/
@[inline] def row (buffer : BF64.Packed.Buffer (rows * lanes)) (fits : 8 * lanes < USize.size)
    (i : Fin rows) : Row :=
  PcsNative.packedMerkleRow buffer (i.val * lanes) lanes (by have := i.isLt; nlinarith) fits

/-- Row framing commutes with extracting a cache window. -/
theorem row_extract (buffer : BF64.Packed.Buffer (2 ^ d * lanes)) (ell : Nat) (hell : ell ≤ d)
    (fits : 8 * lanes < USize.size) (b : Fin (2 ^ (d - ell))) (i : Fin (2 ^ ell)) :
    row (Packed.Window.extract buffer ell hell b) fits i =
      row buffer fits ⟨b.val * 2 ^ ell + i.val, by
        have hc := Packed.Window.window_count d ell 1 hell
        simp only [Nat.mul_one] at hc
        have := b.isLt; have := i.isLt; nlinarith⟩ := by
  have ext (a b : Row) (h : a.bytes = b.bytes) : a = b := by
    cases a
    cases b
    cases h
    rfl
  apply ext
  simp only [row, PcsNative.packedMerkleRow, Packed.Window.extract, Packed.Window.slice,
    ByteArray.extract_extract]
  have hi := i.isLt
  congr 1
  · ring
  · rw [Nat.min_eq_left (by nlinarith)]
    ring

/-- One worker result retains its temporary codeword window and one flat hash allocation. -/
structure HashedWindow (rows lanes : Nat) (fits : 8 * lanes < USize.size) where
  buffer : BF64.Packed.Buffer (rows * lanes)
  hashes : HashedRows rows (row buffer fits)

/-- Hash a completed transform window before it leaves the creating worker's cache. -/
def sink (fits : 8 * lanes < USize.size) (buffer : BF64.Packed.Buffer (rows * lanes)) :
    HashedWindow rows lanes fits := ⟨buffer, hashRows rows (row buffer fits)⟩

/-- Transform cache windows in parallel and copy the joined codeword onto the consuming thread. -/
def evaluate (workers : Nat) (plan : Bitsliced.Plan β d hd) (ell lanes : Nat) (hell : ell ≤ d)
    (hlanes : 0 < lanes) (fits : 8 * lanes < USize.size)
    (input : BF64.Packed.Buffer (2 ^ d * lanes))
    (hn : 8 * (2 ^ d * lanes) < 4294967296) :=
  Packed.Gathered.runJoined workers (fun i g => plan.get i g) ell lanes hell hlanes input hn
    (fun _ buffer => sink fits buffer)

/-- A worker's temporary codeword is exactly its window in the joined codeword. -/
theorem evaluate_buffer (workers : Nat) (plan : Bitsliced.Plan β d hd) (ell lanes : Nat) (hell : ell ≤ d)
    (hlanes : 0 < lanes) (fits : 8 * lanes < USize.size)
    (input : BF64.Packed.Buffer (2 ^ d * lanes))
    (hn : 8 * (2 ^ d * lanes) < 4294967296)
    (b : Fin (2 ^ (d - Packed.Window.nearDepth workers d ell lanes))) :
    ((evaluate workers plan ell lanes hell hlanes fits input hn).2[b.val]).buffer =
      Packed.Window.extract (evaluate workers plan ell lanes hell hlanes fits input hn).1
        (Packed.Window.nearDepth workers d ell lanes)
        (le_trans (Packed.Window.nearDepth_le ..) hell) b := by
  rw [evaluate, Packed.Gathered.runJoined_eq, Packed.Window.runJoined_eq]
  simp only [Vector.getElem_ofFn, sink]

/-- Divide a global row coordinate into its cache-window and local-row coordinates. -/
@[inline] def splitRow (d near : Nat) (hnear : near ≤ d) (width : Nat) (hwidth : width = 2 ^ near)
    (i : Fin (2 ^ d)) :
    Fin (2 ^ (d - near)) × Fin (2 ^ near) :=
  (⟨i.val / width, by
    rw [hwidth]
    have hc : 2 ^ (d - near) * 2 ^ near = 2 ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hnear]
    have hi := i.isLt
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hc]; exact hi)⟩,
   ⟨i.val % width, by rw [hwidth]; exact Nat.mod_lt _ (by positivity)⟩)

/-- Rejoining a split row recovers its complete global coordinate. -/
theorem splitRow_join (d near : Nat) (hnear : near ≤ d) (width : Nat)
    (hwidth : width = 2 ^ near) (i : Fin (2 ^ d)) :
    (splitRow d near hnear width hwidth i).1.val * 2 ^ near + (splitRow d near hnear width hwidth i).2.val = i.val := by
  subst width
  simpa only [splitRow, Nat.mul_comm] using Nat.div_add_mod i.val (2 ^ near)

/-- Retain all tree objects on the consumer while reading worker-local flat leaf hashes. -/
def commit (workers : Nat) (plan : Bitsliced.Plan β d hd) (ell lanes : Nat) (hell : ell ≤ d)
    (hlanes : 0 < lanes) (fits : 8 * lanes < USize.size)
    (input : BF64.Packed.Buffer (2 ^ d * lanes))
    (hn : 8 * (2 ^ d * lanes) < 4294967296) :
    BF64.Packed.Buffer (2 ^ d * lanes) × Subtree :=
  let result := evaluate workers plan ell lanes hell hlanes fits input hn
  let near := Packed.Window.nearDepth workers d ell lanes
  have hnear : near ≤ d := le_trans (Packed.Window.nearDepth_le ..) hell
  let width := 2 ^ near
  let digest (i : Fin (2 ^ d)) : Digest :=
    let coordinate := splitRow d near hnear width rfl i
    (result.2[coordinate.1.val]).hashes.get coordinate.2
  have agree (i : Fin (2 ^ d)) : digest i = hashRow (row result.1 fits i) := by
    dsimp only [digest]
    rw [HashedRows.get_eq]
    apply congrArg hashRow
    rw [evaluate_buffer, row_extract]
    congr 1
    apply Fin.ext
    exact splitRow_join d near hnear width rfl i
  (result.1, ⟨d, Tree.generateCachedAt (row result.1 fits) digest agree d 0 (by omega)⟩)

/-- The row sink preserves every encoded word, retained payload, and internal Merkle digest. -/
theorem commit_eq (workers : Nat) (plan : Bitsliced.Plan β d hd) (ell lanes : Nat) (hell : ell ≤ d)
    (hlanes : 0 < lanes) (fits : 8 * lanes < USize.size)
    (input : BF64.Packed.Buffer (2 ^ d * lanes))
    (hn : 8 * (2 ^ d * lanes) < 4294967296) :
    commit workers plan ell lanes hell hlanes fits input hn =
      let out := Packed.Scalar.forward plan ell hell lanes hlanes input hn
      (out, ⟨d, Tree.generate d (row out fits)⟩) := by
  dsimp only [commit]
  rw [Tree.generateCachedAt_eq, Tree.generateAt_eq]
  simp only [Nat.zero_add]
  rw [evaluate, Packed.Gathered.runJoined_eq, Packed.Window.runJoined_eq,
    Packed.Window.forwardSpec_toPacked,
    Packed.Scalar.forward_eq]

end LeanVmSecurity.Prover.NttCommit
