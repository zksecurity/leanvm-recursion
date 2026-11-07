/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.PcsTransport
public import LeanVmSecurityTests.ProverPcs

/-! Pinned Rust conformance for production query windows and authenticated Merkle transport. -/
@[expose] public section
namespace LeanVmSecurityTests.PcsTransport
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Prover
open Prover.PcsTransport Bus

/-- Fixed four-word digest used by the unchanged Rust transcript fixture. -/
def digest (first : Nat) : Commit.Digest := Vector.ofFn fun i =>
  ((UInt64.ofNat (first + i.val / 8)) >>> (8 * (i.val % 8)).toUInt64).toUInt8

/-- A prefix that crosses a complete overwrite rate before sampling. -/
def writer : Writer :=
  (Writer.mk (Transcript.seedDigests (digest 1) (digest 5)) #[] #[]).writeAll
    (Array.ofFn fun i : Fin 7 => BF64.WordExt3.ofField (ProverPcs.value i.val))

/-- Serialize native query positions and the following independent challenge. -/
def queryBytes (depth : Nat) : ByteArray :=
  let result := sampleQueries 137 depth writer
  let next := result.2.sample.1
  let positions := (List.finRange 137).flatMap fun i =>
    (List.range 8).map fun byte => ((result.1 i).val.toUInt64 >>> (8 * byte).toUInt64).toUInt8
  ⟨positions.toArray ++ (Bus.scalarBytes next).data⟩

/-- Compare full production sampler outputs, next challenges, roots, rows and pruned hashes. -/
def check : IO Unit := do
  for depth in [1, 7, 13, 14, 16, 23, 31, 63] do
    let expected ← IO.FS.readBinFile s!"tests/fixtures/pcs/queries-{depth}.bin"
    unless queryBytes depth == expected do throw (IO.userError s!"query window mismatch at depth {depth}")
  for bits in [0, 5, 9] do
    let some (nonce, state) := grind bits (duplexState writer.state)
      | throw (IO.userError "grinding exhausted the honest nonce space")
    let sample := CompStark.Keccak.Duplex.sample rate (fun _ _ _ => ()) state 3 (by decide)
    let actual : ByteArray := ⟨((Commit.wordBytes (K.ofBits nonce) ++ List.replicate 16 0).toArray ++
      (sample.1.toList.flatMap fun w => Commit.wordBytes (Semantics.wordLane w)).toArray)⟩
    let expected ← IO.FS.readBinFile s!"tests/fixtures/pcs/grind-{bits}.bin"
    unless actual == expected do throw (IO.userError s!"grinding mismatch at difficulty {bits}")
  let rows := Array.ofFn fun i : Fin 16 =>
    let live := (List.range 3).map fun j => K.ofBits (31 * i.val + j + 1)
    merkleRow (Commit.initialLeaf 8 live) (by
      simp only [live, Commit.initialLeaf, List.length_append, List.length_replicate,
        List.length_reverse, List.length_map, List.length_range]
      exact lt_of_lt_of_le (by decide : 64 < 4294967296) USize.le_size)
  let tree ← IO.ofExcept (CompStark.Keccak.Merkle.commit rows)
  let expected ← IO.FS.readBinFile "tests/fixtures/pcs/merkle-root.bin"
  unless tree.2.root.val == expected do throw (IO.userError "production Merkle root mismatch")
  let opening ← IO.ofExcept (tree.2.open [9, 3, 9, 0, 15, 8])
  let actual := (openingRows 5 opening).foldl ByteArray.append ByteArray.empty
  let expected ← IO.FS.readBinFile "tests/fixtures/pcs/merkle-rows.bin"
  unless actual == expected do throw (IO.userError "production Merkle row transport mismatch")
  let expected ← IO.FS.readBinFile "tests/fixtures/pcs/merkle-hashes.bin"
  unless openingHashes opening == expected do throw (IO.userError "production Merkle sibling transport mismatch")
  IO.println "production query windows, duplex draws, smallest-nonce grinding and authenticated Merkle transport match Rust"

end LeanVmSecurityTests.PcsTransport
