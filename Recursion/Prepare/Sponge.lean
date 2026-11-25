/-
  Recursion.Prepare.Sponge

  Keccak-256 by blocks with the permutation a parameter: the blocks of a byte string, a block's
  XOR into the state with the block read from an array, and the preparation's hashing, compiled.
-/

module

public import Recursion.ErasureTree.Digest
public import Recursion.ErasureTree.Normalize
public import RecursionStatement.Salted.Statement
public import Statement.Fast.Keccak

/-!
# The sponge by blocks

* `laneAt bytes i`: the little-endian word of bytes `8i` to `8i + 7` of an array, missing bytes
  `0`, written out byte by byte; it is leanVM's `leLaneArray` (`laneAt_eq`);
* `xorBlockArr`: a block's `17` lanes XORed into the rate, the block's bytes read from an array; it
  is `xorBlock` (`xorBlockArr_eq`).
* `toBlocks data`: whole blocks of `136` bytes while more than `135` remain, then the padded last
  block; absorbing `data` is absorbing its blocks (`absorbBytes_eq_blocks`).
* `spongeWith f st blocks`: the blocks absorbed into `st`, each XORed into the state and permuted
  by `f`; at Keccak-f[1600] it is `absorbBytes` on the blocks of a byte string.
* `keyBlocks seed`: the keyed hash's two key blocks; the key's state is the sponge on them from the
  zero state (`keyState_eq_sponge`).
* `listedInputs L`: the listed inputs of the lengths the inversions read.
* `claimJobs s`: the bytes of a statement's two claim lists.
* `rootBlocks seed s n acc`: the blocks of the preimage under the seed of the statement with the
  node count `n`, the claim lists' digests read off the hashing's accumulator.
* `preparedOf n st acc root`: the prepared output from the normalized output, the key's state, the
  hashing's accumulator and the root statement's final state.
-/

namespace Recursion.Prepare

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Fast.Keccak
open Recursion.TreeProgram Recursion.ErasureTree Recursion.Salted

public section

/-! ## A block's XOR, the bytes read from an array -/

/-- **The little-endian word of bytes `8i` to `8i + 7`** of an array, missing bytes `0`, byte by
byte. -/
@[expose] def laneAt (bytes : Array UInt8) (i : ℕ) : UInt64 :=
  let b := 8 * i
  0 ||| (bytes.getD b 0).toUInt64 <<< (0 : ℕ).toUInt64 |||
    (bytes.getD (b + 1) 0).toUInt64 <<< (8 : ℕ).toUInt64 |||
    (bytes.getD (b + 2) 0).toUInt64 <<< (16 : ℕ).toUInt64 |||
    (bytes.getD (b + 3) 0).toUInt64 <<< (24 : ℕ).toUInt64 |||
    (bytes.getD (b + 4) 0).toUInt64 <<< (32 : ℕ).toUInt64 |||
    (bytes.getD (b + 5) 0).toUInt64 <<< (40 : ℕ).toUInt64 |||
    (bytes.getD (b + 6) 0).toUInt64 <<< (48 : ℕ).toUInt64 |||
    (bytes.getD (b + 7) 0).toUInt64 <<< (56 : ℕ).toUInt64

theorem laneAt_eq (bytes : Array UInt8) (i : ℕ) : laneAt bytes i = leLaneArray bytes i := by
  simp only [laneAt, leLaneArray, List.range, List.range.loop, List.foldl_cons, List.foldl_nil,
    Nat.add_zero, Nat.mul_zero, Nat.mul_one]

/-- **A block XORed into the rate**, the block's bytes read from an array. -/
@[expose] def xorBlockArr (state : KeccakState) (block : List UInt8) : KeccakState :=
  let bytes := block.toArray
  Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane state i ^^^ laneAt bytes i else Keccak.lane state i

theorem xorBlockArr_eq (state : KeccakState) (block : List UInt8) :
    xorBlockArr state block = xorBlock state block := by
  simp only [xorBlockArr, xorBlock, leLane_eq_leLaneArray, laneAt_eq]

/-! ## The blocks of a byte string -/

/-- **The blocks of a byte string**: a whole block of `136` bytes while more than `135` remain,
then the padded last block. -/
@[expose] def toBlocks (data : List UInt8) : List (List UInt8) :=
  if _h : lengthLe 135 data then [padBlock data] else data.take 136 :: toBlocks (data.drop 136)
termination_by data.length
decreasing_by simp_all; omega

/-- **The sponge** with the permutation `f`: the blocks absorbed into `st`, each XORed into the
state and permuted. -/
@[expose] def spongeWith (f : KeccakState → KeccakState) (st : KeccakState)
    (blocks : List (List UInt8)) : KeccakState :=
  blocks.foldl (fun s b ↦ f (xorBlockArr s b)) st

/-- **The digest of a state**: its first four lanes. -/
@[expose] def stateDigest (st : KeccakState) : Digest :=
  #v[Keccak.lane st 0, Keccak.lane st 1, Keccak.lane st 2, Keccak.lane st 3]

theorem absorbBytes_eq_blocks : ∀ (st : KeccakState) (data : List UInt8),
    absorbBytes st data = spongeWith keccakF1600 st (toBlocks data) := by
  intro st data
  induction h : data.length using Nat.strong_induction_on generalizing st data with
  | _ n ih =>
    rw [absorbBytes, toBlocks]
    split
    · simp only [spongeWith, List.foldl_cons, List.foldl_nil, xorBlockArr_eq]
    · rw [ih (data.drop 136).length (by simp_all; omega) _ _ rfl]
      simp only [spongeWith, List.foldl_cons, xorBlockArr_eq]

/-- **A keyed digest is the sponge's digest** on the input's blocks from the key's state. -/
theorem keyedDigest_eq_sponge (st : KeccakState) (x : Bytes) :
    keyedDigest st x = stateDigest (spongeWith keccakF1600 st (toBlocks x)) := by
  rw [keyedDigest, absorbBytes_eq_blocks]
  rfl

/-- **Keccak-256 by blocks is the sponge's digest** on the blocks from the zero state. -/
theorem keccakBytes_eq_sponge (data : List UInt8) :
    keccakBytes data = stateDigest (spongeWith keccakF1600 (Vector.replicate 25 0) (toBlocks data)) := by
  rw [keccakBytes, absorbBytes_eq_blocks]
  rfl

/-! ## The key's state -/

/-- **The keyed hash's key blocks** under `seed`: the seed's `32` bytes and `104` zeros, then `136`
zeros. -/
@[expose] def keyBlocks (seed : Digest) : List (List UInt8) :=
  [digestBytes seed ++ List.replicate 104 0, List.replicate 136 0]

theorem keyState_eq_sponge (seed : Digest) :
    keyState seed = spongeWith keccakF1600 (Vector.replicate 25 0) (keyBlocks seed) := by
  simp only [keyState, spongeWith, keyBlocks, List.foldl_cons, List.foldl_nil, xorBlockArr_eq]

/-! ## The preparation's hashing -/

/-- **The listed inputs the inversions read**: of at most `512` bytes and of a length the inversions
read. -/
@[expose] def listedInputs : List Bytes → List Bytes
  | [] => []
  | x :: L => if lengthLe 512 x && readLength x.length then x :: listedInputs L else listedInputs L

/-- **A statement's claim lists' bytes**: the leanXMSS list's, then the leanSPHINCS list's. -/
@[expose] def claimJobs (s : NodeStatement) : List Bytes :=
  [xmssListBytes s.claims.xmss, sphincsListBytes s.claims.sphincs]

/-- **The hashing's inputs** for a statement and a list: the listed inputs the inversions read,
then the statement's claim lists. -/
@[expose] def hashJobs (s : NodeStatement) (L : List Bytes) : List Bytes :=
  listedInputs L ++ claimJobs s

/-- **The digest of the accumulator's first entry**, the zero digest on none. -/
@[expose] def headDigest : List (Bytes × Digest) → Digest
  | [] => #v[0, 0, 0, 0]
  | p :: _ => p.2

/-- **The blocks of the preimage under the seed of the statement with the node count `n`**, the
digests of the claim lists read off the hashing's accumulator, in which the leanSPHINCS list's entry
is first and the leanXMSS list's second. -/
@[expose] def rootBlocks (seed : Digest) (s : NodeStatement) (n : ℕ) (acc : List (Bytes × Digest)) :
    List (List UInt8) :=
  toBlocks (digestBytes seed ++ digestBytes (headDigest acc.tail) ++ digestBytes (headDigest acc) ++
    digestBytes s.claims.daDigest ++ deferredBytes s.deferredClaim ++ countBytes n)

/-! ## The preparation's plain parts -/

/-- **A normalized output**: the root statement, the root proof, the list and the root statement's
node count. -/
abbrev NormOutput : Type := NodeStatement × Proof × List Bytes × ℕ

/-- **The normalized output**: the root statement, the root proof, the list and the root
statement's node count. -/
@[expose] def normOf (r : RawOutput) : NormOutput :=
  (normStatement r.statement, normProof r.proof, normList r.list, r.nodeCount)

/-- **The hashing's inputs** of a normalized output. -/
@[expose] def jobsOf (n : NormOutput) : List Bytes := hashJobs n.1 n.2.2.1

/-- **The blocks of the root statement's preimage** of a normalized output. -/
@[expose] def rootBlocksOf (seed : Digest) (n : NormOutput) (acc : List (Bytes × Digest)) :
    List (List UInt8) :=
  rootBlocks seed n.1 n.2.2.2 acc

/-- A list reversed onto another. -/
@[expose] def revOnto : List (Bytes × Digest) → List (Bytes × Digest) → List (Bytes × Digest)
  | [], r => r
  | p :: l, r => revOnto l (p :: r)

/-- **The listed inputs' entries** of the hashing's accumulator: its entries past the claim lists',
in the order of the list. -/
@[expose] def listedOf : List (Bytes × Digest) → List (Bytes × Digest)
  | _ :: _ :: rest => revOnto rest []
  | _ => []

/-- **The prepared output** from the normalized output, the key's state, the hashing's accumulator
and the root statement's final state. -/
@[expose] def preparedOf (n : NormOutput) (st : KeccakState)
    (acc : List (Bytes × Digest)) (rootSt : KeccakState) : PreparedOutput :=
  (n.1, n.2.2.2, n.2.1, st, listedOf acc, stateDigest rootSt)

/-- The preparation's compiled parts, together. -/
@[expose] def prepParts (st : KeccakState) (b : List UInt8) (r : RawOutput) (seed : Digest)
    (n : NormOutput) (acc : List (Bytes × Digest)) :
    KeccakState × List (List UInt8) × Digest × List (List UInt8) ×
      NormOutput × List Bytes × List (List UInt8) × PreparedOutput :=
  (xorBlockArr st b, toBlocks b, stateDigest st, keyBlocks seed, normOf r, jobsOf n,
    rootBlocksOf seed n acc, preparedOf n st acc st)

cost_compile xorBlockArrC := xorBlockArr
cost_compile toBlocksC measure fun data ↦ data.length := toBlocks
cost_compile stateDigestC := stateDigest
cost_compile keyBlocksC := keyBlocks
cost_compile normOfC := normOf
cost_compile listedInputsC measure fun l ↦ l.length := listedInputs
cost_compile jobsOfC := jobsOf
cost_compile rootBlocksOfC := rootBlocksOf
cost_compile revOntoC measure fun l _ ↦ l.length := revOnto
cost_compile listedOfC := listedOf
cost_compile preparedOfC := preparedOf
cost_compile prepPartsC := prepParts

end

end Recursion.Prepare
