/-
  Recursion.Prepare.Program

  The preparation of the adversary's output: an oracle program that asks for Keccak-f[1600] for
  the hashing whose price grows with the output's size.
-/

module

public import Recursion.Prepare.Loop
public import Recursion.ErasureTree.ShiftFixed

/-!
# The preparation

The tree extractor reads the adversary's output through what is computed once for the tree: the
root statement and proof normalized, the key's state under the seed, the listed inputs of the
lengths a Merkle inversion reads (`64`, `384` and `512` bytes) with their keyed digests, and the
root statement's digest under the seed (`PreparedOutput`, `preparedOutput`,
`RecursionStatement/Salted/Statement.lean`). The hashing in it is Keccak-256 of a number of blocks
that grows with the output's size. The preparation computes it with calls for the permutation, in
the protocol of oracle programs (`OracleProgram`): a block is XORed into the state on the machine,
and the permuted state is the permutation's answer to a forward query.

**The sponge** (`blocksLoop`): on a continuation `k`, a state and a list of blocks, it XORs the first
block into the state and asks for the permutation at the result, with a continuation that captures
`k` and the remaining blocks; on no block it applies `k` to the state. Keccak-256 of a byte string
from a state is the sponge on its blocks (`toBlocks`: whole blocks of `136` bytes, then the padded
last block), the digest the state's first four lanes.

**The hashing of a list** (`hashAll`): on a continuation, a state and a list of byte strings, the
sponge on each from the state, the digests collected; then the continuation on the list of
digests.

**The preparation's run** on the seed and the adversary's raw output: the output normalized; the
key's two blocks from the zero state (the key's state); from the key's state the two claim lists of
the root statement and every listed input of a length the inversions read; from the zero state the
root statement's preimage, which holds the claim lists' digests; then the continuation on the
prepared output. Every round costs a block's XOR and the loop's bookkeeping, and every call one step
for each captured value and the call's price; no step computes Keccak-f[1600]. Its price is its
steps besides the calls' charges (`preparationPrice`) and the number of its calls, one a block
hashed (`preparationCalls`).

The oracle reduction runs the preparation on the adversary's output with a continuation that runs
the tree extractor, the records writer and the records checker (`reductionFinish`).
-/

namespace Recursion.Prepare

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open Recursion.TreeProgram Recursion.ErasureTree Recursion.Salted Common

public section

/-! ## The layout -/

/-- The index of the sponge's loop; its resumption, the hashing, its resumption and the
preparation's three continuations follow. -/
@[expose] def loopIdx : ℕ := 1300

/-- The sponge's resumption. -/
@[expose] def blocksResumeIdx : ℕ := 1301

/-- The hashing of a list. -/
@[expose] def hashIdx : ℕ := 1302

/-- The hashing's resumption. -/
@[expose] def hashResumeIdx : ℕ := 1303

/-- The continuation after the key's state. -/
@[expose] def afterKeyIdx : ℕ := 1304

/-- The continuation after the hashing of the list and the claim lists. -/
@[expose] def afterHashIdx : ℕ := 1305

/-- The continuation after the root statement's digest. -/
@[expose] def afterRootIdx : ℕ := 1306

/-- The zero state's encoding. -/
@[expose] def zeroStateEnc : MachineValue := encodeValue (Vector.replicate 25 0 : KeccakState)

/-- The empty accumulator's encoding. -/
@[expose] def nilAccEnc : MachineValue := encodeValue ([] : List (Bytes × Digest))

/-! ## The bodies, their indices raised by `o` -/

/-- **The preparation's start**, on a continuation (position `0`), the seed (`1`) and the raw
output (`2`): the output normalized, then the sponge's loop on the key's blocks from the zero state,
its continuation `afterKey` over the continuation, the seed and the normalized output. -/
@[expose] def startBody (o : ℕ) : Term :=
  .letIn (.call (normOfC.costIdx + o) [.position 2])
    (.call (loopIdx + o) [.closure (afterKeyIdx + o) [.position 1, .position 2, .position 0],
      .literal zeroStateEnc, .call (keyBlocksC.costIdx + o) [.position 2]])

/-- **After the key's state**, on the continuation, the seed, the normalized output and the key's
state: the hashing of the listed inputs and the claim lists from the key's state, its continuation
`afterHash` over the four. -/
@[expose] def afterKeyBody (o : ℕ) : Term :=
  .call (hashIdx + o) [.closure (afterHashIdx + o) [.position 0, .position 1, .position 2,
      .position 3],
    .position 3, .call (jobsOfC.costIdx + o) [.position 2], .literal nilAccEnc]

/-- **After the hashing**, on the continuation, the seed, the normalized output, the key's state and
the accumulator: the sponge's loop on the root statement's blocks from the zero state, its
continuation `afterRoot` over the continuation, the normalized output, the key's state and the
accumulator. -/
@[expose] def afterHashBody (o : ℕ) : Term :=
  .call (loopIdx + o) [.closure (afterRootIdx + o) [.position 0, .position 2, .position 3,
      .position 4],
    .literal zeroStateEnc, .call (rootBlocksOfC.costIdx + o) [.position 1, .position 2, .position 4]]

/-- **After the root statement's digest**, on the continuation, the normalized output, the key's
state, the accumulator and the root statement's final state: the continuation on the prepared
output. -/
@[expose] def afterRootBody (o : ℕ) : Term :=
  .applyClosure (.position 0) [.call (preparedOfC.costIdx + o)
    [.position 1, .position 2, .position 3, .position 4]]

/-- **The preparation's bodies**: the start at `0`, the compiled parts, then the loops and the
continuations. -/
@[expose] def preparationBodies : List (ℕ × Term) :=
  [(0, startBody 0)] ++ prepPartsC.costDeps ++
    [(loopIdx, blocksLoopBody (xorBlockArrC.costIdx + 0) (blocksResumeIdx + 0)),
     (blocksResumeIdx, blocksResumeBody (loopIdx + 0)),
     (hashIdx, hashAllBody (loopIdx + 0) (toBlocksC.costIdx + 0) (hashResumeIdx + 0)),
     (hashResumeIdx, hashResumeBody (hashIdx + 0) (stateDigestC.costIdx + 0)),
     (afterKeyIdx, afterKeyBody 0), (afterHashIdx, afterHashBody 0), (afterRootIdx, afterRootBody 0)]

/-- **The preparation's program.** Function `0` is the preparation on a continuation, the seed and
the raw output. -/
@[expose] def preparationProgram : MachineProgram := MachineProgram.ofList preparationBodies

theorem preparationBodies_nodup : (preparationBodies.map (·.1)).Nodup := by
  decide +kernel

theorem preparation_includes : Includes preparationProgram preparationBodies :=
  includes_ofList _ preparationBodies_nodup

theorem preparation_includesParts : Includes preparationProgram prepPartsC.costDeps :=
  preparation_includes.mono fun _ hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)

/-! ## The preparation's value -/

/-- **The prepared output under the permutation `f`**: the raw output normalized; the key's state,
the sponge on the key's blocks from the zero state; the hashing's accumulator of the listed inputs
and the claim lists from the key's state; the sponge on the root statement's blocks from the zero
state. -/
@[expose] def preparedWith (f : KeccakState → KeccakState) (seed : Digest) (r : RawOutput) :
    PreparedOutput :=
  let n := normOf r
  let st := spongeWith f (Vector.replicate 25 0) (keyBlocks seed)
  let acc := hashAcc f st (jobsOf n) []
  preparedOf n st acc (spongeWith f (Vector.replicate 25 0) (rootBlocksOf seed n acc))

/-- **The preparation's price** on a raw output, besides the continuation and the calls' charges:
the normalization, the key's blocks, the hashing's inputs and their hashing, the root statement's
blocks and their sponge, the prepared output, and the bodies' own steps. -/
@[expose] def preparationPrice (r : RawOutput) : ℕ :=
  let n := normOf r
  250 * sz r + 6000 + 2 * (blockStepPrice + 2) +
    (41 * sz n.2.2.1 + 3201 * (n.1.claims.xmss.length + n.1.claims.sphincs.length) + 50) +
    ((jobsOf n).map jobStepPrice).sum +
    (2120 * n.1.deferredClaim.cells.length +
      (24 * n.1.deferredClaim.cells.length + 168) / 136 * 6818 + limbCount n.2.2.2 + 33500) +
    ((24 * n.1.deferredClaim.cells.length + 168) / 136 + 1) * (blockStepPrice + 2) +
    (11 * (jobsOf n).length + 80) + 200

/-- **The preparation's calls** on a raw output: one a block hashed, the key's two blocks, the
blocks of the hashing's inputs (`jobCalls`) and at most `⌊(24·cells + 168)/136⌋ + 1` blocks of the
root statement's preimage with its node count, `cells` its deferred cells. -/
@[expose] def preparationCalls (r : RawOutput) : ℕ :=
  let n := normOf r
  2 + ((jobsOf n).map jobCalls).sum + ((24 * n.1.deferredClaim.cells.length + 168) / 136 + 1)

end

end Recursion.Prepare
