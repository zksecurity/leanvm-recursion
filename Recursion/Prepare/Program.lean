/-
  Recursion.Prepare.Program

  The preparation of the adversary's output: an oracle program that asks for Keccak-f[1600] for
  the hashing whose price grows with the output's size.
-/

module

public import RecursionStatement.Salted.Statement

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
and one for each captured value; no step computes Keccak-f[1600].

The oracle reduction runs the preparation on the adversary's output with a continuation that runs
the tree extractor, the records writer and the records checker (`reductionFinish`).
-/
