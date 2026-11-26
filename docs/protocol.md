# The salted leanVM

The changes this project makes to leanVM: a published salt, a seed derived from it, hashing keyed by the seed, the seed as a second public input of every proof, a node count in every statement, and a cap on the claims of a node. The [README](../README.md) gives the summary. The definitions are on the pinned fork branch of leanVM, in `LeanVM/Salted/Hash.lean`, `LeanVM/Salted/Node.lean` and `LeanVM/SecondDigest/`.

## Salt and seed

- The *salt* $\rho$ is a uniformly random 256-bit string, published once (`Salt`).
- The *seed* is $\sigma = \text{Keccak-256}(\rho \mathbin{\Vert} \text{tag} \mathbin{\Vert} \text{bytecode})$, where the tag is leanVM's version tag and the bytecode is the aggregation program's (`seedOfSalt`). Without $\rho$, this string is the input leanVM hashes into its initial value.
- The aggregation program receives $\sigma$, never $\rho$, so its bytecode does not depend on the salt.

## Keyed hashing

The *keyed hash* under a seed $s$ is $H_s(x) = \text{Keccak-256}(s \mathbin{\Vert} 0^{240} \mathbin{\Vert} x)$, with 240 zero bytes (`keyedHash`). The key and the zeros fill two blocks of 136 bytes, so the blocks of $x$ sit where they sit in $\text{Keccak-256}(x)$.

| What is hashed | How |
|---|---|
| Merkle leaves and nodes of a proof | $H_\sigma$ |
| Data-availability (DA) cells and nodes | $H_\sigma$ |
| The two lists of signature claims of a statement | $H_\sigma$ |
| A DA claim (a root, its challenge and a zero word) | $H_\sigma$ (`saltedDaClaimDigest`) |
| A statement with its node count $n$ | $\text{Keccak-256}(\sigma \mathbin{\Vert} d_1 \mathbin{\Vert} d_2 \mathbin{\Vert} d_{\mathrm{DA}} \mathbin{\Vert} \text{cells} \mathbin{\Vert} g^n)$, with $d_1, d_2$ the keyed digests of the claim lists, $d_{\mathrm{DA}}$ the DA digest, the cells those of the deferred claim, and the count written as the power $g^n$ of the field's generator (`saltedStatementDigest`) |
| A proof's transcript | starts at Keccak-f of $\sigma$, the statement's digest and $\sigma$ again, four words each (`transcriptSeed`) |
| The batching of child claims | starts at Keccak-f of $\sigma$ and the digest of leanVM's batching label (`batchingSeed`) |
| The membership challenge of a DA root $R$ | one squeeze from Keccak-f of $\sigma$, $R$ and the digest of leanDA's membership label (`membershipChallenge`) |
| Signatures | unsalted Keccak-256 |

Every string these functions hash, except the seed's own input, starts with the seed's 32 bytes.

## The seed as a second public input

A node's public input is two digests: the digest of its statement and node count under the seed in memory words 0 and 1, and the seed in memory words 2 and 3 (`nodeInputAt`).

- leanVM's verifier binds one digest to memory words 0 and 1: one challenge $r$, and one claim per memory limb at the point $(r, 0, \dots, 0)$.
- The verifier with a second public input adds, with the same $r$, one claim per limb at $(r, 1, 0, \dots, 0)$, which binds words 2 and 3 (`publicInputPhase₂`, `LeanVM/SecondDigest/Verifier.lean`).
- A valid execution for two digests is leanVM's valid execution for the first that holds the second in words 2 and 3 (`ValidExecution₂`). So an execution extracted from a node's proof holds the seed in its memory, and every node of a tree is checked under the published seed. No two seeds are compared by hash.
- This verifier has a round-by-round soundness certificate in which every group of challenges has error at most $2^{-128}$ after the proof of work before it (`LeanVmCertificate₂`, `LeanVM/SecondDigest/Certificate.lean`).

## The node relation and the guest

The *salted node relation* is leanVM's node relation with every hash and sponge taken under the seed (`SaltedNodeRelation`, `LeanVM/Salted/Node.lean`):

- every raw signature verifies, and every signature claim is a raw signature's or a child's;
- the DA digest is the keyed digest of the claim a matrix opens, or zero, or a child's;
- every child's proof is accepted by the deferring verifier with a second public input, under the seed;
- the deferred claim batches the children's claims, in leanVM's batching started at the batching's seed call;
- the node's count is one more than the sum of its children's counts, and each child's count is at least 1 and below $2^{60}$ (`NodeCountHeld`).

A count is the number of nodes of the tree below and at a node. It decreases from a node to each of its children (`NodeCountHeld.lt_of_mem`), so no node is its own descendant, and a tree whose nodes satisfy the relation has at most as many nodes as its root's count (`CountTree.length_nodes_le`). leanVM's node relation has no such quantity: a node with one child and the same claims satisfies it. The guest reads a child's count as one more than four hinted digits in base $2^{15}$, the most significant below $2^{15} - 1$, so that one plus the sum of 16 children's counts stays below $2^{64} - 1$, the order of $g$; a count is thereby fixed by its cell.

The *guest* is leanVM's aggregation program with these changes and a cap below $2^{20}$ on a node's signature claims (`saltedGuest`, `LeanVM/SaltedGuest/EndDecoder.lean`). Its correctness is proved on the fork branch (`End.saltedGuest_correct`, `LeanVM/SaltedGuest/EndCorrect.lean`, imported in [`Recursion/GuestCorrect.lean`](../Recursion/GuestCorrect.lean)).

What the salt model means for the running time and the program's length is in the [README](../README.md#why-recursion-needs-a-different-model).
