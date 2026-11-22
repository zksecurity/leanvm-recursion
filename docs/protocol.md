# The salted leanVM

The one change this project makes to leanVM: a published salt, the seed derived from it, the hash calls the seed keys, and the seed as a second public digest of every proof. The [README](../README.md) gives the summary; this page has the definitions.

**Why a salt.** For a fixed hash function without a key, no bound of this kind holds for every program. A program can have Keccak-256 collisions, or an accepted proof of a false statement, written into it, computed once beforehand. With a few colliding data-availability cells, for example, one data-availability root has many openings, and once the challenge is known one of them passes the membership test with a row that is not a codeword ([notes/advice.md](../notes/advice.md)). A salt drawn after the program is fixed, and entering every hash call on data the adversary chooses, turns such stored work into work for other inputs.

**The salt and the seed.** These are the definitions of `RecursionStatement/Salted/Hash.lean`.

- The *salt* $\rho$ is a uniform 256-bit string, published once.
- The *seed* is $\sigma = \text{Keccak-256}(\rho \,\|\, \text{tag} \,\|\, \text{bytecode})$, where the tag and the bytecode are leanVM's version tag and the aggregation program's bytecode, the input of leanVM's IV (`seedOfSalt`). The prover and the outer verifier compute it once per salt. The aggregation program never sees $\rho$, so its bytecode does not depend on the salt.
- The *keyed hash* under a seed $s$ is $H_s(x) = \text{Keccak-256}(s \,\|\, 0^{240} \,\|\, x)$, with 240 zero bytes (`keyedHash`). The key and the zeros fill two blocks of 136 bytes, so the blocks of $x$ sit where they sit in $\text{Keccak-256}(x)$.

**Which calls the seed keys.**

- The keyed hash computes the Merkle leaves and nodes of every proof, the data-availability (DA) cells and nodes, the two digests of a statement's lists of signature claims, and the digest of a DA claim.
- A statement's digest is $\text{Keccak-256}(\sigma \,\|\, d_1 \,\|\, d_2 \,\|\, d_{\mathrm{DA}} \,\|\, \text{cells})$, with $d_1, d_2$ the keyed digests of the claim lists, $d_{\mathrm{DA}}$ the DA digest and the cells those of the deferred claim (`saltedStatementDigest`).
- A proof's transcript starts at Keccak-f[1600] of the seed's four words, the statement digest's four words and the seed's four words again (`transcriptSeed`).
- The batching of child claims starts at Keccak-f[1600] of the seed and the digest of leanVM's batching label (`batchingSeed`).
- The membership challenge of a DA root $R$ is squeezed once from Keccak-f[1600] of the seed, $R$ and the digest of leanDA's membership label (`membershipChallenge`).
- Signature verification inside the aggregation program uses the unsalted Keccak-256.

Every string these functions hash, except the seed's own input, starts with the seed's 32 bytes.

**The seed as a second public digest.** A node's public input is two digests: its statement's digest under the seed in memory words 0 and 1, and the seed itself in memory words 2 and 3 (`nodeInputAt`). leanVM's verifier binds one public digest to two memory words with one challenge $r$ and one claim per limb at the point $(r, 0, \dots, 0)$. The verifier of `RecursionStatement/SecondDigest/` adds, with the same challenge, a second claim per limb at $(r, 1, 0, \dots, 0)$, which binds words 2 and 3 to the seed (`publicInputPhase₂`). So an execution extracted from a node's proof holds the seed in its memory, and every node of the tree runs under the published seed by the validity of its own extracted execution, with no hash comparison between two seeds. That verifier has its own doom certificate, with every group's error at most $2^{-128}$ after the proof of work (`secondDigestCertificate`).

**What the salt model means, and what it does not mean.**

- The budget in the bound counts all work done by anyone since the salt was published. Work done before that is the program's description, counted by its bit length.
- The guarantee is over the draw of the salt. It cannot be checked for the salt that is deployed.
- A program built for the deployed salt, after its publication, is not ruled out. It is charged for: its construction is work after the salt, and it counts in the budget.
- The salt has to be generated so that nobody could know it or steer it before it is published. If an adversary can choose among $n$ candidate salts, every bound is multiplied by $n$. If it can choose the salt, the theorem says nothing.
