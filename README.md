# leanVM recursion

[leanVM](https://github.com/leanEthereum/leanVM) is a minimal hash-based zkVM for post-quantum Ethereum signature aggregation: leaf proofs attest to batches of signatures, and recursive proofs verify child proofs so a single root proof certifies an entire tree. leanVM's own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal) proves knowledge soundness for a *single* proof when Keccak-f is modeled as a random permutation.

This repository formalizes the step from one proof to an arbitrary tree in Lean 4, with **Keccak-f as the concrete function** rather than a random oracle. It targets leanVM with two small protocol changes: a published **salt** that keys all hashing, and a **node count** in every statement bounding the size of the tree below it. For a paper-style summary, see [docs/report.pdf](docs/report.pdf).

## The theorem

From [`Recursion/AggregationSoundness.lean`](Recursion/AggregationSoundness.lean):

```lean
/-- Keccak-f is at most twice as easy as the average permutation in `game`, up to `2^-200`,
for programs of the same running time and length of at most `2^64` bits, at `c` steps a call. -/
def KeccakAsHardAsRandom (c : ℕ) (game : Game) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakF time bits ≤ 2 * 𝔼[f | game.advantage c f time bits] + 2⁻¹ ^ 200

/-- The same for a game over a pair of permutations, in which Keccak-f's two halves are compared
with the average pair. -/
def KeccakHalvesAsHardAsRandom (c : ℕ) (game : PairGame) : Prop :=
  ∀ time bits : ℕ, bits ≤ 2 ^ 64 →
    game.advantage c keccakHalves time bits ≤ 2 * 𝔼[T | game.advantage c T time bits] + 2⁻¹ ^ 200

theorem aggregationSoundness (c : ℕ) (hc : 32 ≤ c)
    (hCollision : KeccakAsHardAsRandom c collisionGame)
    (hProof : KeccakHalvesAsHardAsRandom c proofGame)
    (hBatching : KeccakAsHardAsRandom c batchingGame)
    (hMembership : KeccakAsHardAsRandom c membershipGame)
    (A : OracleProgram) (time proofs size : ℕ)
    (hWork : (time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size ≤ 2 ^ 88)
    (hBits : A.bits ≤ 2 ^ 63) :
    Pr[salt | ∃ output ∈ A.output c keccakF salt time,
        RootAccepted salt output ∧ Aware salt output ∧
        output.nodeCount ≤ proofs ∧ output.size ≤ size ∧
        ¬ WitnessesExtracted salt output] ≤
      ((time + 2 ^ 51 * proofs + 2 ^ 12 * size) / c + 2 ^ 25 * proofs + 2 * size) * 2⁻¹ ^ 125
```

In plain English: fix a program `A` before the 256-bit salt is drawn. After seeing the salt, `A` runs for at most `time` steps (paying `c` steps per Keccak-f call) and outputs a root statement with its node count, a root proof, a data-availability (DA) root, and a list of hash inputs. Under four explicit assumptions on Keccak-f, the probability over the salt that the root verifies (`RootAccepted`), the list covers what the tree's proofs hash (`Aware`), and our fixed extractor still fails to recover a verifying signature for every root claim or valid data for the DA root (`¬ WitnessesExtracted`) is at most the bound above.

Key pieces of the statement:

- **Adversary (`A`, `time`, `c`, `hBits`):** Any deterministic program on leanVM's cost machine of at most $2^{63}$ bits (which covers randomized adversaries up to the bit bound by averaging, and PRG-seeded randomness unconditionally), allowed to query `keccakF` forward or backward at `c` steps per call. The `2^63` cap leaves room for the reduction to stay under the `2^64` cap in the Keccak hypotheses.
- **No depth loss:** The bound depends linearly on the root's declared `proofs` count and `size`, not on tree depth — a single straight-line extractor recovers the whole tree without rewinding `A`.
- **Exact bound & range hypothesis:** `hWork` just keeps the headline formula to one line; [`aggregationSoundnessExact`](Recursion/AggregationSoundness.lean) gives every term explicitly (bad-challenge error, birthday, and stored-data terms) for any `c ≥ 1`.

Evaluated at `c = 2^12` for an adversary affording $2^{60}$ Keccak calls (`time = 2^12 * 2^60`), proved directly from the exact bound ([`aggregationFigures`](Recursion/AggregationSoundness.lean)):

| Proofs in tree | Signatures (approx.) | Output size | Soundness error |
|---|---|---|---|
| ≤ 40 | 30,000 | ≤ $2^{45}$ | ≤ $2^{-65}$ |
| ≤ 1,300 | 900,000 | ≤ $2^{50}$ | ≤ $2^{-65}$ |

## Why recursion needs a different model

Standard hash-based SNARK soundness proofs live in the random-oracle model (ROM): the extractor simply reads the Merkle trees out of the prover's query log. Recursion breaks that setup. Every internal node proves *"the verifier accepted a child proof"*, where the verifier is a concrete leanVM program that **computes** Keccak rather than calling an oracle — so there is no query log.

Moving to concrete Keccak forces three design choices:

1. **A prover-supplied hash list (`Aware`).** Without an oracle log, the adversary outputs a list of hash preimages alongside its root proof, and the extractor reads only that list, the proofs, and concrete Keccak. [Below](#awareness) explains what this assumes about provers.
2. **A published salt.** Against a fixed, unkeyed hash function, no soundness theorem can hold for all bounded-time programs — a program can hardcode a precomputed collision or false proof. We derive a seed $\sigma = \text{Keccak-256}(\text{salt} \mathbin{\Vert} \text{tag} \mathbin{\Vert} \text{bytecode})$ from a fresh 256-bit salt published *after* `A` is fixed. The seed prefixes every adversary-chosen hash input (Merkle leaves/nodes, DA cells, statement digests), starts every Fiat–Shamir transcript, and enters every proof as a **second public input** so every recursive node is bound to the same seed. Pre-salt work can only enter via `A.bits` (charged in the stored-data term of the exact bound); post-salt work counts toward `time`. See [docs/protocol.md](docs/protocol.md) for the exact wire format.
3. **A node count per statement.** In upstream leanVM, nothing decreases from parent to child, so a proof that verifies itself would satisfy the node relation without any leaf signatures. We include `nodeCount` in every statement digest (as $g^{\text{nodeCount}}$) and have the guest enforce `nodeCount = 1 + ∑ child.nodeCount` with each child count positive. Counts strictly decrease down every path, ruling out cycles and letting the outer verifier read the maximum tree size off the root.

## The assumptions on Keccak

Since Keccak-f is a concrete function, soundness requires assuming something about it. Rather than assuming the entire recursive protocol is secure, we reduce soundness to **four narrow, non-recursive games** about salted hashing.

For each game, we **prove** a concrete upper bound when Keccak-f is replaced by a uniformly random permutation (even for adversaries holding arbitrary advice computed from the entire permutation before the salt is drawn). What we **assume** is only the comparison: that Keccak-f is at most twice as easy to beat as the average random permutation (plus $2^{-200}$ slack), for programs of the same running time and length up to $2^{64}$ bits. On both sides, the supremum over programs is taken *knowing* the permutation, so the ideal side also gets arbitrary permutation-specific advice.

Exact definitions live in [`RecursionStatement/Salted/Comparison.lean`](RecursionStatement/Salted/Comparison.lean), [`RecursionStatement/Salted/Halves.lean`](RecursionStatement/Salted/Halves.lean), and [`RecursionStatement/Salted/Games.lean`](RecursionStatement/Salted/Games.lean).

### The four games

A challenge is *bad* if it lets a false claim pass a check. Every bad-challenge share in the table below is a proved theorem (from leanVM's round-by-round soundness analysis for WHIR/sumchecks/PoW, leanVM's batching proof, and leanDA's Reed–Solomon bound), not an assumption.

| Game | What the player outputs to win | Proved bad-challenge share | Definition |
|---|---|---|---|
| **Collision** (`collisionGame`) | Two distinct salted inputs (leaves, nodes, statements, DA claims/roots) with the same digest, or one with the all-zero digest. | — | [`Comparison.lean`](RecursionStatement/Salted/Comparison.lean), [`Games.lean`](RecursionStatement/Salted/Games.lean) |
| **Proof challenges** (`proofGame`) | A collision-free hash list and statements/proofs where the verifier accepts through the list, yet either a non-opening challenge group rescues a doomed history or an unsupported codeword passes queries on a completely listed level. | $2^{-128}$ | [`Halves.lean`](RecursionStatement/Salted/Halves.lean), [`SplitSalted.lean`](RecursionStatement/SplitSalted.lean) |
| **Batching** (`batchingGame`) | Up to 16 child claims and batching sumcheck hints where the linear-combination challenge or a sumcheck round lets a false child claim survive. | $17 \cdot 2^{-191}$ | [`Comparison.lean`](RecursionStatement/Salted/Comparison.lean), [`Games.lean`](RecursionStatement/Salted/Games.lean) |
| **Membership** (`membershipGame`) | A DA root and matrix that opens the derived challenge $(R, z)$ even though some row is not a Reed–Solomon codeword. | $\le (2^{14} - 1) \cdot 2^{-192}$ | [`Comparison.lean`](RecursionStatement/Salted/Comparison.lean), [`Games.lean`](RecursionStatement/Salted/Games.lean) |

**Falsifiability.** The collision, batching, and membership games have efficiently checkable winning conditions, so each is directly falsifiable: any program (within the $2^{64}$-bit cap) that wins more often than twice the proved random-permutation bound plus $2^{-200}$ refutes it. The proof-challenge game is correlation intractability for leanVM's round-by-round bad-challenge relation. As stated, it existentially quantifies over sub-readings of the committed words to keep the game decoupled from the extractor. The proof only needs a small explicit family of readings determined by the extractor's backward pass, and doom is decidable via Reed–Solomon list decoding; restricting the game to those explicit readings would make it polynomial-time checkable (falsifiable in principle), though not concretely cheap to run since leanVM's list decoder is proved at up to about $2^{82}$ steps.

### Why the cap, slack, and call price `c` are there

- **Program length cap (`bits ≤ 2^64`).** On leanVM's cost machine, loading or indexing a literal array costs 1 step regardless of size. Without a length cap, an enormous program could embed lookup tables that compute Keccak-f in far fewer steps than `c`. Capping programs at $2^{64}$ bits (~2 exabytes) keeps such tables bounded while leaving the cap far above any physical program.
- **Factor 2 and $2^{-200}$ slack.** The factor 2 allows concrete Keccak-f to be slightly luckier than average. The $2^{-200}$ slack handles tiny running times where a program can only output the empty list and wins `collisionGame` solely if the salt's own string hashes to zero — a rare count whose variance across permutations exceeds a factor of 2.
- **The call price `c`.** Nothing stops a program attacking `keccakF` from computing Keccak-f directly in ordinary machine steps instead of calling the oracle. Read as a statement about all computations, instantiating the theorem at price `c` therefore assumes that no $\le 2^{64}$-bit program computes Keccak-f on the cost machine in fewer than `c` steps. No lower bound on that cost is proved: our table-free [`keccakFProgram`](Recursion/KeccakPrice/Price.lean) takes 13,196 steps, and a program with tables can take fewer, so `c = 2^12` is a concrete modeling parameter rather than a proved lower bound.

### Diagonalization and self-reference

The proof-challenge game is the one place where Keccak-f appears **both** in Fiat–Shamir hashing and **inside** the proved statement: leanVM proves Keccak-f evaluations in-circuit by splitting the 24 rounds into two 12-round halves $(U, V)$ and committing to the midpoint, so the bad-challenge predicate (`doom`) evaluates both halves.

If the ideal side of the hypothesis randomized only the outer hash while leaving fixed `keccakF` inside `doom`, the ideal world would have two unrelated functions where the real protocol has one — silently assuming away self-reference. Instead, `KeccakHalvesAsHardAsRandom` defines the proof-challenge game over a **pair of permutations** $T = (U, V)$:
- outer hashing and Fiat–Shamir challenges use $V \circ U$;
- the in-circuit `doom` predicate uses the **same** $(U, V)$;
- programs may query $V \circ U$ at `c` steps, and $U$ or $V$ individually at $\lfloor(c+1)/2\rfloor$ steps (matching an honest prover that commits to the 12-round midpoint).

This cleanly separates what is **proved** from what is **assumed**:

- **What is proved:** Sharing $(U, V)$ between the in-circuit verifier and Fiat–Shamir creates **no diagonalization advantage** against a uniformly random pair $(U, V)$, even with arbitrary stored advice ([`SaltedSplitStoredBound`](RecursionStatement/SplitSalted.lean), pinned in [`Recursion/IdealTheorems.lean`](Recursion/IdealTheorems.lean)). That proof rests on two concrete structural facts proved about leanVM's verifier:
  1. Every commitment's root is absorbed into the sponge before any subsequent challenge ([`saltedVerifier_root_absorbed_before_challenge`](Recursion/RootGuard.lean)), and `doom` reads $(U, V)$ only at states fixed by data committed before the challenge ([`segmentDoomReadsKeys₂`](Recursion/Theorems.lean)). This is why `[KRS25]`'s uncommitted-computation attack ([KRS25](https://eprint.iacr.org/2025/118)) does not apply: an execution computing its own challenge would have to commit to a hash cycle.
  2. The aggregation guest program is fixed and bound into the initial seed $\sigma$, which rules out `[Fen26]`'s adversary-generated statement attack ([Fen26](https://eprint.iacr.org/2026/1838)).
- **What is assumed:** Only that Keccak-f's actual 12+12 rounds do not exhibit a concrete algebraic correlation between their in-circuit evaluations and duplex outputs that two independent random permutations lack (a generic assumption that cannot follow from collision resistance alone, cf. [BBHMR19](https://eprint.iacr.org/2019/997)).

## Awareness

`Aware` ([`RecursionStatement/Salted/Event.lean`](RecursionStatement/Salted/Event.lean)) states that at every node of the extracted tree, (1) the verifier still accepts when the hash only answers inputs in the adversary's list, and (2) at any WHIR level where an unsupported codeword passes queries, the list contains the level's committed word completely.

A real malicious prover outputs only a root statement and proof, not a hash list. Putting `Aware` in the event cleanly isolates the unavoidable non-black-box knowledge assumption for succinct arguments (preimage awareness / extractable hashes): assume an extractor with access to the prover produces an `Aware` list alongside its proof, and the theorem handles the rest of recursive extraction and soundness with no further knowledge assumptions. As sanity evidence in the ideal model, we prove in Lean that against a random permutation — even with stored advice — any prover that simply lists the keyed inputs it hashed after the salt is aware except with negligible probability ([`SaltedChainAwarenessAdvice`](RecursionStatement/Salted/Awareness.lean)).

## How the proof works and why extraction time enters the bound

The proof follows a four-step chain (walked through on a single Merkle tree in [docs/toy.md](docs/toy.md)):

1. **Deterministic reduction:** Wrap `A` in a reduction program `R` that runs `A`, extracts the whole tree using our erasure-decoding extractor, and emits records for the four games. On the failure event, at least one game's records win (`event_wins`).
2. **Switch to best-program advantage:** Bound `R`'s win probability by the best advantage over *all* programs of `R`'s time $T$ and length $b \le 2^{64}$.
3. **Apply the Keccak hypotheses:** Move from concrete Keccak-f (or `keccakHalves`) to twice the average over random permutations (or pairs) plus $2^{-200}$.
4. **Ideal bounds with stored bits:** Bound the average by a single two-stage adversary storing the best program for the permutation in $b+1$ bits, and apply our Lean-proved random-permutation bounds via Coretti–Dodis–Guo's preset-edge transfer ([CDG18](https://eprint.iacr.org/2018/226)).

Because step 2 replaces `R` with the best program of time $T$, every non-oracle step of the extractor counts as $1/c$ Keccak calls in the final bound. That is why we couldn't use leanVM's list-decoding extractor (~$2^{82}$ steps per proof). Instead, we build and price a compiled **erasure-decoding extractor** ([docs/extractor.md](docs/extractor.md)) that walks WHIR rounds backward, drops disagreeing columns, and runs in at most $2^{51}$ steps per proof (plus $2^{51}$ for the guest's decoder), stopping after at most `proofs` nodes.

Compared to the single-proof baseline `(time / c) * 2⁻¹ ^ 128`, the headline bound loses 3 bits on `time / c` (`2⁻¹ ^ 125`): 1 bit from the factor 2 in the hypotheses, 1 bit from the stored-data transfer, and up to 1 bit from forwarding `A`'s calls through `R` at 17 steps each (which shrinks to 0.006 bits at `c = 2^12`).

## The salted aggregation guest

The theorem has **no hypothesis on the guest program** — the salted aggregation guest (`saltedGuest`, on the pinned fork branch [`zks/salted`](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted)) is proved correct and imported directly ([`Recursion/GuestCorrect.lean`](Recursion/GuestCorrect.lean)):

- knowledge sound for the salted node relation with node counts and a $2^{20}$ cap on signature claims per node;
- decoder runs within $2^{51}$ steps on valid executions up to $2^{30}$ steps (the cap on every extracted execution), with decoder size $\le 2^{26}$ bits;
- batching hints bounded by $\log_2 |\text{bytecode}|$ rounds;
- implemented and running end-to-end in Rust (~11% proving overhead over upstream leanVM), with differential tests checking agreement with the Lean definitions.

## Scope and trust base

**Trusted:**
- Lean's kernel and its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry` and no `native_decide`; [`Recursion/Theorems.lean`](Recursion/Theorems.lean) and [`Recursion/IdealTheorems.lean`](Recursion/IdealTheorems.lean) pin every end theorem and `#guard_msgs in #print axioms` them.
- leanVM's Lean model of the verifier, cost machine, and node relation (pinned at [`zks/salted`](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted), which adds the salted guest and otherwise differs from upstream in [six small ways](https://github.com/mitschabaude-bot/leanVM/compare/e4dcb8d54...zks/salted)).
- The top-level statement definitions in `RecursionStatement/`.

**Not claimed:**
- Security if the salt is known or influenced before it is published.
- Formal equivalence between the Lean model and leanVM's Rust implementation (tested differentially, not proved).
- Completeness (that honest proofs verify).
- Unaware adversaries, or adversaries larger than $2^{63}$ bits.
- A lower bound on the cost-machine steps needed to compute Keccak-f (with or without lookup tables).
- Security of the underlying post-quantum signature schemes, or uniqueness of the DA matrix behind a root.

## Code layout and building

Statements (`RecursionStatement/`) and proofs (`Recursion/`) are kept strictly separate.

| Entry point | Contents |
|---|---|
| [`Recursion/AggregationSoundness.lean`](Recursion/AggregationSoundness.lean) | `aggregationSoundness`, `aggregationSoundnessExact`, `aggregationFigures`. |
| [`RecursionStatement/AggregationSoundness.lean`](RecursionStatement/AggregationSoundness.lean) | Top-level definitions at `saltedGuest`. |
| [`RecursionStatement/Salted/Comparison.lean`](RecursionStatement/Salted/Comparison.lean), [`Halves.lean`](RecursionStatement/Salted/Halves.lean), [`Games.lean`](RecursionStatement/Salted/Games.lean), [`Event.lean`](RecursionStatement/Salted/Event.lean) | Oracle programs, the four games, `KeccakAsHardAsRandom`, `KeccakHalvesAsHardAsRandom`, and the theorem's event. |
| [`RecursionStatement/SplitSalted.lean`](RecursionStatement/SplitSalted.lean), [`Recursion/RootGuard.lean`](Recursion/RootGuard.lean) | Coupled split-permutation bound with stored advice (`SaltedSplitStoredBound`) and root-before-challenge theorems. |
| [`Recursion/IdealTheorems.lean`](Recursion/IdealTheorems.lean), [`Recursion/Theorems.lean`](Recursion/Theorems.lean) | Axiom-checked pins of all end theorems and supporting lemmas. |
| [`docs/`](docs/) | [Paper-style report](docs/report.pdf), [toy proof](docs/toy.md), [salted protocol spec](docs/protocol.md), [erasure extractor](docs/extractor.md), and [full file map](docs/code.md). |

leanVM's proofs require significant memory, so builds run through leanVM's memory-capped build script (12 GB cap; a clean first build takes several hours):

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```
