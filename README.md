# leanVM recursion

[leanVM](https://github.com/leanEthereum/leanVM) is a minimal hash-based zkVM for post-quantum Ethereum signature aggregation: leaf proofs attest to batches of signatures, and recursive proofs verify child proofs so a single root proof certifies an entire tree. leanVM's own [Lean formalization](https://github.com/leanEthereum/leanVM/tree/main/formal) proves knowledge soundness for a *single* proof when Keccak-f is modeled as a random permutation.

This repository formalizes the step from one proof to an arbitrary tree in Lean 4, with **Keccak-f as the concrete function** rather than a random oracle. It targets leanVM with two small protocol changes: a published **salt** that keys all hashing, and a **node count** in every statement bounding the size of the tree below it. For a paper-style summary, see [docs/report.pdf](docs/report.pdf).

## The theorem

From [`Recursion/AggregationSoundness.lean`](Recursion/AggregationSoundness.lean):

```lean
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

In plain English: fix an adversary (a program `A`) before the 256-bit salt is drawn. After seeing the salt, `A` runs for at most `time` steps (paying `c` steps per Keccak-f call) and outputs a root statement with its node count, a root proof, a data-availability (DA) root, and a list of hash inputs. Under four explicit assumptions on Keccak-f ([defined below](#the-assumptions-on-keccak)), the probability over the salt that the root verifies (`RootAccepted`), the list covers what the tree's proofs hash (`Aware`), and our fixed straight-line extractor still fails to recover a verifying signature for every root claim or valid data for the DA root (`¬ WitnessesExtracted`) is at most the bound above.

Key pieces of the statement:

- **Why the adversary `A` is an `OracleProgram` even for concrete Keccak:** `A` is any deterministic program on leanVM's cost machine of at most $2^{63}$ bits (covering randomized adversaries up to the bit bound by averaging, and PRG-seeded randomness unconditionally). It may compute anything it wants in ordinary machine steps — including computing concrete Keccak-f itself — *and* it may query `keccakF` forward or backward at `c` steps per call. The oracle interface is there so the exact same class of adversaries can run against concrete `keccakF` and against a random permutation in the hypotheses ([below](#the-assumptions-on-keccak)).
- **Why `2^51 * proofs` is in the bound (and why depth isn't):** There is no depth factor because a single straight-line extractor recovers the whole tree without rewinding `A`. However, because the proof switches from concrete Keccak-f to the *best* program of the reduction's total time, the extractor's own running time (`2^51` steps per proof, `2^12` per unit of output size) counts toward the bound ([explained below](#how-the-proof-works-and-why-extraction-time-enters-the-bound)).
- **Exact bound & range hypothesis:** the `hWork` assumption only helps to simplify the bound to one line; a more precise variant of the theorem, `aggregationSoundnessExact`, gives additional small terms explicitly (bad-challenge error, birthday, and stored-data terms) for any `c ≥ 1`.

Evaluated at `c = 2^12` for an adversary affording $2^{60}$ Keccak calls (`time = 2^12 * 2^60`), proved directly from the exact bound:

| Proofs in tree | Signatures (approx.) | Output size | Soundness error |
|---|---|---|---|
| ≤ 40 | 30,000 | ≤ $2^{45}$ | ≤ $2^{-65}$ |
| ≤ 1,300 | 900,000 | ≤ $2^{50}$ | ≤ $2^{-65}$ |

## Why recursion needs a different model

Standard hash-based SNARK soundness proofs live in the random-oracle model (ROM): the extractor simply reads the Merkle trees out of the prover's query log. Recursion breaks that setup. Every internal node proves *"the verifier accepted a child proof"*, where the verifier is a concrete leanVM program that **computes** Keccak rather than calling an oracle — so there is no query log.

Formalizing concrete recursive aggregation leads to three design choices — two from dropping the random oracle, and one from recursion itself:

1. **A prover-supplied hash list (`Aware`).** Without an oracle log, the adversary outputs a list of hash preimages alongside its root proof, and the extractor reads only that list and the proofs. [Below](#awareness) explains what this assumes about provers.
2. **A published salt.** Against a fixed, unkeyed hash function, no soundness theorem can hold for all bounded-time adversaries — a non-uniform adversary can hardcode a precomputed collision or false proof. We derive a seed $\sigma = \text{Keccak-256}(\text{salt} \mathbin{\Vert} \text{tag} \mathbin{\Vert} \text{bytecode})$ from a fresh 256-bit salt published *after* `A` is fixed. The seed prefixes every adversary-chosen hash input (Merkle leaves/nodes, DA cells, statement digests), starts every Fiat–Shamir transcript, and enters every proof as a **second public input** so every recursive node is bound to the same seed. Pre-salt work can only enter as non-uniform advice via `A.bits` (charged in the stored-data term of the exact bound); post-salt work counts toward `time`. See [docs/protocol.md](docs/protocol.md) for the exact wire format.
3. **A node count per statement (from recursion itself).** In upstream leanVM's node relation, nothing strictly decreases from a parent proof to its children — so a hypothetical self-verifying proof cycle would satisfy the node relation without any leaf signatures. In practice, constructing such a cycle would require breaking Keccak (finding a proof containing its own hash), so this is not a practical attack on upstream leanVM; however, without a decreasing measure, a recursive soundness proof would have to rule out proof cycles separately via a hash-cycle assumption. Binding `nodeCount` into every statement digest (as $g^{\text{nodeCount}}$) and having the guest enforce `nodeCount = 1 + ∑ child.nodeCount` with positive child counts rules out cycles structurally. An adversary cannot cheat by declaring a tiny `output.nodeCount` for a huge tree: the root proof commits to that count, and the extractor walks at most `proofs` nodes — if any node violates its parent's declared count, it is caught within the first `proofs` steps and wins one of the four games.

## The assumptions on Keccak

Since Keccak-f is a concrete function, soundness requires assuming something about it. Every real deployment of Fiat–Shamir relies on the heuristic belief that its concrete hash has no exploitable structure on the checks the protocol performs. Standard soundness proofs stop in the random-oracle model (where recursion cannot even be stated), and simply assuming the whole recursive protocol sound with Keccak-f would blur what was proved about the protocol versus what was assumed about the hash.

We instead formulate that heuristic belief directly, as a comparison on **four local, non-recursive games** — none of which mentions trees, recursion, or the extractor. A `Game` specifies what an adversary outputs, when an output wins against a permutation `f` of Keccak's 1600-bit state, and how many evaluations of `f` checking the output takes (charged to the adversary at `c` steps each, so outputs cannot offload work onto the challenger's check):

```lean
structure Game where
  Output : Type
  [decoding : MachineDecoding Output]
  Wins : Permutation → Salt → Output → Prop
  evaluations : Output → ℕ
```

`PairGame` is the same structure with a pair of permutations `PermutationPair` in place of `Permutation`, used for the proof-challenge game where Keccak-f is split into its two 12-round halves (`keccakHalves`).

For each game, `game.advantage c f time bits` is the best winning probability over a random salt of any adversary (oracle program) of length $\le \text{bits}$ running within `time` steps (checking evaluations included), with `f` answering both oracle calls and the game check. The theorem's hypotheses contain **no numbers and no soundness claims of their own** — they simply state that Keccak-f is at most twice as easy to beat as an average random permutation, up to a tiny $2^{-200}$ slack:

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
```

Why compare *best adversary* against *best adversary* rather than comparing a single fixed adversary on Keccak-f versus a random permutation? Because a single-program statement is trivially false: an adversary can compute concrete Keccak-f in ordinary machine steps without calling the oracle, beating Keccak-f while learning nothing about any other permutation. Comparing the best adversary of the same time and length avoids this, and placing the supremum *inside* `𝔼[f | …]` means the ideal-world adversary is chosen knowing the sampled permutation (full non-uniform advice), making the assumption weaker.

Crucially, **all the hard protocol math is proved, not assumed**: we prove in Lean that bad challenges are rare in every game (WHIR, sumchecks, PoW, batching, and leanDA), and we prove concrete upper bounds on the right-hand side against a random permutation (or pair) with stored advice. Those proofs turn the right-hand side into the explicit numbers in `aggregationSoundness`; the hypotheses assume *only* that Keccak-f transfers those ideal-model bounds without hidden structural shortcuts.

### The four games

- **Collision (`collisionGame`).** The adversary outputs salted inputs of the kinds appearing in a tree (Merkle leaves/nodes, statements, DA claims/roots) and wins if two distinct inputs have the same Keccak-256 digest, or if one hashes to the all-zero digest (which the guest treats as "no DA claim"). *The hypothesis here is simply the standard belief that Keccak-256 is collision-resistant (and zero-preimage-resistant).*
- **Proof challenges (`proofGame`).** The adversary outputs a list of hash inputs together with statements and proofs, and wins if the list is collision-free, the verifier accepts a proof using only listed hashes, and either a non-opening challenge group rescues a doomed history or an unsupported codeword passes queries on a completely listed level. Defined as a `PairGame` over `(U, V)` because leanVM proves Keccak-f inside its proofs in two 12-round halves ([below](#diagonalization-and-self-reference)). *This is effectively the belief that the Fiat–Shamir transform is sound for a single leanVM proof — i.e., that a prover cannot steer Keccak-f's challenges into bad states faster than brute-force grinding.*
- **Batching (`batchingGame`).** The adversary outputs up to 16 child claims and batching sumcheck hints, and wins if the linear-combination challenge or a subsequent sumcheck round lets a false child claim survive. *This corresponds to believing Fiat–Shamir is sound for leanVM's single-node claim-batching sumcheck.*
- **Membership (`membershipGame`).** The adversary outputs a DA root and a matrix, and wins if the matrix opens the challenge $(R, z)$ derived from the root while some row is not a Reed–Solomon codeword. *This corresponds to believing Fiat–Shamir is sound for leanDA's single-round proximity check.*

**Falsifiability.** The collision, batching, and membership games have efficiently checkable winning conditions, so each is directly falsifiable: any adversary (within the $2^{64}$-bit cap) that wins more often than twice the proved random-permutation bound plus $2^{-200}$ refutes it. The proof-challenge game is correlation intractability for leanVM's round-by-round bad-challenge relation. As stated, it is not directly falsifiable because its winning condition existentially quantifies over sub-readings to keep the game statement clean and decoupled from the extractor; it can be tweaked to become falsifiable in principle (polynomial-time checkable, though not concretely fast), at the cost of complicating the statement.

### Why `c`, the cap, and the slack are there

- **The call price `c`.** Nothing stops an adversary attacking `keccakF` from computing Keccak-f directly in ordinary machine steps instead of calling the oracle. If computing Keccak-f took fewer than `c` steps, an adversary against `keccakF` would get more evaluations out of its `time` budget than any adversary against a random permutation, falsifying `KeccakAsHardAsRandom c`. Reading the theorem at a given `c` therefore relies on no $\le 2^{64}$-bit program computing Keccak-f on the cost machine in fewer than `c` steps. The theorem itself only assumes `c ≥ 32` (and `aggregationSoundnessExact` holds for any `c ≥ 1`), where `c = 32` is clearly true for 24-round Keccak-f; our table-free `keccakFProgram` takes 13,196 steps, and the concrete figures above use `c = 2^12` (4,096).
- **Program length cap (`bits ≤ 2^64`).** This cap sits *inside the hypotheses* `KeccakAsHardAsRandom` and `KeccakHalvesAsHardAsRandom` — so it weakens the assumptions (making them easier to believe) and thereby *strengthens* the theorem. On leanVM's cost machine, loading or indexing a literal array costs 1 step regardless of size; without a length cap, a fantastically large program could embed lookup tables that compute Keccak-f in far fewer than `c` steps, breaking the hypothesis for `c = 2^12` even though no physical program could store such tables. Capping the hypotheses at $2^{64}$ bits (two exabytes) rules out unrealistic lookup tables while leaving the theorem valid for every adversary up to $2^{63}$ bits.
- **Factor 2 and $2^{-200}$ slack.** The factor 2 allows concrete Keccak-f to be slightly luckier than average. The $2^{-200}$ slack handles tiny running times where a program can only output the empty list and wins `collisionGame` solely if the salt's own string hashes to zero — a rare count whose variance across permutations exceeds a factor of 2.

### Diagonalization and self-reference

The proof-challenge game is the one place where Keccak-f appears **both** in Fiat–Shamir hashing and **inside** the proved statement: leanVM proves Keccak-f evaluations in-circuit by splitting the 24 rounds into two 12-round halves and committing to the midpoint, so the bad-challenge predicate (`doom`) evaluates both halves.

If the ideal side of the hypothesis randomized only the outer hash while leaving fixed `keccakF` inside `doom`, the bad-challenge predicate would be completely independent of the random sponge. Instead, `KeccakHalvesAsHardAsRandom` defines `proofGame` over a **pair of permutations** $T = (U, V)$, with `keccakHalves` as one instance:
- outer hashing, Merkle trees, and Fiat–Shamir challenges use $V \circ U$;
- whether a committed Keccak step counts as true in `doom` (before the inner GKR round-check layers) uses $U$ for the first half and $V$ for the second, and programs may query $V \circ U$ at `c` steps or $U, V$ individually at $\lfloor(c+1)/2\rfloor$ steps;
- the verifier's own GKR round check stays fixed at Keccak-f's actual 12-round arithmetic at every pair (since a fixed algebraic verifier cannot verify an arbitrary unstructured random permutation in-circuit).

At `keccakHalves`, all three roles agree and the game is real leanVM. At a random pair $(U, V)$, the third role differs from the first two: a step the verifier accepts is a real Keccak step, not a $(U, V)$ step.

This separates what is **proved** from what is **assumed**:

- **What is proved:**
  - Against a uniformly random pair $(U, V)$, letting `doom` read the same $(U, V)$ that produces the Fiat–Shamir challenges gives no advantage, even with arbitrary non-uniform advice (`SaltedSplitStoredBound`).
  - For the verifier itself (at every pair, `keccakHalves` included), we prove two structural facts: (1) every commitment's root is absorbed into the sponge before any subsequent challenge (`saltedVerifier_root_absorbed_before_challenge`), and `doom` reads $(U, V)$ only at states fixed by data committed before the challenge (`segmentDoomReadsKeys₂`), so an execution computing its own challenge would have to commit to a hash cycle (ruling out [KRS25](https://eprint.iacr.org/2025/118)'s uncommitted-computation attack); and (2) the aggregation guest program is fixed and bound into the initial seed $\sigma$ (ruling out [Fen26](https://eprint.iacr.org/2026/1838)'s adversary-generated statement attack).
- **What is assumed:**
  - Keccak-f's two 12-round halves do not exhibit a concrete algebraic correlation between their values at committed states and the sponge's outputs that two **independent** random permutations lack (modeling the two halves as independent is an explicit part of this assumption, and ruling out algebraic correlations cannot follow from collision resistance alone, cf. [BBHMR19](https://eprint.iacr.org/2019/997)).
  - No attack on Keccak-f exploits an accepted proof that verifies an in-circuit evaluation of the same permutation producing its own challenges. Because the random-pair hybrid keeps Keccak-f's round arithmetic in the verifier while truth and challenges use $(U, V)$, the random-pair bound does not model attacks of that shape; the evidence against them is the hash-cycle / root-before-challenge argument above.

## Awareness

In a random-oracle soundness proof, the extractor learns what each Merkle root commits to by inspecting the prover's query log. Without a random oracle there is no query log, so our theorem instead asks the adversary to output a list of hash preimages alongside its root proof — and `Aware` is the condition that this list actually explains the commitments used in the proof tree.

Of course, a real malicious prover outputs only a root statement and proof, not a hash list. Putting `Aware` in the event cleanly isolates the unavoidable non-black-box knowledge assumption for succinct arguments (preimage awareness / extractable hashes): assume an extractor with access to the prover produces an `Aware` list alongside its proof, and our theorem handles the rest of recursive extraction and soundness with no further knowledge assumptions.

Formally, `Aware` requires two things at every node of the extracted tree:
1. **All opened Merkle paths are listed:** every hash input the verifier checks during verification (leaves and internal nodes along opened paths) appears in the adversary's list — formalized by saying the verifier accepts when its hash oracle is restricted to return answers only for inputs in the list.
2. **Full committed words where needed:** at any WHIR level where an unsupported codeword passes the verifier's queries, the list holds the level's entire committed Merkle word.

Why the second clause? Listing only the opened Merkle paths is not enough to decode a committed codeword, so even an *honest* prover that only lists its openings leaves the later-round codeword unsupported on the listed columns. An honest prover that lists every input it hashes *is* aware (every committed word is then complete in the list). A cheating prover need not be — it could leave part of a Merkle tree unhashed, put arbitrary roots in the unhashed subtrees, and still list everything it hashed. As evidence in the ideal model, we prove in Lean that against a random permutation — even with non-uniform advice — any prover that simply lists the keyed inputs it hashed after the salt is aware except with negligible probability (`SaltedChainAwarenessAdvice`).

## How the proof works and why extraction time enters the bound

The proof follows a four-step chain (walked through on a single Merkle tree in [docs/toy.md](docs/toy.md)):

1. **Deterministic reduction:** Wrap `A` in a reduction program `R` that runs `A`, extracts the whole tree using our erasure-decoding extractor, and emits records for the four games. On the failure event, at least one game's records win (`event_wins`).
2. **Switch to best-program advantage:** Bound `R`'s win probability by the best advantage over *all* programs of `R`'s time $T$ and length $b \le 2^{64}$.
3. **Apply the Keccak hypotheses:** Move from concrete Keccak-f (or `keccakHalves`) to twice the average over random permutations (or pairs) plus $2^{-200}$.
4. **Ideal bounds with stored bits:** Bound the average by a single two-stage adversary storing the best program for the permutation in $b+1$ bits, and apply our Lean-proved random-permutation bounds via Coretti–Dodis–Guo's preset-edge transfer ([CDG18](https://eprint.iacr.org/2018/226)).

Because step 2 replaces `R` with the best program of time $T$, every non-oracle step of the extractor counts as $1/c$ Keccak calls in the final bound. That is why we couldn't use leanVM's list-decoding extractor (about $2^{82}$ steps per proof). Instead, we build and price a compiled straight-line **erasure-decoding extractor** ([docs/extractor.md](docs/extractor.md)) that walks WHIR rounds backward, drops disagreeing columns, and runs in at most $2^{51}$ steps per proof (plus $2^{51}$ for the guest's decoder), stopping after at most `proofs` nodes.

Compared to the single-proof baseline `(time / c) * 2⁻¹ ^ 128`, the headline bound loses 3 bits on `time / c` (`2⁻¹ ^ 125`): 1 bit from the factor 2 in the hypotheses, 1 bit from the stored-data transfer, and up to 1 bit from forwarding `A`'s calls through `R` at 17 steps each (which shrinks to 0.006 bits at `c = 2^12`).

## The salted aggregation guest

The theorem has **no hypothesis on the guest program** — the salted aggregation guest (`saltedGuest`, on the pinned fork branch [`zks/salted`](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted)) is proved correct and imported directly:

- knowledge sound for the salted node relation with node counts and a $2^{20}$ cap on signature claims per node;
- decoder runs within $2^{51}$ steps on valid executions up to $2^{30}$ steps (the cap on every extracted execution), with decoder size $\le 2^{26}$ bits;
- batching hints bounded by $\log_2 |\text{bytecode}|$ rounds;
- implemented and running end-to-end in Rust (about 11% proving overhead over upstream leanVM), with differential tests checking agreement with the Lean definitions.

## Scope and trust base

**Trusted:**
- **Lean's kernel and its three standard axioms** (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry` and no `native_decide`; [`Recursion/Theorems.lean`](Recursion/Theorems.lean) and [`Recursion/IdealTheorems.lean`](Recursion/IdealTheorems.lean) pin every end theorem and `#guard_msgs in #print axioms` them.
- **Fidelity of the Lean specifications to the deployed protocol.** Our theorem is proved about leanVM's Lean definitions of the verifier, salted hashing, and node relation (pinned at [`zks/salted`](https://github.com/mitschabaude-bot/leanVM/tree/zks/salted), which adds the salted guest and otherwise differs from upstream in [six small ways](https://github.com/mitschabaude-bot/leanVM/compare/e4dcb8d54...zks/salted)); applying it to the deployed system trusts that those definitions match the Rust implementation (checked by differential tests, not formally proved).
- **Fidelity of the cost model and theorem statement.** Interpreting the step bound `time` and call price `c` as real-world compute costs trusts that leanVM's cost machine is a reasonable model of computation, and that the top-level predicates in `RecursionStatement/` (`RootAccepted`, `Aware`, `WitnessesExtracted`, and the four games) capture the security properties you intend.

**Not claimed:**
- Security if the salt is known or influenced before it is published.
- Formal equivalence between the Lean model and leanVM's Rust implementation (tested differentially, not proved).
- Completeness (that honest proofs verify).
- Adversaries that do not satisfy `Aware` (for instance, an adversary that guesses or crafts commitments without knowing their hashed preimages, rather than obtaining them by hashing inputs), or adversaries larger than $2^{63}$ bits.
- Security of the underlying post-quantum signature schemes, or uniqueness of the DA matrix behind a root.

## Code layout and building

Statements (`RecursionStatement/`) and proofs (`Recursion/`) are kept strictly separate.

| Entry point | Contents |
|---|---|
| [`Recursion/AggregationSoundness.lean`](Recursion/AggregationSoundness.lean) | `aggregationSoundness`, `aggregationSoundnessExact`, `aggregationFigures`. |
| [`RecursionStatement/AggregationSoundness.lean`](RecursionStatement/AggregationSoundness.lean) | Top-level definitions at `saltedGuest`. |
| [`RecursionStatement/Salted/Comparison.lean`](RecursionStatement/Salted/Comparison.lean), [`Halves.lean`](RecursionStatement/Salted/Halves.lean), [`Games.lean`](RecursionStatement/Salted/Games.lean), [`Event.lean`](RecursionStatement/Salted/Event.lean) | Oracle programs, `Game`/`PairGame`, the four games, `KeccakAsHardAsRandom`, `KeccakHalvesAsHardAsRandom`, and the theorem's event. |
| [`RecursionStatement/SplitSalted.lean`](RecursionStatement/SplitSalted.lean), [`Recursion/RootGuard.lean`](Recursion/RootGuard.lean) | Coupled split-permutation bound with stored advice (`SaltedSplitStoredBound`) and root-before-challenge theorems. |
| [`Recursion/IdealTheorems.lean`](Recursion/IdealTheorems.lean), [`Recursion/Theorems.lean`](Recursion/Theorems.lean) | Axiom-checked pins of all end theorems and supporting lemmas. |
| [`docs/`](docs/) | [Paper-style report](docs/report.pdf), [toy proof](docs/toy.md), [salted protocol spec](docs/protocol.md), [erasure extractor](docs/extractor.md), and [full file map](docs/code.md). |

leanVM's proofs require significant memory, so builds run through leanVM's memory-capped build script (12 GB cap; a clean first build takes several hours):

```sh
lake exe cache get
systemd-run --user --scope -p MemoryMax=12G -- python3 -I .lake/packages/lean-vm/formal/lake-build.py . --no-scope --mem 10
```
