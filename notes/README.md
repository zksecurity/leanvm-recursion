# Notes

Research and design notes written by LLM agents while this repository was developed. They record the literature checks, paper proofs and design decisions behind the shape of the theory.

They are working documents and are not maintained with the code. Each describes the repository and leanVM's formalization at the revisions it names, so identifiers, file names and statements in them may differ from the current ones. Nothing in them is checked by Lean. The maintained description of the theory is the [README](../README.md) and [docs/](../docs).

| Note | What it is |
|---|---|
| [zero-testing.md](zero-testing.md) | Which assumption on Keccak gives the recursion a bound with a number: the zero-testing notion in the literature, the limits of any such assumption for a fixed hash, and the formulation the theorem's hypothesis is modelled on. |
| [advice.md](advice.md) | What precomputed advice buys against the theorem's hypothesis: what the literature on salted hashes proves, and a paper argument that a program holding suitable Keccak-256 collisions violates the membership bound for every message. |
| [astra-diagonalization-boundary.md](astra-diagonalization-boundary.md) | When an opening can predict its own Fiat–Shamir challenge, for a concrete hash. |
| [astra-duplex-lemma.md](astra-duplex-lemma.md) | A paper proof that a partly listed Merkle word can be opened before the first half of a duplex call, for a permutation split in two halves. |
| [referee-duplex-lemma.md](referee-duplex-lemma.md) | A referee report on the first part of that proof, checked against the Lean sources. |
| [astra-uniform-sparsity.md](astra-uniform-sparsity.md) | A paper proof that the groups of leanVM's doom stay sparse when the two halves of Keccak inside it are replaced by arbitrary functions. |
| [split-permutation-theorem.md](split-permutation-theorem.md) | The consolidated paper proof of the split-permutation theorem, after the referee report. |
| [split-permutation-design.md](split-permutation-design.md) | The design of that theorem's formalization: how leanVM's argument is built, what is reused and what is new. |
| [one-doom-report.md](one-doom-report.md) | Why the executable doom has one definition and two families of proofs that it decides. |
| [openvm-fv-recursion.md](openvm-fv-recursion.md) | How the formal verification of OpenVM treats recursion, for comparison. |
| [result-shapes.md](result-shapes.md) | Six candidates for a numerical recursion theorem, with an ideal-root bound, a salted DA design and the limits of each for fixed Keccak. |
| [salted-formal.md](salted-formal.md) | What a salted leanVM costs to formalize: where the hash enters leanVM's Lean model, what a salt changes layer by layer, how the guest's theorem is proved, a salt the guest already carries (its seed), the model with advice, and three routes with their cost. |
| [salted-design.md](salted-design.md) | A salted leanVM: where the salt enters, paper bounds for the five games in the random-permutation model with advice, and a tree theorem for the fixed Keccak as a reduction to four local games about the salted hash family. |
| [collision-finder.md](collision-finder.md) | Whether the hypothesis can charge stored collisions to a collision finder built from the adversary: programs that defeat the additive form, a reduction over several runs with its loss, and what remains a conjecture. |
| [salted-prefix.md](salted-prefix.md) | The cheapest salted design that still has a proof: a paper proof for the salt as a prefix of Keccak-256 inputs and in the sponge seeds, the keyed-IV and prefix-block variants, why the guest's hash calls on Merkle and DA data must take the salt, and a design in which the salt enters through the seed the guest already reads. |
| [salted-referee.md](salted-referee.md) | A referee report on that note's paper proofs: a verdict per result, the errors found with their repairs, three defects of its hypothesis that do not concern Keccak, and a judgment of the salted mode against the literature. |
| [prefix-referee.md](prefix-referee.md) | A referee report on salted-prefix.md: a verdict per result, the failing step of design S (a node's seed is bound to the salt only by a collision with one free input), programs tried against design S, and the games, hypothesis, reduction and bound for design S restated as a specification. |
| [salted-spec.md](salted-spec.md) | The one specification of the salted leanVM and its theorems, replacing the five salted notes above: the protocol change with the seed in a public input of four memory words, the proof that every node runs under the published seed, the four local games with their bounds in the random-permutation model with advice proved in one place, the hypothesis on the fixed Keccak in two forms with the reduction and its numbers, a third form in which the adversary reports its tree, what the salt does not touch, a status table and a plan for the formalization. |
