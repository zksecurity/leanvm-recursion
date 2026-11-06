# Typed Merkle compilation

`Presentation` adapts the composed oracle certificate to ArkLib's `PublicCoin` interface. Short bus/table coefficient oracles are revealed as public messages. Bus rounds absorb the positive-degree cofactor tail in coefficient order; the known equality coordinate and running claim determine its constant. Binary and radix-four rounds absorb two and four scalars, respectively. Rejection-valued rounds retain their live scalar branch, with rejection checked by the accumulated acceptance predicate. Only the initial base-field RS word and WHIR's later extension-field words receive Keccak roots. Public setup and program bytes are fixed before the proof. The wire specialization uses `PUnit`; the soundness interface retains the adversary’s chosen statement and derives its public input.

`Protocol` defines the proof path and pruned authentication batches, checks every batch against its root, checks its query list against the WHIR transcript, and runs composed acceptance on words reconstructed from those rows. `messages` decodes VCVio's `extractedLeaves` through the base-field reversed-row layout or the extension-field three-limb layout. `merklePositions` pairs each commitment occurrence with its mixed-tree position. `nodeAdversary`, `Disagree` and `merkleError` name every term in the node-knowledge reduction.

`Transcript` supplies a multi-squeeze observer. The bus fingerprint uses five squeezes; OOD vectors use one per coordinate, while query vectors split each 192-bit squeeze into disjoint column-index bit windows, including windows crossing limb boundaries. WHIR query grinding inserts a tagged nonce, checks 17 low bits of a discarded challenge, and records that squeeze without adding a challenge rank. Every earlier squeeze is retained in a challenge-erased key. `challengeTable` replays these events from `Transcript.seed`, using the supplied program bytes and the four public-input words. The observer's framing theorem requires nonempty challenge blocks as well as prefix-free message encodings. This is a typed transcript model, with no assumption that a finite Keccak output is injective.

`Soundness.knowledgeSoundness` states the unconditional bound by `merkleError + ∑ r < count, ciRel r`. `KeccakNodeExtractable` and `LeanVmCIRel` are separate assumptions used only by `knowledgeSoundness_of_assumptions`. `compositeExtractor` runs the pulled-back composed backward maps on the Merkle-extracted path. `extracted_execution` and `executionSoundness` concern that identical physical stack. `knowledgeBound` calls `Recursion.KnowledgeBound.of_standardBcs` for the statement-uniform base relation, whose child list is empty.

The node bound depends on its node adversary, and the CI bound depends on both its proof adversary and challenge rank. Their intended cryptographic content is small bounds for efficient adversaries; the formal predicates do not define or restrict efficiency.

## Acceptance transfer

`acceptance_transfer` first obtains each expanded path's original query position and verifying VCVio opening from `Commit.accepted_openings_verify`. The negation of `Disagree` equates each opened leaf image with `extractedLeaves` at that position. The two leaf decoders then equate complete column answers, including every interleaved row. WHIR's `foldWord` reads only those rows at the sampled columns; its residual and sampled-claim values therefore agree in the verifier's opened-word view and the extracted-word view. Induction over the WHIR schedule propagates acceptance. The outer public messages and verifier challenges coincide, so the parsed outer claims and public checks coincide as well. `Count` identifies the normalized challenge ranks with the authored error table. `terminal_holds_iff` supplies the pulled-back composed certificate's terminal relation for the arbitrary singleton terminal witness. `transfer` is precisely the resulting StandardBcs hypothesis.

## Wire and recursion integration

The production-wire refinements remain separate obligations:

- Compressed coefficients: relate Keccak GKR and WHIR coefficient vectors to their production encodings.
- Omitted zero prefixes: connect the physical live-row count and opening codec to the full initial leaf image.
- Setup announcements: connect the fixed checked parameters to the verifier's announced setup.
- Program-byte decoding: connect the bytes used to seed the transcript to the semantic `Program`.

`Compose`'s rejection-valued bus/table challenges and coefficient oracle nodes cannot be supplied directly to `StandardBcs.compile`. The presentation handles those differences before compilation. The scalar-only `Transcript.Observer` cannot express a grouped vector draw, so this layer uses its explicit multi-squeeze extension. The WHIR validity contract in `Compose.Parameters` does not require positive query counts, so key-framing is not asserted for every such parameter bundle; the exact CI probabilities remain defined even for a zero-width vector draw.

The statement-uniform `KnowledgeBound` packages the base VM relation. To apply recursive soundness to an aggregation guest, its witness must expose checked child statements and proofs, and a semantic theorem must identify that child-checking relation with the VM input relation. An empty child list does not establish security of recursive aggregation.

The soundness interface fixes the physical/proximity setup shape and accepts adversaries choosing both a statement and its wire proof. `paramsFor` specializes that setup to the public-input projection of each statement; `statementTable` seeds the duplex separately at that input. `knowledgeSoundness`, `executionSoundness`, `knowledgeBound`, and `LeanVmCIRel` all use this statement family, so their rank-local CI budgets cover the actual statement-varying adversary.
