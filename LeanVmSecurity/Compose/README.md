# One-level oracle composition

The specification is leanMultisig `9d8bce818aa7c7e18e67026e522a9b1539d0a57d`, §4, §8.5, and annexes A–C. `protocol` and `certificate` in the `LeanVmSecurity.Compose` namespace describe the ideal public-coin oracle protocol. The Lean files prove the certificate laws for concrete protocol trees, parsers, extractors and samplers. `knowledgeSoundness` bounds extraction failure by `totalError`, and the extracted physical stack satisfies `SatisfiedBy` and yields a valid execution through `constraints_to_execution`. `Parameters` requires a physical `StackLayout` and the existing WHIR encoding/decoder contracts.

`ListLift.certificate` is generic over candidate-indexed knowledge certificates. `componentReduction` transfers the actual bus, table, GKR and ring-switch certificates' prover-preservation and local-bound fields to the physical retained carrier. `Reduction.then` uses ArkLib's `KnowledgeCertificate.sequential` and its appended terminal relation; the final PCS seam uses `KnowledgeCertificate.append` with `Whir.certificate`. The public theorems are `certificate_challenges`, `knowledgeSoundness`, `inputState_iff`, `accepts_terminal`, `extract_eq_whir`, `extracted_satisfiedBy` and `extracted_execution`.

`ReductionMaps` contains the ordinary retained maps, endpoint parser and terminal equivalences. `retainedMaps` constructs it from prefix predicates; `ReductionMaps.then` composes it at the actual parsed endpoint. These maps carry no challenge distributions or real-valued error fields. `Reduction.maps` forgets the analytical fields of a certified reduction.

## Message order

The public program, input and checked setup are fixed parameters. The first tree node is the base-field RS oracle commitment, with no initial OOD sample. The bus draws joint `(α ∈ E⁴, β ∈ E)`, receives the bus/count roots, runs the batched product-tree GKR, and receives boundary values. The table phase draws ξ, runs the descending-coordinate cubic sumcheck at the recycled bus point, and receives its production-ordered column values, excluding committed Keccak middle lanes. The verifier draws the public-input line point and derives three limb claims without a prover message. Keccak GKR draws segment and five lane coordinates at the existing table-sumcheck instance point, runs twelve layers, opens the committed-middle word, and sends 64 terminal slice values after the input-opening sumchecks. Six ring-switching coefficients follow. WHIR's initial λ batches the ring-switched claim first, then the ordinary pooled column claims, with the GKR word claim last. There is one initial λ, and the actual WHIR opening follows it.

The standalone Keccak certificate includes an initial-instance sampling adapter. `gkrSteps` removes those `p + 4` draws. `keccakRider` transfers the initial discrepancy along the table sumcheck's actual descending-coordinate draws. At a fixed candidate and prefix, either the cubic residual is false or it is true and the multilinear rider is false. The corresponding errors are bounded by 3/|E| and 1/|E| respectively, so the table rounds retain the 3/|E| bound. `TableRider`, `TableEndpoint` and `TableTransport` prove this same-point adapter and its endpoint equivalence to the restricted GKR input relation.

## List binding

The received word f fixes `candidates schedule decoder f` before any outer challenge. The set has cardinality at most the real Johnson bound L₀. `ListLift.certificate` takes an arbitrary family of `KnowledgeCertificate`s with the same authored samplers and errors, tags every witness with its prefix-fixed candidate, and preserves that tag under every backward map. Its per-challenge error is L₀ times the component error. `ListLift.rebase` erases the redundant root tag or lifts WHIR's extracted q to the outer endpoint tagged by q itself. The maps are total even when the candidate set is empty; knowledge predicates enforce membership.

No global initial-list collapse is asserted. The bus fingerprint precedes evaluation claims. Bus and table points are recycled, boundary and public-input claims cover restricted regions, and later Keccak points cover its region. A fresh full-stack evaluation covering every candidate difference is absent from this message order. The composition therefore retains L₀ on all outer challenges, with no inserted collapse draw or one-time L₀·M/|E| charge.

For an arbitrary adaptive answer after a fresh full-stack point, separating every list pair costs `choose(|list|, 2)·M/|E|`, as stated by `fullStack_pairCollision_le`. A linear-in-list union against one distinguished reference requires that reference to be fixed before the point. The `paper_ood_bits` comment in `crates/pcs/src/whir_config.rs` describes the latter L·μ/|E| accounting; the composition does not assume that its reference/separation conditions hold for §8. The conservative table below does not establish a numerical production-security violation.

## Per-challenge error table

`errorTable` is the complete ordered definition. Let Q = |E| = 2¹⁹², μ be the bus depth, H the maximum table height, B the total AIR constraint count, and p + 4 the Keccak table height. At a bus layer, ρ ∈ {1,2} is its number of new coordinates and m is the number already introduced. Let Lᵢ, γᵢ, tᵢ, ℓᵢ and nᵢ be WHIR's real Johnson list bound, radius, query count, fold count and variable count. J₀ is the actual physical claim-pool length; Jᵢ = tᵢ₋₁ + 2 for later encoded levels. εMCA,ᵢ is exactly `Whir.mcaError`, using its reduced-rate/slack expression.

| Verifier message | Count | Local error |
| --- | --- | --- |
| Joint bus α, β | 1 | L₀·4·2^μ/Q |
| Bus three-tree combiner | 1 per layer | L₀·2/Q |
| Bus normalized round | m per layer | L₀·2^ρ/Q |
| Bus child interpolation | ρ per layer | L₀/Q |
| Table ξ | 1 | L₀·(B + 2)/Q |
| Table cubic round, including Keccak rider | H | L₀·3/Q |
| Public-input line point | 1 | L₀/Q |
| Keccak segment | 1 | L₀/Q |
| Keccak lane coordinate | 5 | L₀/Q |
| Keccak layer product point | 12 | L₀·46/Q |
| Keccak pack/segment cubic round | p + 1 per layer | L₀·3/Q |
| Keccak position cubic round | 11 per layer | L₀·3/Q |
| Keccak three-shift β | 12 | L₀·2/Q |
| Keccak committed-middle slot round | 6 | L₀·2/Q |
| Keccak input low-instance round | 4 | L₀·2/Q |
| Keccak input slot round | 6 | L₀·2/Q |
| Ring-switch coefficient | 6 | L₀/Q |
| WHIR encoded-level λ, including outer λ at i = 0 | 1 per level | (Jᵢ − 1)·Lᵢ/Q |
| WHIR encoded fold coordinate | ℓᵢ per level | 2·Lᵢ/Q + εMCA,ᵢ |
| OOD vector after the next commitment | 1 per nonfinal transition | Lᵢ₊₁·(Lᵢ₊₁ − 1)·nᵢ₊₁/(2Q) |
| Independent column-query vector | 1 per encoded level | (1 − γᵢ)^tᵢ |
| Final residual/query batch | 1 | t_last/Q |
| Plaintext closing sumcheck coordinate | n_final | 2/Q |

Prover/oracle messages introduce no error. The final plaintext is sent before its queries. WHIR's OOD vectors and query vectors are each one verifier message. The initial λ already includes the initial list factor through `Whir.batchError`; none of WHIR's internal errors receives another L₀ multiplier. No real list bound is rounded up or down. `totalError` sums these entries for the interactive theorem. `openingClaimBound` is an explicit upper bound for rejected or shortened claim pools, and `knowledgeSoundness` uses that bound; `errorTable` itself takes the actual J₀.

## Physical integration and compiled protocols

`StackLayout` specifies the aligned physical stack, memory/finalize selectors, ordinary table columns, packed Keccak region, all 64 slices and their bit ordering. Its logical Keccak output columns are the computed permutation outputs, with no separate committed output region. The table/Keccak instance height is exactly p + 4. The layout lemmas prove physical/logical claim agreement, packed/bit MLE agreement and the implication from the two-segment relation to row-level Keccak semantics. Applying the theorem to a concrete stack representation requires an instance of this structural interface.

The composition proves the framed/pulled-back bus and table certificate laws, the same-coordinate Keccak rider bounds and table-to-GKR endpoint equivalence, the GKR suffix parser round trip and prefix restriction, the six ring-switch endpoint equations with their retained frame, the generic finite-union/root-rebasing laws and the WHIR list seam. `Accounting` identifies the exact error-table sum with the adaptive schedule budgets. The semantic theorems refer to the same extracted physical stack and its interpreted `SatisfiedBy` assignment, followed by `constraints_to_execution` under `WellFormedBytecode`.

GKR and WHIR retain their transmitted compressed messages. GKR pack rounds use two cofactor scalars interpreted as full cubics, position rounds use three compressed cubic coefficients, and opening rounds use two compressed quadratic coefficients. Their claim-aware models preserve all per-challenge errors. Setup decoding/caps, the Rust verifier/parser, concrete transcript observer, Merkle authentication and extractor-relative CI must be connected to the composed tree for a compiled theorem. This oracle theorem adds no fixed-Keccak CI assumption and makes no recursion or extraction-cost claim. Efficient decoding and a cost model remain separate obligations.

`Instance.parameters` discharges this interface for the aligned leanVM stack and the production WHIR ladder. It takes the announced layout, program, input, `Layout.Valid`, a checked initial inverse-rate exponent in 1–4, a checked stacked dimension in 15–28 and admissible per-level Johnson slack choices. Its exact queries come from the pinned production table. See [the concrete parameter construction](../Instance/README.md).

`outerMaps`, `outerExtractor`, `framedWhirExtractor`, `openingRoundExtractor`, `committedExtractor` and `extractor` construct the ordinary operational maps. `certificate_extractor` identifies them with the analytical certificate. `Parameters` stores the integer Johnson parameters and the full K/E decoder family; real security values are derived only for the analysis.

`Pcs.Weights` materializes sparse equality tensors and their scalar combinations. `RingSwitch.ringWeight_code` and `wordClaim_code` identify the shared ring-switch and packed-word selectors with the typed claim specifications, so extraction and wire verification consume the same weights.
