# Split-permutation theorem in Lean: design and sizing

Sources: [split-permutation-theorem.md](split-permutation-theorem.md) (consolidated, Lemmas 1–5 for the generic theorem), [astra-duplex-lemma.md](astra-duplex-lemma.md), [referee-duplex-lemma.md](referee-duplex-lemma.md). leanVM at `5e87e276e` (`zks/recursion`), recursion at `f0021fa` (`full-scope`). Paths below are relative to `/home/agent/code/leanVM-fork/formal/lean_vm/LeanVM/Protocol/` unless they start with `formal/`, `common/` or `Recursion`.

## 1. How leanVM's argument is built

**Two layers.** The soundness proof is a random-oracle-model (ROM) argument followed by a generic transfer to the random-permutation model (RPM). In the ROM, Keccak-256 is an independent random oracle `H : Bytes → Digest`, and Keccak-f is a random **function** `F : KState → KState`, not a permutation ([Sound.lean "Decisions"](Compile/Rom/Sound.lean)). Both are lazily sampled by VCVio's `randomOracle`. The proof runs on an ordered log of fresh queries to the two oracles, `Rom.loggedRO` ([ToVCVio/Rom/LoggedOracle.lean](ToVCVio/Rom/LoggedOracle.lean)). That log is distributionally equal to `randomOracle` (`map_run_simulateQ_loggedRO`). Inverse queries do not exist in the ROM.

**Log and failure.** `Entry`/`Log` (Log.lean:81,84) is a list of `.inl (bytes, digest)` and `.inr (state, state)`. `BadH` (Log.lean:383) flags a fresh hash answer that is one of four things:

- an earlier output;
- a 32-byte chunk at offset 0 or 32 of an earlier or its own hash input;
- a root absorbed by an earlier permutation input (`pairRoot`, `straddleRoot` via `predIn`, Log.lean:363–379);
- the `laneDigest` of a permutation input.

`BadF` (Log.lean:389) flags a fresh permutation answer whose 9-lane capacity `capOf` equals that of an earlier output, an earlier input, its own input, or zero. `Fail` (Log.lean:398) says some entry is bad against its prefix. Counting is `sum_badH_le` and `sum_badF_div_le` (Log.lean:484,549). Without `Fail` the following order facts hold: `lt_of_cap`, `lt_of_rootOf`, `hOut_ne`, `fCap_ne` (Log.lean:583–688).

**Words.** `extract H r ht w` (Extract.lean:127) gives, at each position, the leaf of an accepted opening through the answered `H`, or the empty row. The two facts used are:

- `extract_eq_of_openOne` (Extract.lean:175): with injective answers, an accepted opening reads the extracted row.
- `extract_take_eq` (Extract.lean:264): if all hash entries answering a root lie before position `j`, the word extracted from the prefix equals the word extracted from the whole log.

The extracted history is `xrun` and `extractedHistory` (History.lean:62,349).

**Decoder.** `decode` is a fold of `decStep` over the log (Decode.lean:301–312). Only permutation entries are read. `stepF ℓ δ t` (Decode.lean:286) returns a `Shape` record (`st h p pw` or `sq h p`) and a function of the output. It recognises seeds (`rootAt`), consumes waiting scalars (`consume`, Decode.lean:190) and classifies the call as a squeeze, a work squeeze or a forced flush (`decodeAt`, Decode.lean:237). **The record depends only on the prefix and the input `t`, not on the answer.** This is exactly the issue-time record the split argument needs. `Known`, `known_of_set`, `duplex_read` and `seed_known` (Known.lean:92,98,373,471) prove that, without `Fail`, the decoder agrees with the run.

**Charging.** A trial is charged by a potential, not by a union over trials. Each record has the term `ind (D h) · gv`, the escape probability of its group conditioned on the challenges already in the log (`gv`, `gv1`, `term`, `termSum`, `pot`, Potential.lean:158–359). The potential is 1 on `Fail`. At each fresh query it rises in expectation by at most `εmax + failBound` (`step_ineqH`, `step_ineqF`, Step.lean:170,184). The new record's term is bounded through `esc_le_eps`, which is exactly where `Cert.group` enters (Potential.lean:123; `Cert`, Compile/Prog.lean:252; `esc`, Prog.lean:231). `εmax` bounds `2^-min(grindBits h,64) · C.ε h`.

`final_ineq` (Final.lean:685) shows the potential is ≥ 1 on every accepted run with a doomed boundary. It walks the run group by group (`group` at Final.lean:462, `move` at 498, `from_boundary` at 612). The engine `prEvent_romExperiment_le_of_logFreshStepBelow` (LoggedOracle.lean:480, built on `IsLazySampler` and `LazyFreshStepBound` in ToVCVio/Rom/Potential.lean:103,114) turns this into `romSound` (Sound.lean:197).

**Transfer to the RPM.** The steps are:

1. The statement model is `formal/Statement/RandomPermutation.lean`: a permutation lazily sampled on an edge list, with inverse queries (`lazyRandomPermutation`, line 76; `uniformAvoiding`, line 64).
2. `knowledgeSoundnessRpm` (LeanVMRpm.lean:258) removes coins (`rpmExperiment_le_det`, Rpm/Coins.lean:237).
3. It checks the verifier's duplex discipline (`duplex_postR`).
4. It applies `Common.keccak256_transfer2` (common/Common/Keccak.lean:160). This is indifferentiability of the sponge with a simulator, at cost `q²/2^508`, for **events of the game's output** only.
5. `romGame_le` (LeanVMRpm.lean:216) identifies the adversary's Keccak-256 evaluations with the transcript replay `keccakEvaluationsOfTranscript` (Extraction/Extractor.lean:816,837).

The permutation-versus-function step inside the transfer is `realGame_funGame_le` (common/Common/Indiff/Perm.lean:436), using `uniformAvoiding_rejection` (line 36) and `prEvent_uniform_mem_le` (line 100).

**Consequence for the split theorem.** The split theorem cannot ride on this transfer. Its event reads `U` and `V` through the test, and its hash answers are sponge paths over `V ∘ U` rather than an independent `H`. The ROM layer of leanVM is not reusable as a probability argument. **Its deterministic layer is:** decoder, `Fail`, `Known`, extraction, `xrun`, `esc`, and the group walk in `Final`.

## 2. The statement

The file below type-checks against the built `.lake` of leanvm-recursion. It was checked with `lean` on a hand-built `LEAN_PATH` under the 12 GB scope, with no lake call, and it imports only `RecursionStatement.Events`. It belongs in a new `RecursionStatement/Split.lean` next to `Ideal.lean`.

```lean
import RecursionStatement.Events
namespace Recursion.Split
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal
noncomputable section

inductive Half | u | v
  deriving DecidableEq
inductive HalfQuery where
  | fwd (i : Half) (x : KeccakState)
  | inv (i : Half) (y : KeccakState)
  deriving DecidableEq
abbrev SplitOracles := unifSpec + (HalfQuery →ₒ KeccakState)
abbrev Tables : Type := Equiv.Perm KeccakState × Equiv.Perm KeccakState
def Tables.ans (T : Tables) : HalfQuery → KeccakState
  | .fwd .u x => T.1 x | .fwd .v x => T.2 x | .inv .u y => T.1.symm y | .inv .v y => T.2.symm y
def Tables.perm (T : Tables) : KeccakState → KeccakState := fun s ↦ T.2 (T.1 s)
abbrev SplitLog : Type := List (HalfQuery × KeccakState)
def loggedSplit (T : Tables) : QueryImpl SplitOracles (StateT SplitLog ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => StateT.mk fun ℓ ↦ pure (T.ans q, ℓ ++ [(q, T.ans q)])
def halfCost : SplitOracles.Domain → ℕ | .inl _ => 0 | .inr _ => 1
abbrev SplitAdversary : Type := OracleComp SplitOracles (PublicInput × Proof)
def uniformTables : ProbComp Tables :=
  letI := SampleableType.ofFintype (Equiv.Perm KeccakState)
  do let U ← $ᵗ Equiv.Perm KeccakState; let V ← $ᵗ Equiv.Perm KeccakState; pure (U, V)
def splitExperiment (A : SplitAdversary) : ProbComp (Tables × (PublicInput × Proof) × SplitLog) := do
  let T ← uniformTables
  let (z, ℓ) ← (simulateQ (loggedSplit T) A).run []
  pure (T, z, ℓ)

-- the projection: whole edges at first completion, forward iff U then V both first learned forward
structure ProjState where
  us : List (KeccakState × KeccakState × Bool)
  vs : List (KeccakState × KeccakState × Bool)
  out : PermutationTranscript
def ProjState.addU (σ : ProjState) (x m : KeccakState) (fw : Bool) : ProjState :=
  if σ.us.any (fun e ↦ e.1 = x ∨ e.2.1 = m) then σ else
  match σ.vs.find? (·.1 = m) with
  | some (_, y, _) => ⟨(x, m, fw) :: σ.us, σ.vs, σ.out ++ [(.inverse y, x)]⟩
  | none => ⟨(x, m, fw) :: σ.us, σ.vs, σ.out⟩
def ProjState.addV (σ : ProjState) (m y : KeccakState) (fw : Bool) : ProjState :=
  if σ.vs.any (fun e ↦ e.1 = m ∨ e.2.1 = y) then σ else
  match σ.us.find? (·.2.1 = m) with
  | some (x, _, fu) => ⟨σ.us, (m, y, fw) :: σ.vs,
      σ.out ++ [if fu && fw then (.forward x, y) else (.inverse y, x)]⟩
  | none => ⟨σ.us, (m, y, fw) :: σ.vs, σ.out⟩
def ProjState.step (σ : ProjState) : HalfQuery × KeccakState → ProjState
  | (.fwd .u x, m) => σ.addU x m true | (.inv .u m, x) => σ.addU x m false
  | (.fwd .v m, y) => σ.addV m y true | (.inv .v y, m) => σ.addV m y false
def projectLog (ℓ : SplitLog) : PermutationTranscript := (ℓ.foldl ProjState.step ⟨[], [], []⟩).out
def splitListed (ℓ : SplitLog) : List Bytes := (keccakEvaluationsOfTranscript (projectLog ℓ)).map (·.1)

abbrev Key : Type := HalfQuery
structure GroupTest (P : VerifierProgram Bool) (w : ℕ) (δ : ℝ≥0∞) where
  D : Tables → List Ev → Prop
  keys : List Ev → Finset Key
  card_keys : ∀ h, P.Reachable h → Boundary h → (keys h).card ≤ w
  local_ : ∀ h, P.Reachable h → Boundary h → ∀ T T' : Tables, (∀ k ∈ keys h, T.ans k = T'.ans k) →
    ∀ h', h <+: h' → NoBnd h h' → (D T h' ↔ D T' h')
  sparse : ∀ (T : Tables) {h p}, P.Reachable h → Boundary h → P.after h = some p → D T h →
    (2⁻¹ : ℝ≥0∞) ^ min (grindBits h) 64 * esc (D T) h p ≤ δ

variable (prog : LeanIsaProgram) (input : PublicInput)
def LeavesDoomWith (D : List Ev → Prop) (hash : Bytes → Option Digest)
    (perm : KeccakState → Option KeccakState) (L : List Bytes) (π : Proof) (h h_e : List Ev) : Prop :=
  h_e <+: listedHistory prog input hash perm L π ∧ Boundary h ∧
    GroupEnd (programOf prog input) h h_e ∧ D h ∧ ¬ D h_e
def SplitEscape {w : ℕ} {δ : ℝ≥0∞} (G : GroupTest (programOf prog input) w δ) (T : Tables)
    (ℓ : SplitLog) (π : Proof) : Prop :=
  let hash : Bytes → Option Digest := fun x ↦ some (Id.run (keccak256With (fun s ↦ pure (T.perm s)) x))
  let perm : KeccakState → Option KeccakState := fun s ↦ some (T.perm s)
  Accepted prog input hash perm π ∧ ∃ h h_e, LeavesDoomWith prog input (G.D T) hash perm (splitListed ℓ) π h h_e

def v : ℕ := 12674
def ivBlocks (prog : LeanIsaProgram) : ℕ := 1 + (9 + 8 * (bytecodeWords prog).length) / 136
def eOrd (n : ℕ) : ℝ≥0∞ := 2 * n ^ 2 / (2 ^ 1600 - n) +
    2 ^ 1600 / (2 ^ 1600 - n) * ((3 * n ^ 2 + 2 * n) / 2 ^ 512 + (8 * n ^ 2 + n) / 2 ^ 256)
def eCouple (g M : ℕ) : ℝ≥0∞ := g * (2 * M / (2 ^ 1600 - M) + M / 2 ^ 576)

def SplitGroupEscape : Prop :=
  ∀ (prog : LeanIsaProgram) (w : ℕ) (δ : ℝ≥0∞) (A : SplitAdversary) (Q : ℕ),
    Common.QueryCostAtMost A halfCost Q →
    ∀ G : (input : PublicInput) → GroupTest (programOf prog input) w δ,
    let n := Q + 2 * ivBlocks prog + 2 * v
    let t := Q + v
    let g := v + 1
    let M := n + w + 2 * g + 2
    Pr{let r ← splitExperiment A}[SplitEscape prog r.2.1.1 (G r.2.1.1) r.1 r.2.2 r.2.1.2] ≤
      min 1 (t * δ + eOrd n + t * eCouple g M)
end
end Recursion.Split
```

**Choices and what is not expressed directly.**

- **Eager tables.** The tables are two eagerly drawn uniform `Equiv.Perm`s, not leanVM's lazy edge list. This is the paper's experiment verbatim, and the event can read `T` directly. The full verifier, the true hash and the features need no referee queries. The price is one generic lemma, eager ≡ lazy from a partial graph, which no repository has (§3, P1). A lazy statement in the style of `Rpm.runAdversaryThen` would need a referee that queries every boundary's batch. It would still need the same lemma inside the proof, for the private trial. Use `verifierQueries` (Errors.lean:36) instead of the literal `v`.
- **The test is a doom predicate on histories.** It is `D : Tables → List Ev → Prop` with one batch `keys h`, locality along the group, and sparsity through leanVM's `esc` with the work discount. The paper's class also lets a test read the full consumed states and the issuing address `x` (consolidated, F6). Neither can be stated for an event on the *listed history*, because `Ev` carries challenges, not states, and the history does not determine `x`. leanVM's guest test (Lemma 6) needs neither. The general tape-based class could be stated as a separate lemma about trials. The library statement should not carry it.
- **"Every consistent view" becomes "every pair of permutations `T`".** By `local_`, and by extending a consistent partial view to permutations (`exists_perm_extends`, common/Common/Model.lean:312), this equals F5's quantifier.
- **`esc` versus the paper's truncated test.** `esc` follows the group to its end, with no overflow cap at `g`. The paper's test stops at `g` states and calls overflow a miss. Requiring `esc ≤ δ` is the stronger hypothesis, so it is harmless for the guest. The proof uses `g` only for the length of groups inside accepted runs, at most `v` calls.
- **No completeness guard.** The event drops `WitnessEscape`'s `OpensColumns → CompleteAt`. It is still bounded, because an opening of an unlisted row aborts the listed run, whose history is then `[]`. The witness version follows by monotonicity.
- **Small conventions.**
  - `min 1` and ENNReal truncated subtraction handle "nonpositive denominator means one" automatically.
  - No `δ < 1` hypothesis is needed: for `δ ≥ 1` the bound is already ≥ `t·δ ≥ 1`.
  - `G` may depend on the program and the public input, like leanVM's `Seeds` family.
- **Not stated:** the ideal-mass variant, several proofs, and full-log listing.

**Interface for the R2/Lemma 6 item.** That item delivers `leanVmSplitTest prog : ∀ input, GroupTest (programOf prog input) (2^37) (2^-128)`. Its `D T h` is the substituted `leanVmDoom`, with segment 0 replaced by `T.1` and segment 1 by `T.2`. Its `keys h` is `{fwd u z_{q0i}, fwd v z_{q1i}}` over `csList`. A bridge lemma ties it to the concrete doom: at `T` with `T.perm = keccakF1600` segment-wise, `D T = (leanVmCert prog input).D` on reachable histories. That bridge belongs to that item, not here.

## 3. Proof plan

**Architecture.** Build the split experiment next to leanVM's development, in new files `Recursion/Split/*.lean`. The central device is a **derived log** `ℓ_d : Rom.Log`, built from the main transcript (prover log, then the referee's calls computed from `T` and the proof):

- **H entries** are the prover-replay evaluations (`keccakEvaluationsOfTranscript ∘ projectLog`) plus the IV. Each sits at the completion of its last block, the time of its last forward `V` answer.
- **F entries** are the forward-marked whole edges, at their completion.

Off the paper's flags, `ℓ_d` is a log without `Fail leanVmSeeds`. Then leanVM's decoder, `Known`, extraction and group walk apply to it **as they are**. The record charged at the issue of `U(x)` is `(stepF σ P (ℓ_d prefix at issue) δ x).1`. That is a function of the past, because completion-ordered prefixes contain only completed edges and the forward mark is decided at completion.

Completion order (not issue order) is what makes trial records measurable in the past. Two side effects:

- Referee F1 is repaired by construction: `predIn` only searches forward-marked F entries.
- F4 becomes one stability lemma: the record at issue equals the record leanVM's decoder assigns at completion.

| Paper step | Reuse as is | Generalize | New |
|---|---|---|---|
| Lemma 1, first-discovery order (flags 1, 2; forward marks along chains) | `TranscriptReplay.step` (Extractor.lean:816); path and padding facts in [Rpm/Paths.lean](Rpm/Paths.lean) (`padded_injective` :158, `unpad_eq_some_iff` :182, `cap_toRpm_iff` :59) | — | Flags on the split main transcript (~150); induction "chains from zero are forward-marked and strictly ordered" (~350) |
| Lemma 2, prefix recovery incl. straddled roots, F2, F3 | `pairRoot`, `predIn`, `straddleRoot`, `laneDigest`, `chunkAt` as pointer definitions; `extract_eq_of_openOne`, `extract_take_eq`, `length_extract` | — | `¬flags → ¬Fail σ ℓ_d`, one case per `BadH`/`BadF` clause (~500); `lookH ℓ_d = listedTable` (~250, needs "evaluation digest = Keccak over `T.perm`" for transcripts consistent with `T`, adapted from `transcriptHashes_eq_of_mem_support`'s proof in [Rpm/Extract.lean](Rpm/Extract.lean)) |
| Lemma 3, decoder and uniqueness of the record | `consume`, `settle`, `decodeAt`, `stepF`, `decode_ok` (Decode.lean:556), `Known`, `duplex_read`, `seed_known`; `xrun_of_run`, `answer_of_openPhase`; recursion's `accepted_mono`, `extractedHistory_mono` (Recursion/Rom/Mono.lean:121,182), `exists_groupEnd`, `reachable_extractedHistory` (Recursion/Escape.lean:126,286) | `Final.lean`: `walk`, `follow`, `Carried`, `group`, `move` from `C : Cert P` to `D : List Ev → Prop`. They use only `C.D`; `Cert.read/grind/commit` appear only in `move` at :532/:560/:586 for the doom-preservation conjunct, which moves to a separate lemma. Add `from_boundary_escape`: on a log without `Fail`, an accepted run whose extracted history has a group `h → h_e` with `D h ∧ ¬D h_e` has a record `κ ∈ (decode ℓ).kinds` with `1 ≤ term D ℓ κ` (~120 new, ~60 changed) | Listed run answered by `ℓ_d` (~250); issue-versus-completion stability via `extract_take_eq` plus the flag-2 fact (~250); IV calls give no record, so `t = Q + v` (~200); map a record to its trial index (~100) |
| Lemma 4, private trial and coupling | `sum_challengeOf_div`, `sum_capOf_div_le`, `sum_powOk_div_eq` (Encoding.lean:386); `gv_step` pattern; `uniformAvoiding_rejection`, `prEvent_uniform_mem_le` | — | **P1:** a uniform pair of `Equiv.Perm` conditioned on a partial graph equals lazy sampling of a deterministic query tree from that graph, by counting extensions, `(D−k)!` (~500). `hitT T κ x`: the group from a record on total `T`, and `term D ℓ_d κ = hitT` when the whole group is logged (~150). Per-trial coupling bound `≤ δ + g(2M/(D−M) + M/2^576)` (~800). Tape mass equals `esc` with work factor (~200) |
| Lemma 5, sum over trials and order error | `sum_badH_le`, `sum_badF_div_le` for the counting shapes | — | `Pr[flags] ≤ eOrd n` through P1 and a per-step union lemma modelled on `flag_step_le` (Indiff/Perm.lean:261) (~450); assembly `Pr ≤ Pr[flags] + Σ_i Pr[R_i ∧ H_i]` (~250); numerics (~100) |

**Fork change.** Only `Compile/Rom/Final.lean` changes, on a branch `zks/split` off `zks/recursion`. Predicted rebuild: 94 modules, 0.3 recorded CPU-hours (`leanvm-rebuild-cost.py` with `LeanVM.Protocol.Compile.Rom.Final`), plus a re-pin of `.lake/packages/lean-vm` in leanvm-recursion, seeded from the reference build. Copying the roughly 300 lines into our repository would avoid the fork, but it redoes their work. The generalization is natural upstream (`final_ineq` becomes the `C.D` instance). Nothing in `Log`, `Decode`, `Known`, `Extract`, `Potential` or `Step` needs to change. For comparison, touching `Potential` or `Log` would cost 152 or 156 modules.

**Generalize theirs, or build next to it?** Build next to it, and reduce to it through `ℓ_d`. Treating "one permutation as `U = id`" does not fit:

- leanVM's probabilistic layer is a ROM potential over an independent `H` and a random function `F`, followed by a transfer that only works for output events.
- The split theorem's probability lives in the RPM with sponge-path hashing, and its charge comes before the answer.

Their deterministic layer, which is most of their 6,700 lines, is reused unchanged through the derived log. That is the part worth not redoing.

## 4. Simplifications

**These keep the theorem.**

- **The derived-log embedding** above is the main saving. It turns most of the paper's Lemmas 2–3 into reuse, and defines the flags largely as `Fail` of the derived log plus three split-only flags. These are: middle collisions; inverse-`U` capacity matches; and digests completing between issue and completion that hit the issue's pointers. They keep the counting shapes of `sum_badH_le` and `sum_badF_div_le`.
- **Eager statement, lazy proof through one lemma P1.** This is cheaper than a lazy statement plus "extra private queries are invisible", which is the same lemma in another form.
- **Option (not recommended): two-sided random functions.** One could replace the lazy permutations by lazy two-sided random functions, with a flag at cost `≈ 2(n+M)²/2^1600` per leanVM's `realGame_funGame_le` pattern. This would remove every `D/(D−n)` factor. But it needs a two-table version of the flag machinery, it does not give an eager object, and the private-trial argument wants eager tables. I would not do it.

**Simulation `V = P ∘ U⁻¹`.** A private `U`, drawn as a single coin `$ᵗ Equiv.Perm` and answering `V(m) = P(U⁻¹ m)` and `V⁻¹(y) = U(P⁻¹ y)`, simulates the split oracles perfectly from leanVM's single `π`, at one `π` query per half query. It carries the result **only when the test reads one half**: `U` only, or symmetrically `V` only with a private `V`. In that case:

- `D_U` is a fixed predicate for each coin value.
- The proof would need two pieces: (i) the same `Final.lean` generalization, plus a Cert-free `romSound` variant with `esc_le_eps` replaced by sparsity (`Step.lean`, `Sound.lean`); and (ii) a lemma that the listing from the projected split log equals `keccakEvaluationsOfTranscript` of `B`'s `π`-transcript off a `≈ n²·2^-512` event. The simulator queries `π` at fresh uniform `x` that the adversary never learned.

It fails for the real test, which reads `U` at `z_{q0i}` and `V` at `z_{q1i}`. With `V(z) = π(U⁻¹ z)`, doom reads `π`, which leanVM's framework does not allow. Worse, the boundary case of the paper reappears: for a fixed `U`, `B_U` can commit a word containing `U(x_sq)` for its own future squeeze input. Ruling that out needs a hash-cycle flag at a `U` query the `π`-log never sees. That is the split log again. So simulation gives a strictly weaker theorem, listed below.

**Weaker options, which are not substitutes.**

- One-half tests via simulation, as above. About 2,000 lines, mostly reuse plus the listing equivalence. It does not cover the guest's doom.
- Forward-only `U` with both directions for `V`. This removes the inverse-`U` half of flag 2 and some Lemma 1 cases, roughly 10% of Lemmas 1–3. It loses the adversary's `U⁻¹`, which a real adversary has for twelve public rounds.
- A trial count of `n` instead of `t`, skipping the IV exclusion. This saves about 200 lines, but the leading term grows from `(Q+12674)δ` to `(Q + 2k + 2·12674)δ`.

## 5. Size, order, parallelism, risks

**Size.** About 5,400 new lines, plus about 180 changed lines in `Final.lean`:

| Part | Lines |
|---|---|
| Statement file | 200 |
| P1 and the per-step union lemma | 700 |
| Flags and `Pr[flags] ≤ eOrd` | 750 |
| Derived log, `¬Fail`, listing equality | 900 |
| Lemma 1 chain induction | 350 |
| Lemma 3 assembly (listed run on `ℓ_d`, stability, IV exclusion, index map) | 800 |
| `Final.lean` generalization | 180 |
| Trial: `hitT`, coupling, tape mass | 1,150 |
| Sum and numerics | 350 |
| Guest corollary with S3 constants | 150 |

**Order.**

1. Statement and the **interface file** `Recursion/Split/Interface.lean`. It holds the definitions of the main transcript, `ℓ_d`, the flags predicate, `Record i`, `hitT`, and the Theorem 1 inclusion as a `Prop`: `¬Flags → SplitEscape → ∃ i < t, Record i = some κ ∧ hitT T κ x_i`.
2. In parallel, two agents on disjoint files:
   - **A (probability):** `Recursion/Split/Lazy.lean` (P1), `Prob.lean` (`Pr[flags]`, per-trial coupling, tape mass), `Assemble.lean`. This only needs the interface definitions and, for the flag counts, the pointer-set sizes.
   - **B (deterministic):** the `Final.lean` generalization on `zks/split` first (one build on the Boat VM, seeded from `~/code/leanVM-fork`), then `Recursion/Split/Derived.lean` (`ℓ_d`, `¬Fail`, listing), `Chain.lean` (Lemma 1 induction), `Recover.lean` (Theorem 1 inclusion).
3. Assembly and the guest corollary, once the R2 item exists.

**Where Lean will be painful.**

- **P1 and the coupling.** These are VCVio distribution equalities over lazy `uniformAvoiding` samplers, with a joint coupling of a real group and an ideal tape across up to `g` steps. Write the coupling as a flagged sampler whose disagreement is a flag. That reuses the `permFlag` proof pattern instead of an explicit coupling measure.
- **`¬Fail` of the derived log.** Every `BadH` clause needs its matching pointer, timed at the issue of the right `U`, including the straddle case. This is case-heavy but mechanical.
- **Kernel cost.** `instFintypeKState` and `instFintypeDigest` must stay `local irreducible`, as in Log.lean. `Fintype (Equiv.Perm KeccakState)` must never be unfolded.

**Where the paper is thin.**

- *Lemma 5's IV exclusion* ("every later charged group descends from that seed") has no proof of the case where the prover runs other statements' duplex chains, so decoded outputs exist before the referee's IV. Off flag 2, a referee IV block input cannot match a decoded output's 9-lane capacity. That closes it, but the lemma should say so.
- *Lemma 3 step 4 and F4*, "install on completion using the issue snapshot", is right. The proof that nothing completing between issue and completion changes the record is only asserted. In Lean it is the stability lemma: `extract_take_eq` with root entries dated before the issue (Lemma 2.4), plus "no output in the interval has `a(y) = a(x)`" (flag 2 against its own and earlier `U` domains).
- *Lemma 4 step 1* conditions on "any positive-probability past including the prover's fixed coins". For referee slots that past includes the proof, which is fine. But `R_i` must be measurable in the past **as a function of the main transcript prefix**. With an issue-ordered derived log it would not be, because outputs and forward marks of pending edges lie in the future. The completion-ordered `ℓ_d` above is the formal fix. The paper's Lemma 3 snapshot is consistent with it.
- *The trial for a group whose `U(x)` was issued by the prover and whose `V` was completed by the referee* is covered (charged at the prover slot), but it is not mentioned.

I found no counterexample.
