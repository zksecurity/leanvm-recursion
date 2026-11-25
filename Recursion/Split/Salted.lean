/-
  Recursion.Split.Salted

  The split-permutation bound on the proof game's events for the salted verifier with a second
  public digest.
-/

import Recursion.Split.Theorem
import Recursion.SecondDigest.Duplex
import Recursion.SecondDigest.Cost
import Recursion.SecondDigest.Statements
import Recursion.Salted.Records
import RecursionStatement.SplitSaltedGuest
import Recursion.Seg.ProofTest
import Recursion.Seg.SecondDecide
import LeanVM.SaltedGuest.EndDecoder

/-!
# The split-permutation bound on the proof game's events for the salted verifier

`saltedSplitProofBound` proves `SaltedSplitProofBound` with the engine of `Recursion/Split/` at the
salted protocol:

* **the statements** are those of the verifier with a second public digest (`saltedStmts`:
  `leanVmSeeds₂`, `anyProgram₂`), whose seedings hash the guest's IV input, and the test family is
  the proof game's test at the tables (`saltedTest`, `Seg.proofTest₂`);
* **the hashing** answers the IV input by the digest of the salt's string, the seed, and every other
  input `x` by the digest of its keyed input under the seed (`saltedReading`): a message names the
  IV input if it is the salt's string and the payload if it is a keyed input under any key
  (`saltedNamed`), so the flags do not depend on the seed;
* **the referee** (`saltedReferee`) hashes the salt's string and runs, for each of the adversary's
  proofs, the verifier with a second public digest at the seed, with the keyed hash answered by the
  adversary's listed evaluations (`saltedDict_eq`);
* **the adversary's log** starts with the seed's calls and ends with the listing calls
  (`log_of_mem_support_seeded`): off the flags the list the log explains holds the adversary's list
  and has no collision, so a proof escape is a bad end of a group of its listed history
  (`Seg.proofEnd₂_of_event`), and `recover` gives a trial's hit;
* **the trials' records** read the seed off the log (`logSeed`, `saltedRec`): after the seed's
  calls it is the seed (`logSeed_eq`), and the adversary's forward `U` queries outside the salt's
  string come after them.

`saltBlocks_saltedGuest`: the salt's string of the salted guest has `493448` blocks.
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm LeanVM.Protocol.EndToEnd.Sound
open Recursion.Salted Recursion.SecondDigest
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The statements -/

/-- **The statements of the public inputs of two digests of `prog`** for the verifier with a
second public digest. -/
noncomputable abbrev saltedStmts (prog : LeanIsaProgram) : Stmts where
  X := Statement₂
  seeds := leanVmSeeds₂
  P := anyProgram₂
  In := PublicInput₂
  stmt input := (prog, input)
  program := programOf₂ prog
  iv := ivInput prog
  after_root input := after_stmtHistory₂ (prog, input)
  rootOk := rootOk_stmtHistory₂
  grindBits_root := grindBits_stmt₂
  root_eq := stmt₂_eq_of_prefix
  stmt_inj _ _ h := (Prod.mk.inj h).2
  offs_nil := rfl
  seed_iv _ := rfl
  seed_lanes _ _ := laneDigest_seedInput₂ _ _ _
  cost _ := costLE_leanVmProgram₂ _ _ _

variable (G : SaltedGuest)

/-! ## The salted hashing -/

theorem drop_keyedInput (σ : Digest) (x : Bytes) : (keyedInput σ x).drop 272 = x := by
  have hl : (digestBytes σ ++ List.replicate 240 (0 : UInt8)).length = 272 := by
    rw [List.length_append, digestBytes_length, List.length_replicate]
  rw [keyedInput, List.drop_left' hl]

theorem saltBlocks_eq (salt : Salt) : (saltString G salt).length / rate + 1 = saltBlocks G := by
  rw [saltString, List.length_append, digestBytes_length]
  rfl

open Classical in
/-- **The input a message names** under the salted hashing: the IV input for the salt's string,
the payload for a keyed input under any key, the message itself otherwise. -/
noncomputable def saltedNamed (salt : Salt) (m : Bytes) : Bytes :=
  if m = saltString G salt then ivInput G.program
  else if ∃ σ x, keyedInput σ x = m then m.drop 272 else m

theorem saltedNamed_saltString (salt : Salt) :
    saltedNamed G salt (saltString G salt) = ivInput G.program := by
  simp [saltedNamed]

theorem keyedInput_ne_saltString (salt σ : Digest) (x : Bytes) :
    keyedInput σ x ≠ saltString G salt :=
  fun h ↦ saltString_ne_keyedInput G.program salt σ x h.symm

theorem saltedNamed_keyed (salt σ : Digest) (x : Bytes) :
    saltedNamed G salt (keyedInput σ x) = x := by
  have h2 : ∃ σ' x', keyedInput σ' x' = keyedInput σ x := ⟨σ, x, rfl⟩
  simp only [saltedNamed, keyedInput_ne_saltString G salt σ x, h2, ↓reduceIte]
  exact drop_keyedInput σ x

/-- **The salted reading** of the main log under `seed`: the salt's string at the IV input, and a
message below the cut at its payload, if it is a keyed input under `seed`. -/
noncomputable abbrev saltedReading (salt seed : Digest) (cut : ℕ) : Reading :=
  hashReading (saltString G salt) (ivInput G.program) (keyedInput seed) (saltedNamed G salt)
    (saltedNamed_saltString G salt) cut

theorem read_saltedReading_iv {salt seed : Digest} {cut j : ℕ} {m : Bytes}
    (h : (saltedReading G salt seed cut).read j m = some (ivInput G.program)) :
    m = saltString G salt := by
  rcases (read_hashReading (fun x _ ↦ saltedNamed_keyed G salt seed x)).mp h with
    ⟨hm, -⟩ | ⟨-, -, hne, -⟩
  · exact hm
  · exact absurd rfl hne

theorem read_saltedReading_saltString (salt seed : Digest) (cut j : ℕ) :
    (saltedReading G salt seed cut).read j (saltString G salt) = some (ivInput G.program) := by
  simp [hashReading]

theorem read_saltedReading_cut (salt seed : Digest) (c c' j : ℕ) (m : Bytes) (h1 : j < c)
    (h2 : j < c') : (saltedReading G salt seed c).read j m =
      (saltedReading G salt seed c').read j m := by
  refine Option.ext fun x ↦ ?_
  show _ = some x ↔ _ = some x
  rw [read_hashReading (fun x _ ↦ saltedNamed_keyed G salt seed x),
    read_hashReading (fun x _ ↦ saltedNamed_keyed G salt seed x)]
  simp only [h1, h2, true_and]

/-! ## The listing -/

open Classical in
/-- The payload of a keyed input under `seed`, if the message is one. -/
noncomputable def keyedPayload (seed : Digest) (y : Bytes) : Option Bytes :=
  if ∃ x, keyedInput seed x = y then some (y.drop 272) else none

/-- **The listed inputs** under `seed`: the payloads of the Keccak-256 evaluations of the
whole-edge transcript whose messages are keyed inputs under `seed`. -/
noncomputable def saltedListed (seed : Digest) (ℓ : SplitLog) : List Bytes :=
  ((keccakEvaluationsOfTranscript (projectLog ℓ)).map (·.1)).filterMap (keyedPayload seed)

theorem keyedPayload_eq_some {seed : Digest} {y x : Bytes} :
    keyedPayload seed y = some x ↔ y = keyedInput seed x := by
  unfold keyedPayload
  split
  · rename_i h
    obtain ⟨x', rfl⟩ := h
    rw [drop_keyedInput, Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro h
      have := congrArg (List.drop 272) h
      rwa [drop_keyedInput, drop_keyedInput] at this
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    exact h ⟨x, rfl⟩

theorem mem_saltedListed {seed : Digest} {ℓ : SplitLog} {x : Bytes} :
    x ∈ saltedListed seed ℓ ↔
      keyedInput seed x ∈ (keccakEvaluationsOfTranscript (projectLog ℓ)).map (·.1) := by
  simp only [saltedListed, List.mem_filterMap, keyedPayload_eq_some]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro h; exact ⟨_, h, rfl⟩

/-- **The referee's hash under the seed is the keyed listed hash.** -/
theorem saltedDict_eq {T : Tables} {ℓA : SplitLog} (hc : Consistent T ℓA) (salt : Salt) :
    dictOf (ivInput G.program) keyedInput (splitSeed G T salt) ℓA =
      listedTable G.program (splitKeyedHash G T (splitSeed G T salt))
        (saltedListed (splitSeed G T salt) ℓA) := by
  set seed := splitSeed G T salt
  funext x
  simp only [dictOf, listedTable, listedAnswers, splitKeyedHash, List.mem_cons]
  by_cases hx : x = ivInput G.program
  · subst hx; simp
  · simp only [hx, ↓reduceIte, false_or, mem_saltedListed]
    rcases hl : lookupEvaluation (keccakEvaluationsOfTranscript (projectLog ℓA))
        (keyedInput seed x) with _ | d
    · simp only [lookupEvaluation, Option.map_eq_none_iff, List.find?_eq_none] at hl
      have : keyedInput seed x ∉ (keccakEvaluationsOfTranscript (projectLog ℓA)).map (·.1) := by
        simp only [List.mem_map, not_exists, not_and]
        intro p hp hpx
        exact hl p hp (by simp [hpx])
      simp [this]
    · simp only [lookupEvaluation, Option.map_eq_some_iff] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      have hpx : p.1 = keyedInput seed x := by simpa using List.find?_some hp
      have hmem := List.mem_of_find?_eq_some hp
      have : keyedInput seed x ∈ (keccakEvaluationsOfTranscript (projectLog ℓA)).map (·.1) :=
        List.mem_map.mpr ⟨p, hmem, hpx⟩
      simp only [this, ↓reduceIte, Option.some.injEq]
      have := eval_sound (projectLog_consistent hc) (m := p.1) (d := p.2) (by simpa using hmem)
      rw [← hpx, this]

/-! ## The referee -/

/-- **The salted referee**: the salt's string over the permutation, then, for each proof, the
verifier with a second public digest at the seed, with the keyed hash answered by the adversary's
listed evaluations. -/
def saltedReferee (salt : Salt) (out : SaltedOutput) (ℓA : SplitLog) : OracleComp PSpec Unit :=
  refereeP (saltString G salt) (fun d ↦ dictOf (ivInput G.program) keyedInput d ℓA)
    (fun d ↦ out.2.map fun z ↦
      (seedOf₂ G.program (saltedInput d z.1), programOf₂ G.program (saltedInput d z.1), z.2))

theorem isTotalQueryBound_saltedReferee (salt : Salt) (out : SaltedOutput) (ℓA : SplitLog) :
    IsTotalQueryBound (saltedReferee G salt out ℓA)
      (saltBlocks G + out.2.length * verifierQueries) := by
  rw [← saltBlocks_eq G salt]
  refine isTotalQueryBound_refereeP _ _ _ _ (fun d ↦ by simp) fun d v hv ↦ ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv
  have := isTotalQueryBound_leanVm₂ (bytecodeWords G.program)
    (publicInputDigest (saltedInput d z.1).first) (publicInputDigest (saltedInput d z.1).second)
    z.2
  rw [leanVmQueryBound_eq] at this
  exact this

/-! ## The seed's calls -/

theorem pcalls_keccak256With (f : KeccakState → KeccakState) (data : Bytes) :
    pcalls f (keccak256With (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s) data) =
        absorbCalls f (data.length / rate) (Vector.replicate 25 0) data ∧
      peval f (keccak256With (m := OracleComp PSpec) (fun s ↦ query (spec := PSpec) s) data) =
        Id.run (keccak256With (fun s ↦ pure (f s)) data) := by
  obtain ⟨h1, h2⟩ := pcalls_absorbWith f (data.length / rate) (Vector.replicate 25 0) data
  simp only [keccak256With]
  rw [pcalls_bind, peval_bind, h1, pcalls_pure, List.append_nil, peval_pure, h2]
  exact ⟨rfl, rfl⟩

/-- The half queries of Keccak-256 of `data` against the tables. -/
def keccakLog (T : Tables) (data : Bytes) : SplitLog :=
  (absorbCalls T.perm (data.length / rate) (Vector.replicate 25 0) data).flatMap (callHalves T)

/-- The seed's calls as half queries. -/
def seedLog (T : Tables) (salt : Salt) : SplitLog := keccakLog T (saltString G salt)

theorem length_seedLog (T : Tables) (salt : Salt) :
    (seedLog G T salt).length = 2 * saltBlocks G := by
  rw [seedLog, keccakLog, length_flatMap_callHalves, absorbCalls_length, saltBlocks_eq]

/-- **Keccak-256 as half queries against the tables**: the digest over `V ∘ U`, with the half
queries of its calls appended to the log. -/
theorem run_splitKeccak256 (T : Tables) (data : Bytes) (ℓ : SplitLog) :
    (simulateQ (loggedSplit T) (splitKeccak256 data)).run ℓ =
      pure (Id.run (keccak256With (fun s ↦ pure (T.perm s)) data), ℓ ++ keccakLog T data) := by
  rw [splitKeccak256, run_simulateQ_halfP, run_simulateQ_recordP]
  obtain ⟨h1, h2⟩ := pcalls_keccak256With T.perm data
  simp only [List.nil_append]
  rw [h1, h2]
  rfl

theorem queryCost_splitKeccak256 (data : Bytes) :
    Common.QueryCostAtMost (splitKeccak256 data) halfCost (2 * (data.length / rate + 1)) :=
  queryCost_simulateQ_halfP _ _ (isTotalQueryBound_keccak256With _)

/-- **The seed's calls against the tables**: the seed over `V ∘ U`, with their half queries
appended to the log. -/
theorem run_splitSeedCalls (T : Tables) (salt : Salt) (ℓ : SplitLog) :
    (simulateQ (loggedSplit T) (splitSeedCalls G salt)).run ℓ =
      pure (splitSeed G T salt, ℓ ++ seedLog G T salt) :=
  run_splitKeccak256 T _ ℓ

theorem queryCost_splitSeedCalls (salt : Salt) :
    Common.QueryCostAtMost (splitSeedCalls G salt) halfCost (2 * saltBlocks G) := by
  rw [← saltBlocks_eq G salt]
  exact queryCost_splitKeccak256 _

/-! ## The listing calls -/

/-- The half queries of the listing calls of `L` under `seed` against the tables. -/
def listingLog (T : Tables) (seed : Digest) (L : List Bytes) : SplitLog :=
  L.flatMap fun x ↦ keccakLog T (keyedInput seed x)

theorem run_listingCalls (T : Tables) (seed : Digest) :
    ∀ (L : List Bytes) (ℓ : SplitLog),
      (simulateQ (loggedSplit T) (listingCalls seed L)).run ℓ = pure ((), ℓ ++ listingLog T seed L)
  | [], ℓ => by simp [listingCalls, listingLog]
  | x :: L, ℓ => by
    unfold listingCalls
    rw [List.foldr_cons, simulateQ_bind, StateT.run_bind, run_splitKeccak256, pure_bind]
    have := run_listingCalls T seed L (ℓ ++ keccakLog T (keyedInput seed x))
    unfold listingCalls at this
    rw [this]
    simp [listingLog, List.append_assoc]

theorem length_keyedInput (seed : Digest) (x : Bytes) :
    (keyedInput seed x).length = 272 + x.length := by
  rw [keyedInput, List.length_append, List.length_append, digestBytes_length, List.length_replicate]

theorem queryCost_listingCalls (seed : Digest) :
    ∀ L : List Bytes, Common.QueryCostAtMost (listingCalls seed L) halfCost (2 * listingBlocks L)
  | [] => trivial
  | x :: L => by
    unfold listingCalls
    rw [List.foldr_cons, listingBlocks, List.map_cons, List.sum_cons, Nat.mul_add]
    have h1 := queryCost_splitKeccak256 (keyedInput seed x)
    rw [length_keyedInput] at h1
    exact h1.bind fun _ ↦ queryCost_listingCalls seed L

theorem consistent_keccakLog (T : Tables) (data : Bytes) : Consistent T (keccakLog T data) := by
  intro e he
  simp only [keccakLog, List.mem_flatMap, callHalves, List.mem_cons, List.not_mem_nil,
    or_false] at he
  obtain ⟨x, -, rfl | rfl⟩ := he <;> simp [Tables.ans, Tables.perm]

theorem halves_mem_keccakLog (T : Tables) (data : Bytes) {x : KeccakState}
    (hx : x ∈ absorbCalls T.perm (data.length / rate) (Vector.replicate 25 0) data) :
    (.fwd .u x, T.1 x) ∈ keccakLog T data ∧ (.fwd .v (T.1 x), T.perm x) ∈ keccakLog T data := by
  constructor <;> refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩ <;> simp [callHalves]

theorem consistent_listingLog (T : Tables) (seed : Digest) (L : List Bytes) :
    Consistent T (listingLog T seed L) := by
  intro e he
  obtain ⟨x, -, he⟩ := List.mem_flatMap.mp he
  exact consistent_keccakLog T _ e he

/-! ## The seeded adversary -/

/-- **The seeded adversary's half queries and its referee's**: the seed's calls, the adversary's
half queries and the listing calls, and twice the referee's calls, at most `Q + 4k`. -/
theorem queryCost_seededSplit (B : SaltedSplitAdversary) {Q : ℕ}
    (hB : ∀ salt seed, QueryCostThenAtMost (B salt seed) halfCost outputCost Q) (salt : Salt) :
    QueryCostThenAtMost (seededSplit G B salt) halfCost
      (fun z ↦ 2 * (saltBlocks G + z.2.length * verifierQueries)) (Q + 4 * saltBlocks G) := by
  have hinner : ∀ seed, QueryCostThenAtMost (do
      let out ← B salt seed
      listingCalls seed out.1
      pure out) halfCost (fun z ↦ 2 * (saltBlocks G + z.2.length * verifierQueries))
      (Q + 2 * saltBlocks G) := fun seed ↦ by
    refine QueryCostThenAtMost.bind_then (g := fun out ↦ outputCost out + 2 * saltBlocks G)
      ((hB salt seed).add_final (2 * saltBlocks G)) fun out ↦ ?_
    refine (QueryCostThenAtMost.bind_left (b := 2 * (saltBlocks G + out.2.length * verifierQueries))
      (queryCost_listingCalls seed out.1) fun _ ↦ le_rfl).mono (Nat.le_of_eq ?_)
    unfold outputCost
    ring
  have h := QueryCostThenAtMost.bind_left (queryCost_splitSeedCalls G salt) hinner
  unfold seededSplit
  exact h.mono (by omega)

/-- **The seeded adversary's run**: the seed's calls, then the adversary's run on the seed after
them, then the listing calls of its list. -/
theorem run_seededSplit (T : Tables) (B : SaltedSplitAdversary) (salt : Salt) (ℓ : SplitLog) :
    (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ =
      (fun y ↦ (y.1, y.2 ++ listingLog T (splitSeed G T salt) y.1.1)) <$>
        (simulateQ (loggedSplit T) (B salt (splitSeed G T salt))).run
          (ℓ ++ seedLog G T salt) := by
  rw [seededSplit, simulateQ_bind, StateT.run_bind, run_splitSeedCalls, pure_bind, simulateQ_bind,
    StateT.run_bind, map_eq_bind_pure_comp]
  congr 1
  funext y
  rw [simulateQ_bind, StateT.run_bind, run_listingCalls, pure_bind, simulateQ_pure,
    StateT.run_pure]
  rfl

/-- **The seeded adversary's runs**: its log is the seed's calls, then the adversary's half queries
on the seed, answered by the tables, then the listing calls of its list. -/
theorem log_of_mem_support_seeded (T : Tables) (B : SaltedSplitAdversary) {Q : ℕ}
    (hB : ∀ salt seed, QueryCostThenAtMost (B salt seed) halfCost outputCost Q) (salt : Salt)
    {z : SaltedOutput × SplitLog}
    (hz : z ∈ support ((simulateQ (loggedSplit T) (seededSplit G B salt)).run [])) :
    ∃ r, z.2 = seedLog G T salt ++ r ++ listingLog T (splitSeed G T salt) z.1.1 ∧
      Consistent T r := by
  rw [run_seededSplit, support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨r, hr, hcr, -⟩ := log_of_mem_support T (B salt (splitSeed G T salt)) Q
    (hB _ _).queryCostAtMost _ hy
  exact ⟨r, by rw [hr, List.nil_append], hcr⟩

theorem consistent_seedLog (T : Tables) (salt : Salt) : Consistent T (seedLog G T salt) :=
  consistent_keccakLog T _

theorem halves_mem_seedLog (T : Tables) (salt : Salt) {x : KeccakState}
    (hx : x ∈ absorbCalls T.perm ((saltString G salt).length / rate) (Vector.replicate 25 0)
      (saltString G salt)) :
    (.fwd .u x, T.1 x) ∈ seedLog G T salt ∧ (.fwd .v (T.1 x), T.perm x) ∈ seedLog G T salt :=
  halves_mem_keccakLog T _ hx

/-! ## The seed read off the log -/

/-- **The seed read off a log**: the digest of the salt's string among the Keccak-256 evaluations
of its whole-edge transcript. -/
noncomputable def logSeed (salt : Salt) (ℓ : SplitLog) : Digest :=
  (lookupEvaluation (keccakEvaluationsOfTranscript (projectLog ℓ)) (saltString G salt)).getD 0

/-- **After the seed's calls the log holds the seed**, off the flags. -/
theorem logSeed_eq {T : Tables} {L : SplitLog} {named : Bytes → Bytes} (hc : Consistent T L)
    (hf : ¬ Flags named L) (salt : Salt)
    (hcalls : ∀ y ∈ absorbCalls T.perm ((saltString G salt).length / rate)
      (Vector.replicate 25 0) (saltString G salt),
      (.fwd .u y, T.1 y) ∈ L ∧ (.fwd .v (T.1 y), T.perm y) ∈ L) :
    logSeed G salt L = splitSeed G T salt := by
  have hd := mem_evals_of_calls hc hf (saltString G salt) hcalls
  unfold logSeed
  rcases hl : lookupEvaluation (keccakEvaluationsOfTranscript (projectLog L))
      (saltString G salt) with _ | d'
  · simp only [lookupEvaluation, Option.map_eq_none_iff, List.find?_eq_none] at hl
    exact absurd (by simp) (hl _ hd)
  · simp only [lookupEvaluation, Option.map_eq_some_iff] at hl
    obtain ⟨p, hp', rfl⟩ := hl
    have hpx : p.1 = saltString G salt := by simpa using List.find?_some hp'
    have := eval_sound (projectLog_consistent hc) (m := p.1) (d := p.2)
      (by simpa using List.mem_of_find?_eq_some hp')
    rw [Option.getD_some, ← this, hpx]
    rfl

/-- **After the seed's calls the log holds the seed**, for a log that starts with them. -/
theorem logSeed_of_prefix {T : Tables} {L : SplitLog} {named : Bytes → Bytes}
    (hc : Consistent T L) (hf : ¬ Flags named L) (salt : Salt) (hpre : seedLog G T salt <+: L) :
    logSeed G salt L = splitSeed G T salt :=
  logSeed_eq G hc hf salt fun _ hy ↦
    ⟨hpre.subset (halves_mem_seedLog G T salt hy).1, hpre.subset (halves_mem_seedLog G T salt hy).2⟩

/-- **The salted record** of a forward `U` query, cut at `c`, the seed read off `ℓ₀`. -/
noncomputable def saltedRec (salt : Salt) (c : ℕ) (ℓ₀ : SplitLog) :
    SplitLog → KeccakState → Compile.Rom.Shape :=
  recAt leanVmSeeds₂ anyProgram₂ (saltedReading G salt (logSeed G salt ℓ₀) c)

/-! ## The inclusion -/

/-- The salted test family: the proof game's test at the tables. -/
noncomputable abbrev saltedTest : (i : PublicInput₂) →
    GroupTest (programOf₂ G.program i) (2 ^ 37) ((2 : ℝ≥0∞)⁻¹ ^ 128) :=
  Seg.proofTest₂ G.program

theorem two_inv_pow_lt_one : (2 : ℝ≥0∞)⁻¹ ^ 128 < 1 :=
  pow_lt_one₀ (by simp) (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two) (by norm_num)

/-- **A salted proof escape off the flags is a trial's hit**: at one of the adversary's forward
completions after the seed's calls, or at one of the referee's. -/
theorem recover_salted (T : Tables) (salt : Salt) {out : SaltedOutput} {ℓA : SplitLog}
    (hcA : Consistent T ℓA) (hpre : seedLog G T salt <+: ℓA)
    (hlist : ∀ e ∈ listingLog T (splitSeed G T salt) out.1, e ∈ ℓA)
    (hesc : SaltedProofEscape G salt T out)
    (hf : ¬ Flags (saltedNamed G salt) (mainLog T (saltedReferee G salt out ℓA) ℓA)) :
    StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
        (fun ℓ ↦ saltedRec G salt ℓ.length ℓ ℓ)) T 0 ℓA ∨
      StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
        (saltedRec G salt ℓA.length ℓA)) T ℓA.length
        (mainLog T (saltedReferee G salt out ℓA) ℓA) := by
  set seed := splitSeed G T salt
  set hash := splitKeyedHash G T seed
  set r := saltedReferee G salt out ℓA
  set L' := saltedListed seed ℓA
  obtain ⟨hcol, z, hz, hacc, hev⟩ := hesc
  set i := saltedInput seed z.1
  have hfA : ¬ Flags (saltedNamed G salt) ℓA := by
    have := flags_take hf ℓA.length
    simp only [mainLog] at this
    rwa [List.take_left] at this
  have hkb := saltBlocks_eq G salt
  have hcalls : refereeCalls T r =
      absorbCalls T.perm ((saltString G salt).length / rate) (Vector.replicate 25 0)
          (saltString G salt) ++
        (out.2.map fun z ↦ (seedOf₂ G.program (saltedInput seed z.1),
          programOf₂ G.program (saltedInput seed z.1), z.2)).flatMap fun v ↦
          verifyCalls (dictOf (ivInput G.program) keyedInput seed ℓA) T.perm
            (verifierComp v.1 v.2.1 v.2.2) :=
    refereeCalls_eq _ _ _ _
  have hdict := saltedDict_eq G hcA salt
  have hlook : lookH (derivedLog (saltedReading G salt seed ℓA.length) (mainLog T r ℓA)) =
      listedTable G.program hash L' :=
    (lookH_derivedLog_main hcA (saltedNamed_saltString G salt)
      (fun x _ ↦ saltedNamed_keyed G salt seed x)
      (fun x _ ↦ keyedInput_ne_saltString G salt seed x) hf
      (fun y hy ↦ by rw [hcalls]; exact List.mem_append_left _ hy)).trans hdict
  -- the log's list has no collision and holds the adversary's
  have hcol' : ¬ Collision G.program hash L' := by
    have := answersInj_lookH (noFail_derivedLog leanVmSeeds₂ rfl
      (saltedReading G salt seed ℓA.length) (consistent_mainLog hcA r) hf)
    rw [hlook] at this
    exact not_collision_of_answersInj this
  have hL : out.1 ⊆ L' := fun x hx ↦ by
    refine mem_saltedListed.mpr (List.mem_map.mpr ⟨_, mem_evals_of_calls hcA hfA _
      fun y hy ↦ ?_, rfl⟩)
    have h := halves_mem_keccakLog T (keyedInput seed x) hy
    exact ⟨hlist _ (List.mem_flatMap.mpr ⟨x, hx, h.1⟩),
      hlist _ (List.mem_flatMap.mpr ⟨x, hx, h.2⟩)⟩
  obtain ⟨h₁, h₂, hle, hbd, hge, hend⟩ := Seg.proofEnd₂_of_event G.program i T hL hcol' hacc hev
  have hseed : logSeed G salt ℓA = seed := logSeed_of_prefix G hcA hfA salt hpre
  refine recover (saltedStmts G.program) (saltedTest G) two_inv_pow_lt_one hcA
    (seededSecondDigest G.program i) i rfl rfl
    (Recursion.Rom.accepted_mono (fun _ _ h ↦ (listedAnswers_eq_some.mp h).2) (fun _ _ h ↦ h)
      hacc) hle hbd hge (Seg.proofTestD_boundary hbd)
    (fun hD ↦ hD ⟨h₁, h₂, List.prefix_refl _, hbd, hge, hge.2.1, hend⟩) r
    (fun x hx ↦ by
      rw [hcalls]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩)
      rw [hdict]
      exact hx)
    (duplexVm_verifierComp₂ _ _ _ z.2) (saltString G salt)
    (fun y hy ↦ halves_mem_mainLog T _ ℓA (by rw [hcalls]; exact List.mem_append_left _ hy))
    (saltedReading G salt seed)
    (fun c c' j m h1 h2 ↦ read_saltedReading_cut G salt seed c c' j m h1 h2)
    (fun _ _ _ h ↦ read_saltedReading_iv G h)
    (fun c j ↦ read_saltedReading_saltString G salt seed c j) hf hlook _ _
    (fun j x hj hget hnot ↦ ?_) (fun _ _ _ _ ↦ by rw [saltedRec, hseed])
  -- the adversary's records: a forward `U` query outside the salt's string is after its calls
  have hs2 : 2 * saltBlocks G ≤ j := by
    by_contra hlt
    rw [not_le] at hlt
    have hsl : j < (seedLog G T salt).length := by rw [length_seedLog]; exact hlt
    obtain ⟨t, rfl⟩ := hpre
    rw [List.getElem?_append_left hsl] at hget
    set calls := absorbCalls T.perm ((saltString G salt).length / rate)
      (Vector.replicate 25 0) (saltString G salt)
    have hcl : calls.length = saltBlocks G := by rw [absorbCalls_length, hkb]
    obtain ⟨c, hj | hj⟩ := Nat.even_or_odd' j
    · subst hj
      have := (getElem?_flatMap_callHalves T calls c (by omega)).1
      rw [show seedLog G T salt = calls.flatMap (callHalves T) from rfl, this] at hget
      simp only [Option.some.injEq, Prod.mk.injEq, HalfQuery.fwd.injEq, true_and] at hget
      exact hnot (hget.1 ▸ List.getElem_mem _)
    · subst hj
      have := (getElem?_flatMap_callHalves T calls c (by omega)).2
      rw [show seedLog G T salt = calls.flatMap (callHalves T) from rfl, this] at hget
      simp at hget
  have hpre' : seedLog G T salt <+: ℓA.take j := by
    obtain ⟨t, ht⟩ := hpre
    have := List.take_prefix_take_left (l := ℓA)
      (show (seedLog G T salt).length ≤ j by rw [length_seedLog]; exact hs2)
    rw [← ht, List.take_left] at this
    rwa [← ht]
  show recAt _ _ _ _ x = _
  rw [List.length_take, Nat.min_eq_left hj.le,
    logSeed_of_prefix G (hcA.take j) (flags_take hfA j) salt hpre']

/-! ## The bound -/

/-- **The split-permutation bound on the proof game's events for the salted verifier.** -/
theorem saltedSplitProofBound : SaltedSplitProofBound := by
  intro G B Q hB
  dsimp only
  refine le_min (prEvent_le_one _) ?_
  unfold saltedSplitExperiment
  refine prEvent_bind_le_of_forall_le _ _ _ fun salt ↦ ?_
  rw [prEvent_map]
  have hA := queryCost_seededSplit G B hB salt
  have hR := isTotalQueryBound_saltedReferee G salt
  have hev : Pr{let r ← splitExperiment (seededSplit G B salt)}[
        SaltedProofEscape G salt r.1 r.2.1] ≤
      Pr{let r ← splitExperiment (seededSplit G B salt)}[
        Flags (saltedNamed G salt) (mainLog r.1 (saltedReferee G salt r.2.1 r.2.2) r.2.2) ∨
        (StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
            (fun ℓ ↦ saltedRec G salt ℓ.length ℓ ℓ)) r.1 0 r.2.2 ∨
          StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
            (saltedRec G salt r.2.2.length r.2.2)) r.1 r.2.2.length
            (mainLog r.1 (saltedReferee G salt r.2.1 r.2.2) r.2.2))] := by
    rw [prEvent_splitExperiment, prEvent_splitExperiment]
    gcongr with T
    refine prEvent_mono_of_support _ _ _ fun z hz hE ↦ ?_
    obtain ⟨r, hr, hcr⟩ := log_of_mem_support_seeded G T B hB salt hz
    have hcA : Consistent T z.2 := fun e he ↦ by
      rw [hr] at he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact consistent_seedLog G T salt e he
        · exact hcr e he
      · exact consistent_listingLog T _ _ e he
    by_cases hf : Flags (saltedNamed G salt) (mainLog T (saltedReferee G salt z.1 z.2) z.2)
    · exact Or.inl hf
    exact Or.inr (recover_salted G T salt hcA
      (by rw [hr, List.append_assoc]; exact List.prefix_append _ _)
      (fun e he ↦ by rw [hr]; exact List.mem_append_right _ he) hE hf)
  have hF := flags_le (saltedNamed G salt) (seededSplit G B salt) _ _ hA (saltedReferee G salt) hR
  have hT := sum_ext_mainLog_trials_le (seededSplit G B salt) _ _ hA (saltedReferee G salt) hR []
    (anyTest (saltedStmts G.program) (saltedTest G)) (fun ℓ ↦ saltedRec G salt ℓ.length ℓ ℓ)
    (fun ℓA ↦ saltedRec G salt ℓA.length ℓA) (fun ℓ x ↦ recAt_shapeOk _ _ _ ℓ x)
    (fun ℓA ℓ x ↦ recAt_shapeOk _ _ _ ℓ x)
  simp only [List.length_nil, zero_add] at hT
  have hu : openU [] = 0 := by simp [openU, fwdUOuts]
  rw [hu, Nat.cast_zero, zero_mul, add_zero] at hT
  have hT' := prEvent_splitExperiment_le (seededSplit G B salt) (fun r ↦
    StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
        (fun ℓ ↦ saltedRec G salt ℓ.length ℓ ℓ)) r.1 0 r.2.2 ∨
      StepEv (TrialSteps (anyTest (saltedStmts G.program) (saltedTest G))
        (saltedRec G salt r.2.2.length r.2.2)) r.1 r.2.2.length
        (mainLog r.1 (saltedReferee G salt r.2.1 r.2.2) r.2.2)) _ hT
  refine hev.trans ((prEvent_or_le _ _ _).trans ((add_le_add hF hT').trans (le_of_eq ?_)))
  rw [mul_add, mul_div_assoc]
  exact (add_assoc _ _ _).symm

/-! ## The salted guest -/

theorem length_ivInput (prog : LeanIsaProgram) :
    (ivInput prog).length = 9 + 128 * 2 ^ prog.logSize := by
  have h9 : versionTag.length = 9 := by
    simp [versionTag]
    decide +kernel
  rw [ivInput, List.length_append, h9, Extraction.MerkleProofs.length_flatMap_kBytes,
    LeanVM.Rpm.bytecodeWords_length, ← Nat.mul_assoc]

/-- The salt's string of the salted guest has `493448` blocks. -/
theorem saltBlocks_saltedGuest : saltBlocks LeanVM.SaltedGuest.End.saltedGuest = 493448 := by
  rw [saltBlocks, show LeanVM.SaltedGuest.End.saltedGuest.program =
    LeanVM.SaltedGuest.guestProgram from rfl, length_ivInput, LeanVM.SaltedGuest.guest_logSize]
  norm_num

/-- **The split-permutation bound on the proof game's events for the salted guest.** -/
theorem guestSaltedSplitProofBound : GuestSaltedSplitProofBound := by
  intro B Q hB
  have h := saltedSplitProofBound LeanVM.SaltedGuest.End.saltedGuest B Q hB
  have hv : verifierQueries = 12674 := rfl
  have hk := saltBlocks_saltedGuest
  have hw : (2 : ℕ) ^ 37 = 137438953472 := by norm_num
  have e1 : Q + 4 * saltBlocks LeanVM.SaltedGuest.End.saltedGuest = Q + 1973792 := by omega
  have e2 : Q + 1973792 + 2 ^ 37 = Q + 137440927264 := by rw [Nat.add_assoc, hw]
  have e3 : Q + 1973792 + 2 ^ 37 + 2 * (verifierQueries + 1) + 2 = Q + 137440952616 := by
    rw [hw]; omega
  have e4 : verifierQueries + 1 = 12675 := by omega
  simp only [e1] at h
  rw [e3, e2, e4] at h
  exact h

end Recursion.Split
