/-
  Recursion.Split.Salted

  The split-permutation bound on group escapes for the salted verifier with a second public
  digest.
-/

import Recursion.Split.Theorem
import Recursion.SecondDigest.Duplex
import Recursion.SecondDigest.Cost
import Recursion.SecondDigest.Statements
import Recursion.Salted.Records
import RecursionStatement.SplitSalted
import Recursion.Seg.SecondDecide
import LeanVM.SaltedGuest.EndDecoder

/-!
# The split-permutation bound for the salted verifier

`SaltedSplitGroupEscape` is the engine of `Recursion/Split/` at the salted protocol:

* **the statements** are those of the verifier with a second public digest (`saltedStmts`:
  `leanVmSeeds₂`, `anyProgram₂`), whose seedings hash the guest's IV input;
* **the hashing** answers the IV input by the digest of the salt's string, the seed, and every other
  input `x` by the digest of its keyed input under the seed (`saltedReading`): a message names the
  IV input if it is the salt's string and the payload if it is a keyed input under any key
  (`saltedNamed`), so the flags do not depend on the seed;
* **the referee** (`saltedReferee`) hashes the salt's string and runs the verifier with a second
  public digest at the seed, with the keyed hash answered by the adversary's listed evaluations
  (`saltedDict_eq`);
* **the adversary's log** starts with the seed's calls (`run_seededSplit`); a trial at one of them
  is a block input of the salt's string, which `recover` excludes, so the adversary's trials are at
  its own `Q` queries after the `2k` of the seed;
* **the trials' records** read the seed off the log before the query (`logSeed`, `saltedRec`): after
  the seed's calls it is the seed (`logSeed_eq`).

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

/-- **The salted referee**: the salt's string over the permutation, then the verifier with a
second public digest at the seed, with the keyed hash answered by the adversary's listed
evaluations. -/
def saltedReferee (salt : Salt) (z : PublicInput × Proof) (ℓA : SplitLog) :
    OracleComp PSpec Unit :=
  refereeP (saltString G salt) (fun d ↦ dictOf (ivInput G.program) keyedInput d ℓA)
    (fun d ↦ (seedOf₂ G.program (saltedInput d z.1), programOf₂ G.program (saltedInput d z.1)))
    z.2

theorem isTotalQueryBound_saltedReferee (salt : Salt) (z : PublicInput × Proof)
    (ℓA : SplitLog) :
    IsTotalQueryBound (saltedReferee G salt z ℓA) (saltBlocks G + verifierQueries) := by
  rw [← saltBlocks_eq G salt]
  refine isTotalQueryBound_refereeP _ _ _ _ fun d ↦ ?_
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

/-- The seed's calls as half queries. -/
def seedLog (T : Tables) (salt : Salt) : SplitLog :=
  (absorbCalls T.perm ((saltString G salt).length / rate) (Vector.replicate 25 0)
    (saltString G salt)).flatMap (callHalves T)

theorem length_seedLog (T : Tables) (salt : Salt) :
    (seedLog G T salt).length = 2 * saltBlocks G := by
  rw [seedLog, length_flatMap_callHalves, absorbCalls_length, saltBlocks_eq]

/-- **The seed's calls against the tables**: the seed over `V ∘ U`, with their half queries
appended to the log. -/
theorem run_splitSeedCalls (T : Tables) (salt : Salt) (ℓ : SplitLog) :
    (simulateQ (loggedSplit T) (splitSeedCalls G salt)).run ℓ =
      pure (splitSeed G T salt, ℓ ++ seedLog G T salt) := by
  rw [splitSeedCalls, run_simulateQ_halfP, run_simulateQ_recordP]
  obtain ⟨h1, h2⟩ := pcalls_keccak256With T.perm (saltString G salt)
  simp only [List.nil_append]
  rw [h1, h2]
  rfl

theorem queryCost_splitSeedCalls (salt : Salt) :
    Common.QueryCostAtMost (splitSeedCalls G salt) halfCost (2 * saltBlocks G) := by
  rw [← saltBlocks_eq G salt]
  exact queryCost_simulateQ_halfP _ _ (isTotalQueryBound_keccak256With _)

theorem queryCost_seededSplit (B : SaltedSplitAdversary) {Q : ℕ}
    (hB : ∀ salt seed, Common.QueryCostAtMost (B salt seed) halfCost Q) (salt : Salt) :
    Common.QueryCostAtMost (seededSplit G B salt) halfCost (2 * saltBlocks G + Q) :=
  (queryCost_splitSeedCalls G salt).bind fun seed ↦ hB salt seed

/-- **The seeded adversary's runs**: its log is the seed's calls, then the adversary's at most `Q`
half queries on the seed, answered by the tables. -/
theorem log_of_mem_support_seeded (T : Tables) (B : SaltedSplitAdversary) {Q : ℕ}
    (hB : ∀ salt seed, Common.QueryCostAtMost (B salt seed) halfCost Q) (salt : Salt)
    {z : (PublicInput × Proof) × SplitLog}
    (hz : z ∈ support ((simulateQ (loggedSplit T) (seededSplit G B salt)).run [])) :
    ∃ r, z.2 = seedLog G T salt ++ r ∧ Consistent T r ∧ r.length ≤ Q := by
  rw [seededSplit, simulateQ_bind, StateT.run_bind, run_splitSeedCalls, pure_bind,
    List.nil_append] at hz
  exact log_of_mem_support T (B salt (splitSeed G T salt)) Q (hB _ _) _ hz

theorem consistent_seedLog (T : Tables) (salt : Salt) : Consistent T (seedLog G T salt) := by
  intro e he
  simp only [seedLog, List.mem_flatMap, callHalves, List.mem_cons, List.not_mem_nil,
    or_false] at he
  obtain ⟨x, -, rfl | rfl⟩ := he <;> simp [Tables.ans, Tables.perm]

theorem halves_mem_seedLog (T : Tables) (salt : Salt) {x : KeccakState}
    (hx : x ∈ absorbCalls T.perm ((saltString G salt).length / rate) (Vector.replicate 25 0)
      (saltString G salt)) :
    (.fwd .u x, T.1 x) ∈ seedLog G T salt ∧ (.fwd .v (T.1 x), T.perm x) ∈ seedLog G T salt := by
  constructor <;> refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩ <;> simp [callHalves]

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
  set s₀ := saltString G salt
  set n := s₀.length / rate
  let s := absSt T.perm n (Vector.replicate 25 0) s₀
  let x : ℕ → KeccakState := fun c ↦ blockInput (s c) (absBlk n s₀ c)
  have hxc : ∀ c ≤ n, x c ∈ absorbCalls T.perm n (Vector.replicate 25 0) s₀ := by
    intro c hc
    have hlen : c < (absorbCalls T.perm n (Vector.replicate 25 0) s₀).length := by
      rw [absorbCalls_length]; omega
    have he := absorbCalls_getElem T.perm n (Vector.replicate 25 0) s₀ c hlen
    rw [show x c = _ from he.symm]
    exact List.getElem_mem hlen
  obtain ⟨-, j, hj, -, -, hn⟩ := chain_paths hc hf s x n rfl (fun c _ ↦ rfl)
    (fun c _ ↦ cap8_blockInput _ _) (fun c hc ↦ mem_uDom_of_mem (hcalls _ (hxc c hc)).1)
    (fun c hc ↦ mem_vDom_of_mem (hcalls _ (hxc c hc)).2) n le_rfl
  have hbytes : chainBytes s x n = keccakPadded s₀ := by
    rw [← flatMap_absBlk]
    exact flatMap_congr' fun c _ ↦ blockBytes_blockInput _ (length_absBlk s₀ c)
  rw [hbytes] at hn
  have hp := (replayAt_suffix L (by omega : j + 1 ≤ L.length)).subset (newPath_mem hn)
  have hd := mem_evals_of_path hp (keccakUnpadded_padded s₀)
  unfold logSeed
  rcases hl : lookupEvaluation (keccakEvaluationsOfTranscript (projectLog L)) s₀ with _ | d'
  · simp only [lookupEvaluation, Option.map_eq_none_iff, List.find?_eq_none] at hl
    exact absurd (by simp) (hl _ hd)
  · simp only [lookupEvaluation, Option.map_eq_some_iff] at hl
    obtain ⟨p, hp', rfl⟩ := hl
    have hpx : p.1 = s₀ := by simpa using List.find?_some hp'
    have := eval_sound (projectLog_consistent hc) (m := p.1) (d := p.2)
      (by simpa using List.mem_of_find?_eq_some hp')
    rw [Option.getD_some, ← this, hpx]
    rfl

/-- **The salted record** of a forward `U` query, the seed read off the log before it. -/
noncomputable def saltedRec (salt : Salt) (c : ℕ) (ℓ : SplitLog) (x : KeccakState) :
    Compile.Rom.Shape :=
  recAt leanVmSeeds₂ anyProgram₂ (saltedReading G salt (logSeed G salt ℓ) c) ℓ x

/-- After the seed's calls the record under the seed is the salted record. -/
theorem trialAt_saltedRec {w : ℕ} {δ : ℝ≥0∞} {Gt : GroupTest anyProgram₂ w δ} {T : Tables}
    {L : SplitLog} {named : Bytes → Bytes} (hc : Consistent T L) (hf : ¬ Flags named L)
    (salt : Salt) (c p : ℕ) (hpre : seedLog G T salt <+: L.take p)
    (h : TrialAt Gt T (recAt leanVmSeeds₂ anyProgram₂
      (saltedReading G salt (splitSeed G T salt) c)) L p) :
    TrialAt Gt T (saltedRec G salt c) L p := by
  obtain ⟨x, a, he, hnew, hhit⟩ := h
  refine ⟨x, a, he, hnew, ?_⟩
  unfold saltedRec
  have hmem := fun y hy ↦ halves_mem_seedLog G T salt (x := y) hy
  rw [logSeed_eq G (hc.take p) (flags_take hf p) salt fun y hy ↦
    ⟨hpre.subset (hmem y hy).1, hpre.subset (hmem y hy).2⟩]
  exact hhit

/-! ## The inclusion -/

open Classical in
/-- **A salted split escape off the flags is a trial's hit**: at one of the adversary's half
queries after the seed's calls, or at the `U` query of one of the referee's calls after the salt's
string's. -/
theorem recover_salted {w : ℕ} {δ : ℝ≥0∞}
    (Gt : (input : PublicInput₂) → GroupTest (programOf₂ G.program input) w δ) (hδ : δ < 1)
    {T : Tables} (salt : Salt) {input : PublicInput} {π : Proof} {r : SplitLog}
    (hcr : Consistent T r) {Q : ℕ} (hQ : r.length ≤ Q)
    (hesc : SaltedSplitEscape G Gt salt input T (seedLog G T salt ++ r) π)
    (hf : ¬ Flags (saltedNamed G salt)
      (mainLog T (saltedReferee G salt (input, π) (seedLog G T salt ++ r))
        (seedLog G T salt ++ r))) :
    (∃ s ∈ Finset.Ico (2 * saltBlocks G) (2 * saltBlocks G + Q),
        TrialAt (anyTest (saltedStmts G.program) Gt) T (saltedRec G salt s)
          (seedLog G T salt ++ r) s) ∨
      ∃ c ∈ Finset.range verifierQueries,
        TrialAt (anyTest (saltedStmts G.program) Gt) T
          (saltedRec G salt (seedLog G T salt ++ r).length)
          (mainLog T (saltedReferee G salt (input, π) (seedLog G T salt ++ r))
            (seedLog G T salt ++ r))
          ((seedLog G T salt ++ r).length + 2 * (saltBlocks G + c)) := by
  set ℓA := seedLog G T salt ++ r with hℓA
  set seed := splitSeed G T salt
  set S := saltedStmts G.program
  set i := saltedInput seed input
  have hcA : Consistent T ℓA := fun e he ↦ by
    rcases List.mem_append.mp he with he | he
    · exact consistent_seedLog G T salt e he
    · exact hcr e he
  have hlen : ℓA.length ≤ 2 * saltBlocks G + Q := by
    rw [hℓA, List.length_append, length_seedLog]; omega
  obtain ⟨hacc, h, he, hpre, hbd, hge, hDh, hnDhe⟩ := hesc
  have hcalls : refereeCalls T (saltedReferee G salt (input, π) ℓA) =
      absorbCalls T.perm ((saltString G salt).length / rate) (Vector.replicate 25 0)
          (saltString G salt) ++
        verifyCalls (dictOf (ivInput G.program) keyedInput seed ℓA) T.perm
          (verifierComp (seedOf₂ G.program i) (programOf₂ G.program i) π) :=
    refereeCalls_eq _ _ _ _ _
  have hkb := saltBlocks_eq G salt
  have htot := pcalls_length_le T.perm _ _ (isTotalQueryBound_saltedReferee G salt (input, π) ℓA)
  rw [← refereeCalls_def, hcalls, List.length_append, absorbCalls_length, hkb] at htot
  have hdict := saltedDict_eq G hcA salt
  have hlook : lookH (derivedLog (saltedReading G salt seed ℓA.length)
      (mainLog T (saltedReferee G salt (input, π) ℓA) ℓA)) =
      listedTable G.program (splitKeyedHash G T seed) (saltedListed seed ℓA) :=
    (lookH_derivedLog_main hcA (saltedNamed_saltString G salt)
      (fun x _ ↦ saltedNamed_keyed G salt seed x)
      (fun x _ ↦ keyedInput_ne_saltString G salt seed x) hf
      (fun y hy ↦ by rw [hcalls]; exact List.mem_append_left _ hy)).trans hdict
  rcases recover S Gt hδ hcA hlen (seededSecondDigest G.program i) i rfl rfl hacc hpre hbd hge hDh
      hnDhe (saltedReferee G salt (input, π) ℓA) (saltString G salt) _ hcalls (by omega)
      (fun x hx ↦ by
        rw [hcalls, hdict]
        exact List.mem_append_right _ hx)
      (duplexVm_verifierComp₂ _ _ _ π) (saltedReading G salt seed)
      (fun c c' j m h1 h2 ↦ read_saltedReading_cut G salt seed c c' j m h1 h2)
      (fun _ _ _ h ↦ read_saltedReading_iv G h)
      (fun c j ↦ read_saltedReading_saltString G salt seed c j) hf hlook with
    ⟨s, hs, x, a, hget, hnot, ht⟩ | ⟨c, hc1, hc2, ht⟩
  · left
    -- the seed's calls are block inputs of the salt's string
    have hs2 : 2 * saltBlocks G ≤ s := by
      by_contra hlt
      rw [not_le] at hlt
      have hsl : s < (seedLog G T salt).length := by rw [length_seedLog]; exact hlt
      rw [hℓA, List.getElem?_append_left hsl] at hget
      set calls := absorbCalls T.perm ((saltString G salt).length / rate)
        (Vector.replicate 25 0) (saltString G salt)
      have hcl : calls.length = saltBlocks G := by rw [absorbCalls_length, hkb]
      obtain ⟨c, hj | hj⟩ := Nat.even_or_odd' s
      · subst hj
        have := (getElem?_flatMap_callHalves T calls c (by omega)).1
        rw [show seedLog G T salt = calls.flatMap (callHalves T) from rfl, this] at hget
        simp only [Option.some.injEq, Prod.mk.injEq, HalfQuery.fwd.injEq, true_and] at hget
        exact hnot (hget.1 ▸ List.getElem_mem _)
      · subst hj
        have := (getElem?_flatMap_callHalves T calls c (by omega)).2
        rw [show seedLog G T salt = calls.flatMap (callHalves T) from rfl, this] at hget
        simp at hget
    refine ⟨s, Finset.mem_Ico.mpr ⟨hs2, by omega⟩, ?_⟩
    have hfA : ¬ Flags (saltedNamed G salt) ℓA := by
      have := flags_take hf ℓA.length
      simp only [mainLog] at this
      rwa [List.take_left] at this
    have hpre' : seedLog G T salt <+: ℓA.take s := by
      have := List.take_prefix_take_left (l := ℓA)
        (show (seedLog G T salt).length ≤ s by rw [length_seedLog]; exact hs2)
      rw [hℓA] at this ⊢
      rwa [List.take_left] at this
    exact trialAt_saltedRec G hcA hfA salt s s hpre' ht
  · right
    rw [hkb] at hc1 hc2
    refine ⟨c - saltBlocks G, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show saltBlocks G + (c - saltBlocks G) = c by omega]
    have h1 : seedLog G T salt <+: ℓA := by rw [hℓA]; exact List.prefix_append _ _
    have h2 : ℓA <+: (mainLog T (saltedReferee G salt (input, π) ℓA) ℓA).take
        (ℓA.length + 2 * c) := by
      have := List.take_prefix_take_left (l := mainLog T (saltedReferee G salt (input, π) ℓA) ℓA)
        (show ℓA.length ≤ ℓA.length + 2 * c by omega)
      simp only [mainLog] at this ⊢
      rwa [List.take_left] at this
    exact trialAt_saltedRec G (consistent_mainLog hcA _) hf salt _ _ (h1.trans h2) ht

/-! ## The bound -/

/-- **The split-permutation bound on group escapes for the salted verifier.** -/
theorem saltedSplitGroupEscape : SaltedSplitGroupEscape := by
  intro G w δ B Q hB Gt
  refine le_min (prEvent_le_one _) ?_
  by_cases hδ : δ < 1
  swap
  · rw [not_lt] at hδ
    have h1 : (1 : ℝ≥0∞) ≤ ((Q + verifierQueries : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 1 ≤ Q + verifierQueries by unfold verifierQueries; omega)
    calc Pr{let r ← saltedSplitExperiment G B}[
          SaltedSplitEscape G Gt r.1 r.2.2.1.1 r.2.1 r.2.2.2 r.2.2.1.2]
        ≤ 1 := prEvent_le_one _
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ ((Q + verifierQueries : ℕ) : ℝ≥0∞) * δ := mul_le_mul' h1 hδ
      _ ≤ _ := le_add_right (le_add_right le_rfl)
  unfold saltedSplitExperiment
  refine prEvent_bind_le_of_forall_le _ _ _ fun salt ↦ ?_
  rw [prEvent_map]
  have hA := queryCost_seededSplit G B hB salt
  have hR := isTotalQueryBound_saltedReferee G salt
  have hm : 2 * saltBlocks G + Q + 2 * (saltBlocks G + verifierQueries) =
      Q + 4 * saltBlocks G + 2 * verifierQueries := by ring
  have hrec : ∀ c ℓ x, ShapeOk anyProgram₂ (saltedRec G salt c ℓ x) := fun c ℓ x ↦
    recAt_shapeOk _ _ _ ℓ x
  have hev : Pr{let r ← splitExperiment (seededSplit G B salt)}[
        SaltedSplitEscape G Gt salt r.2.1.1 r.1 r.2.2 r.2.1.2] ≤
      Pr{let r ← splitExperiment (seededSplit G B salt)}[
        Flags (saltedNamed G salt) (mainLog r.1 (saltedReferee G salt r.2.1 r.2.2) r.2.2) ∨
        ((∃ s ∈ Finset.Ico (2 * saltBlocks G) (2 * saltBlocks G + Q),
            TrialAt (anyTest (saltedStmts G.program) Gt) r.1 (saltedRec G salt s) r.2.2 s) ∨
          ∃ c ∈ Finset.range verifierQueries, TrialAt (anyTest (saltedStmts G.program) Gt) r.1
            (saltedRec G salt r.2.2.length) (mainLog r.1 (saltedReferee G salt r.2.1 r.2.2) r.2.2)
            (r.2.2.length + 2 * (saltBlocks G + c)))] := by
    rw [prEvent_splitExperiment, prEvent_splitExperiment]
    gcongr with T
    refine prEvent_mono_of_support _ _ _ fun z hz hE ↦ ?_
    obtain ⟨r, hr, hcr, hlr⟩ := log_of_mem_support_seeded G T B hB salt hz
    obtain ⟨⟨input, π⟩, ℓA⟩ := z
    dsimp only at hr
    subst hr
    by_cases hf : Flags (saltedNamed G salt)
        (mainLog T (saltedReferee G salt (input, π) (seedLog G T salt ++ r))
          (seedLog G T salt ++ r))
    · exact Or.inl hf
    · exact Or.inr (recover_salted G Gt hδ salt hcr hlr hE hf)
  refine hev.trans ((prEvent_or_le _ _ _).trans ((add_le_add
    (flags_le (saltedNamed G salt) _ _ hA (saltedReferee G salt) _ hR)
    ((prEvent_or_le _ _ _).trans (add_le_add
      (prEvent_exists_finset_le_card_mul _ _ _ fun s _ ↦
        trialAt_adversary_le _ _ hA (Q + 4 * saltBlocks G + 2 * verifierQueries) (by omega)
          (anyTest (saltedStmts G.program) Gt) (saltedRec G salt) hrec s)
      (prEvent_exists_finset_le_card_mul _ _ _ fun c _ ↦
        trialAt_referee_le _ _ hA (saltedReferee G salt) _ hR
          (anyTest (saltedStmts G.program) Gt) (saltedRec G salt) hrec
          (saltBlocks G + c))))).trans ?_))
  rw [hm, Nat.card_Ico, Nat.add_sub_cancel_left, Finset.card_range]
  apply le_of_eq
  push_cast
  ring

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

/-- **The split-permutation bound for the salted guest**, for a test family of the salted guest
with `w = 2^37` and `δ = 2^-128`. -/
theorem guestSaltedSplitGroupEscape
    (Gt : (input : PublicInput₂) →
      GroupTest (programOf₂ LeanVM.SaltedGuest.End.saltedGuest.program input) (2 ^ 37)
        ((2 : ℝ≥0∞)⁻¹ ^ 128))
    (B : SaltedSplitAdversary) (Q : ℕ)
    (hB : ∀ salt seed, Common.QueryCostAtMost (B salt seed) halfCost Q) :
    Pr{let r ← saltedSplitExperiment LeanVM.SaltedGuest.End.saltedGuest B}[
        SaltedSplitEscape LeanVM.SaltedGuest.End.saltedGuest Gt r.1 r.2.2.1.1 r.2.1 r.2.2.2
          r.2.2.1.2] ≤
      min 1 ((Q + 12674 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ 128 + eOrd (Q + 1999140) +
        (Q + 12674 : ℕ) * eCouple 12675 (Q + 137440977964)) := by
  have h := saltedSplitGroupEscape LeanVM.SaltedGuest.End.saltedGuest (2 ^ 37) _ B Q hB Gt
  have hv : verifierQueries = 12674 := rfl
  have hk := saltBlocks_saltedGuest
  have hw : (2 : ℕ) ^ 37 = 137438953472 := by norm_num
  have e1 : Q + verifierQueries = Q + 12674 := by omega
  have e2 : Q + 4 * saltBlocks LeanVM.SaltedGuest.End.saltedGuest + 2 * verifierQueries =
      Q + 1999140 := by omega
  have e3 : Q + 4 * saltBlocks LeanVM.SaltedGuest.End.saltedGuest + 2 * verifierQueries +
      2 ^ 37 + 2 * (verifierQueries + 1) + 2 = Q + 137440977964 := by
    rw [hw]; omega
  have e4 : verifierQueries + 1 = 12675 := by omega
  rw [e1, e3, e2, e4] at h
  exact h

/-- **The split-permutation bound for the doom for two digests at the two halves**, for the
salted guest. -/
theorem guestHalvesSaltedSplitEscape (B : SaltedSplitAdversary) (Q : ℕ)
    (hB : ∀ salt seed, Common.QueryCostAtMost (B salt seed) halfCost Q) :
    Pr{let r ← saltedSplitExperiment LeanVM.SaltedGuest.End.saltedGuest B}[
        SaltedSplitEscape LeanVM.SaltedGuest.End.saltedGuest
          (Seg.leanVmSplitTest₂ LeanVM.SaltedGuest.End.saltedGuest.program) r.1 r.2.2.1.1 r.2.1
          r.2.2.2 r.2.2.1.2] ≤
      min 1 ((Q + 12674 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ 128 + eOrd (Q + 1999140) +
        (Q + 12674 : ℕ) * eCouple 12675 (Q + 137440977964)) :=
  guestSaltedSplitGroupEscape _ B Q hB

end Recursion.Split
