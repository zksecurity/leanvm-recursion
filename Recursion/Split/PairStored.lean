/-
  Recursion.Split.PairStored

  The salted proof game against two halves as one computation that reads everything its event
  reads, and its bound against stored data about the halves.
-/

import Recursion.Split.PairLocal
import Recursion.Salted.Advice

/-!
# The salted proof game against stored data about the halves

**The game as one computation** (`pairGame G B`): a uniform salt, then, its half queries
recorded, the seeded adversary and the reads of the event: the seed's calls again, the keyed hash
of the listed inputs, each proof's listed verification (`readStage`), and then the keys of the
listed histories, read off the record (`keysOf`). Its outcome is the salt, the adversary's output
and the record. The event of an outcome (`PairWins`) is a salted proof escape at some pair that
answers the record; at the pair the computation runs against it is the salted proof escape there
(`pairWins_iff`), because the record holds every half query the escape reads
(`saltedProofEscape_congr`).
-/

namespace Recursion.Split

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom LeanVM.Rpm
open Recursion.Salted Recursion.SecondDigest Recursion.Advice
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

variable (G : SaltedGuest)

/-! ## The computation -/

/-- **The keyed hash from its digests**: the seed at the IV input, and the digest of a listed
input. -/
def hashOfDigests (seed : Digest) (L : List Bytes) (ds : List Digest) : Bytes → Option Digest :=
  fun x ↦ if x = ivInput G.program then some seed else (L.zip ds).lookup x

/-- **The listed verifications** of the proofs under the seed, with the hash `H`. -/
def verifications (seed : Digest) (out : SaltedOutput) (H : Bytes → Option Digest) :
    OracleComp PSpec Unit :=
  out.2.foldr (fun z r ↦ refereeRun H (seedOf₂ G.program (saltedInput seed z.1),
    programOf₂ G.program (saltedInput seed z.1), z.2) >>= fun _ ↦ r) (pure ())

/-- **The reads of the event after the adversary**: the seed's calls, the keyed hash of the listed
inputs, and each proof's verification with the hash the list explains. -/
def readStage (salt : Salt) (out : SaltedOutput) : OracleComp SplitOracles (Digest × List Digest) :=
  do
  let seed ← splitSeedCalls G salt
  let ds ← out.1.mapM fun x ↦ splitKeccak256 (keyedInput seed x)
  refereeR (verifications G seed out (listedTable G.program (hashOfDigests G seed out.1 ds) out.1))
  pure (seed, ds)

/-- The permutation over `V ∘ U` a record answers. -/
def permOf (ℓ : SplitLog) (s : KeccakState) : Option KeccakState := do
  let m ← Common.forwardLookup (uEdges ℓ) s
  Common.forwardLookup (vEdges ℓ) m

/-- **The keys of the listed histories**, read off the record `ℓ`. -/
noncomputable def keysOf (out : SaltedOutput) (r : Digest × List Digest)
    (ℓ : SplitLog) : List HalfQuery :=
  out.2.flatMap fun z ↦ (Seg.splitKeys G.program
    (listedHistory (seededSecondDigest G.program (saltedInput r.1 z.1))
      (hashOfDigests G r.1 out.1 r.2) (permOf ℓ) out.1 z.2)).toList

/-- Asking each of a list of half queries. -/
def askAll (qs : List HalfQuery) : OracleComp SplitOracles Unit :=
  qs.foldr (fun q r ↦ liftM (SplitOracles.query (.inr q)) >>= fun _ ↦ r) (pure ())

/-- **The game as one computation**: a uniform salt, then, recorded, the seeded adversary and the
reads of its event, then the keys of the listed histories. -/
noncomputable def pairGame (B : SaltedSplitAdversary) :
    OracleComp SplitOracles (Salt × SaltedOutput × SplitLog) := do
  let salt ← liftComp ($ᵗ Salt) SplitOracles
  let y ← (simulateQ logSplit (do
    let out ← seededSplit G B salt
    let r ← readStage G salt out
    pure (out, r))).run []
  let w ← (simulateQ logSplit (askAll (keysOf G y.1.1 y.1.2 y.2))).run y.2
  pure (salt, y.1.1, w.2)

/-- **The event of an outcome**: a salted proof escape at some pair that answers the record. -/
def PairWins (z : Salt × SaltedOutput × SplitLog) : Prop :=
  ∃ T ∈ ext z.2.2, SaltedProofEscape G z.1 T z.2.1

/-! ## Against the pair -/

/-- The digest of a keyed input over `V ∘ U`. -/
def keyedDigest (T : PermutationPair) (seed : Digest) (x : Bytes) : Digest :=
  Id.run (keccak256With (fun s ↦ pure (T.perm s)) (keyedInput seed x))

theorem run_mapM_splitKeccak256 (T : PermutationPair) (seed : Digest) :
    ∀ (L : List Bytes) (ℓ : SplitLog),
      (simulateQ (loggedSplit T) (L.mapM fun x ↦ splitKeccak256 (keyedInput seed x))).run ℓ =
        pure (L.map (keyedDigest T seed), ℓ ++ listingLog T seed L)
  | [], ℓ => by simp [listingLog]
  | x :: L, ℓ => by
    rw [List.mapM_cons]
    simp only [simulateQ_bind, StateT.run_bind, run_splitKeccak256, pure_bind,
      run_mapM_splitKeccak256 T seed L, simulateQ_pure, StateT.run_pure]
    simp [listingLog, keyedDigest, List.append_assoc]

/-- The hash of the listed verifications against the pair. -/
noncomputable def verifyHash (T : PermutationPair) (salt : Salt) (out : SaltedOutput) :
    Bytes → Option Digest :=
  listedTable G.program (hashOfDigests G (splitSeed G T salt) out.1
    (out.1.map (keyedDigest T (splitSeed G T salt)))) out.1

/-- **The reads after the adversary against the pair**: the seed and the digests, with the
seed's calls, the listing calls and the verifications' calls appended to the log. -/
theorem run_readStage (T : PermutationPair) (salt : Salt) (out : SaltedOutput) (ℓ : SplitLog) :
    (simulateQ (loggedSplit T) (readStage G salt out)).run ℓ =
      pure ((splitSeed G T salt, out.1.map (keyedDigest T (splitSeed G T salt))),
        ℓ ++ seedLog G T salt ++ listingLog T (splitSeed G T salt) out.1 ++
          refereeLog T (verifications G (splitSeed G T salt) out (verifyHash G T salt out))) := by
  simp only [readStage, simulateQ_bind, StateT.run_bind, run_splitSeedCalls, pure_bind,
    run_mapM_splitKeccak256, refereeR, run_simulateQ_halfP, simulateQ_pure, StateT.run_pure]
  rfl

theorem run_askAll (T : PermutationPair) :
    ∀ (qs : List HalfQuery) (ℓ : SplitLog),
      (simulateQ (loggedSplit T) (askAll qs)).run ℓ = pure ((), ℓ ++ qs.map fun q ↦ (q, T.ans q))
  | [], ℓ => by simp [askAll]
  | q :: qs, ℓ => by
    have := run_askAll T qs (ℓ ++ [(q, T.ans q)])
    unfold askAll at this ⊢
    rw [List.foldr_cons, run_simulateQ_query_bind, run_loggedSplit_half, pure_bind, this]
    simp

/-- **The record of the game against the pair**: the seeded adversary's log, the reads after it,
and the keys of the listed histories with their answers. -/
noncomputable def pairLog (T : PermutationPair) (salt : Salt) (out : SaltedOutput) (ℓA : SplitLog) :
    SplitLog :=
  let ℓ₁ := ℓA ++ seedLog G T salt ++ listingLog T (splitSeed G T salt) out.1 ++
    refereeLog T (verifications G (splitSeed G T salt) out (verifyHash G T salt out))
  ℓ₁ ++ (keysOf G out (splitSeed G T salt, out.1.map (keyedDigest T (splitSeed G T salt))) ℓ₁).map
    fun q ↦ (q, T.ans q)

/-- **The game against the pair**: a uniform salt, the seeded adversary's run, and the record. -/
theorem simulateQ_pairGame (T : PermutationPair) (B : SaltedSplitAdversary) :
    simulateQ (modelAnswers halvesAns T) (pairGame G B) =
      ($ᵗ Salt) >>= fun salt ↦ (simulateQ (loggedSplit T) (seededSplit G B salt)).run [] >>=
        fun y ↦ pure (salt, y.1, pairLog G T salt y.1 y.2) := by
  unfold pairGame
  rw [simulateQ_bind, QueryImpl.simulateQ_liftComp_left_eq_of_apply (modelAnswers halvesAns T)
    (fun n ↦ (unifSpec.query n : ProbComp (Fin (n + 1)))) (fun _ ↦ rfl), simulateQ_coins]
  refine bind_congr fun salt ↦ ?_
  rw [simulateQ_bind, simulateQ_logSplit]
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_logSplit, run_readStage,
    pure_bind, simulateQ_pure, StateT.run_pure, run_askAll]
  exact bind_congr fun y ↦ rfl

theorem lookup_zip_map {β : Type} (g : Bytes → β) :
    ∀ (L : List Bytes) (x : Bytes), x ∈ L → (L.zip (L.map g)).lookup x = some (g x)
  | [], _, h => absurd h List.not_mem_nil
  | a :: L, x, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hx : x = a
    · subst hx; simp
    · have : (x == a) = false := by simpa using hx
      rw [this]
      exact lookup_zip_map g L x ((List.mem_cons.mp h).resolve_left hx)

/-- **The digests answer as the keyed hash** at the listed inputs and the IV input. -/
theorem hashOfDigests_eq (T : PermutationPair) (seed : Digest) (L : List Bytes) :
    ∀ x ∈ ivInput G.program :: L,
      hashOfDigests G seed L (L.map (keyedDigest T seed)) x = splitKeyedHash G T seed x := by
  intro x hx
  unfold hashOfDigests splitKeyedHash
  split
  · rfl
  · rename_i hne
    rw [lookup_zip_map _ L x ((List.mem_cons.mp hx).resolve_left hne)]
    rfl

theorem verifyHash_eq (T : PermutationPair) (salt : Salt) (out : SaltedOutput) :
    verifyHash G T salt out =
      listedTable G.program (splitKeyedHash G T (splitSeed G T salt)) out.1 :=
  listedTable_congr (hashOfDigests_eq G T _ out.1)

/-- **The permutation a consistent record answers**, where it holds both halves of a call. -/
theorem permOf_eq {T : PermutationPair} {ℓ : SplitLog} (hc : Consistent T ℓ) {s : KeccakState}
    (hu : (.fwd .u s, T.1 s) ∈ ℓ) (hv : (.fwd .v (T.1 s), T.perm s) ∈ ℓ) :
    permOf ℓ s = some (T.perm s) := by
  have hT : T ∈ ext ℓ := mem_ext.mpr fun e he ↦ (hc e he).symm
  rw [ext, Finset.mem_product, mem_extP, mem_extP] at hT
  have h₁ : Common.forwardLookup (uEdges ℓ) s = some (T.1 s) := by
    rcases h : Common.forwardLookup (uEdges ℓ) s with _ | m
    · exact absurd (mem_uDom_of_mem hu) ((forwardLookup_eq_none_iff _ _).mp h)
    · have e := hT.1 _ (mem_of_forwardLookup h)
      simp only at e
      rw [e]
  have h₂ : Common.forwardLookup (vEdges ℓ) (T.1 s) = some (T.perm s) := by
    rcases h : Common.forwardLookup (vEdges ℓ) (T.1 s) with _ | y
    · exact absurd (mem_vDom_of_mem hv) ((forwardLookup_eq_none_iff _ _).mp h)
    · have e := hT.2 _ (mem_of_forwardLookup h)
      simp only at e
      rw [← e]
      rfl
  simp only [permOf, h₁, Option.bind_eq_bind, Option.bind_some, h₂]

theorem halves_mem_flatMap (T : PermutationPair) {cs : List KeccakState} {x : KeccakState}
    (hx : x ∈ cs) :
    (.fwd .u x, T.1 x) ∈ cs.flatMap (callHalves T) ∧
      (.fwd .v (T.1 x), T.perm x) ∈ cs.flatMap (callHalves T) :=
  ⟨List.mem_flatMap.mpr ⟨x, hx, by simp [callHalves]⟩,
    List.mem_flatMap.mpr ⟨x, hx, by simp [callHalves]⟩⟩

theorem refereeCalls_verifications (T : PermutationPair) (seed : Digest) (out : SaltedOutput)
    (H : Bytes → Option Digest) :
    refereeCalls T (verifications G seed out H) = out.2.flatMap fun z ↦
      verifyCalls H T.perm (verifierComp (seedOf₂ G.program (saltedInput seed z.1))
        (programOf₂ G.program (saltedInput seed z.1)) z.2) := by
  rw [refereeCalls_def, verifications, pcalls_foldr]
  exact List.flatMap_congr fun z _ ↦ pcalls_refereeRun _ _ _

/-- **The record holds every half query the escape reads.** -/
theorem reads_mem_pairLog (T : PermutationPair) (salt : Salt) (out : SaltedOutput) (ℓA : SplitLog)
    (hcA : Consistent T ℓA) :
    Consistent T (pairLog G T salt out ℓA) ∧
      ∀ q ∈ escapeReads G T salt out, (q, T.ans q) ∈ pairLog G T salt out ℓA := by
  set seed := splitSeed G T salt
  set ℓ₁ := ℓA ++ seedLog G T salt ++ listingLog T seed out.1 ++
    refereeLog T (verifications G seed out (verifyHash G T salt out))
  have hc₁ : Consistent T ℓ₁ := by
    intro e he
    simp only [ℓ₁, List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact hcA e he
    · exact consistent_seedLog G T salt e he
    · exact consistent_listingLog T _ _ e he
    · exact consistent_refereeLog T _ e he
  have hpl : pairLog G T salt out ℓA =
      ℓ₁ ++ (keysOf G out (seed, out.1.map (keyedDigest T seed)) ℓ₁).map fun q ↦ (q, T.ans q) :=
    rfl
  have hcalls : ∀ x ∈ escapeCalls G T salt out,
      (.fwd .u x, T.1 x) ∈ ℓ₁ ∧ (.fwd .v (T.1 x), T.perm x) ∈ ℓ₁ := by
    intro x hx
    simp only [escapeCalls, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · have h := halves_mem_flatMap T hx
      exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h.1)),
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h.2))⟩
    · have h := halves_mem_flatMap T hx
      rw [List.flatMap_assoc] at h
      exact ⟨List.mem_append_left _ (List.mem_append_right _ h.1),
        List.mem_append_left _ (List.mem_append_right _ h.2)⟩
    · have hx' : x ∈ refereeCalls T (verifications G seed out (verifyHash G T salt out)) := by
        rw [refereeCalls_verifications, verifyHash_eq]; exact hx
      have h := halves_mem_flatMap T hx'
      exact ⟨List.mem_append_right _ h.1, List.mem_append_right _ h.2⟩
  have hkeys : keysOf G out (seed, out.1.map (keyedDigest T seed)) ℓ₁ = out.2.flatMap fun z ↦
      (Seg.splitKeys G.program (listedHistory (seededSecondDigest G.program (saltedInput seed z.1))
        (splitKeyedHash G T seed) (splitPerm T) out.1 z.2)).toList := by
    refine List.flatMap_congr fun z hz ↦ ?_
    congr 2
    refine listedHistory_congrOf ⟨hashOfDigests_eq G T seed out.1, fun t ht ↦ ?_⟩
    rcases t with x | s
    · rfl
    · simp only [answersImpl, splitPerm]
      have hs : s ∈ escapeCalls G T salt out := by
        simp only [escapeCalls, List.mem_append]
        refine Or.inr (List.mem_flatMap.mpr ⟨z, hz, ?_⟩)
        simp only [verifyCalls, List.mem_filterMap]
        exact ⟨.inr s, ht, rfl⟩
      exact permOf_eq hc₁ (hcalls s hs).1 (hcalls s hs).2
  refine ⟨?_, fun q hq ↦ ?_⟩
  · intro e he
    rw [hpl, List.mem_append] at he
    rcases he with he | he
    · exact hc₁ e he
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp he
      rfl
  · rw [hpl]
    simp only [escapeReads, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨x, hx, hq⟩ := List.mem_flatMap.mp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have hc := hcalls x hx
      rcases hq with rfl | rfl
      · have : T.ans (.fwd .u x) = T.1 x := rfl
        rw [this]; exact List.mem_append_left _ hc.1
      · have : T.ans (.fwd .v (T.1 x)) = T.perm x := rfl
        rw [this]; exact List.mem_append_left _ hc.2
    · refine List.mem_append_right _ (List.mem_map.mpr ⟨q, ?_, rfl⟩)
      rw [hkeys]
      exact hq

/-- **The event of the game against the pair is the salted proof escape there.** -/
theorem pairWins_iff (T : PermutationPair) (B : SaltedSplitAdversary) {Q : ℕ}
    (hB : ∀ salt seed, QueryCostThenAtMost (B salt seed) halfCost outputCost Q)
    {z : Salt × SaltedOutput × SplitLog}
    (hz : z ∈ support (simulateQ (modelAnswers halvesAns T) (pairGame G B))) :
    PairWins G z ↔ SaltedProofEscape G z.1 T z.2.1 := by
  rw [simulateQ_pairGame, mem_support_bind_iff] at hz
  obtain ⟨salt, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨r, hr, hcr⟩ := log_of_mem_support_seeded G T B hB salt hy
  have hcA : Consistent T y.2 := by
    intro e he
    rw [hr] at he
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · exact consistent_seedLog G T salt e he
    · exact hcr e he
    · exact consistent_listingLog T _ _ e he
  obtain ⟨hc, hmem⟩ := reads_mem_pairLog G T salt y.1 y.2 hcA
  constructor
  · rintro ⟨T', hT', hE⟩
    refine (saltedProofEscape_congr G salt y.1 fun q hq ↦ ?_).mp hE
    have := mem_ext.mp hT' _ (hmem q hq)
    exact this
  · intro hE
    exact ⟨T, mem_ext.mpr fun e he ↦ (hc e he).symm, hE⟩

/-! ## The game's half queries -/

theorem queryCost_liftComp_split {α : Type} (X : ProbComp α) :
    Common.QueryCostAtMost (liftComp X SplitOracles) halfCost 0 :=
  Common.isWeightBound_simulateQ _ (fun _ ↦ 0) _
    (fun t ↦ Common.isWeightBound_query (spec := SplitOracles) halfCost (.inl t)) (cost_zero X)

theorem queryCost_logSplit_step (t : SplitOracles.Domain) (ℓ : SplitLog) :
    Common.QueryCostAtMost ((logSplit t).run ℓ) halfCost (halfCost t) := by
  rcases t with n | q
  · show Common.QueryCostAtMost (liftM (SplitOracles.query (.inl n)) >>= fun a ↦ pure (a, ℓ))
      halfCost 0
    exact (Common.isWeightBound_query_bind_iff _ _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · show Common.QueryCostAtMost
      ((liftM (SplitOracles.query (.inr q)) : OracleComp SplitOracles KeccakState) >>=
        fun a : KeccakState ↦ pure (a, ℓ ++ [(q, a)])) halfCost 1
    exact (Common.isWeightBound_query_bind_iff _ _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩

theorem queryCost_run_logSplit {β : Type} {f : β → ℕ} {X : OracleComp SplitOracles β} {Q : ℕ}
    (h : QueryCostThenAtMost X halfCost f Q) (ℓ : SplitLog) :
    QueryCostThenAtMost ((simulateQ logSplit X).run ℓ) halfCost (fun z ↦ f z.1) Q :=
  QueryCostThenAtMost.run_simulateQ logSplit queryCost_logSplit_step h ℓ

theorem queryCost_askAll : ∀ qs : List HalfQuery,
    Common.QueryCostAtMost (askAll qs) halfCost qs.length
  | [] => trivial
  | q :: qs => by
    unfold askAll
    rw [List.foldr_cons]
    exact (Common.isWeightBound_query_bind_iff _ _ _ _).mpr ⟨by simp [halfCost],
      fun _ ↦ by
        have := queryCost_askAll qs
        unfold askAll at this
        simpa [halfCost] using this⟩

theorem queryCost_mapM_splitKeccak256 (seed : Digest) : ∀ L : List Bytes,
    Common.QueryCostAtMost (L.mapM fun x ↦ splitKeccak256 (keyedInput seed x)) halfCost
      (2 * listingBlocks L)
  | [] => trivial
  | x :: L => by
    rw [List.mapM_cons, listingBlocks, List.map_cons, List.sum_cons, Nat.mul_add,
      show 2 * (L.map fun x ↦ (272 + x.length) / 136 + 1).sum = 2 * listingBlocks L + 0 by rfl]
    have h1 := queryCost_splitKeccak256 (keyedInput seed x)
    rw [length_keyedInput] at h1
    exact h1.bind fun _ ↦ (queryCost_mapM_splitKeccak256 seed L).bind fun _ ↦ trivial

theorem isTotalQueryBound_verifications (seed : Digest) (out : SaltedOutput)
    (H : Bytes → Option Digest) :
    IsTotalQueryBound (verifications G seed out H) (out.2.length * verifierQueries) := by
  rw [verifications, ← List.length_map (f := fun z : PublicInput × Proof ↦
    (seedOf₂ G.program (saltedInput seed z.1), programOf₂ G.program (saltedInput seed z.1), z.2))]
  rw [show (out.2.foldr (fun z r ↦ refereeRun H (seedOf₂ G.program (saltedInput seed z.1),
      programOf₂ G.program (saltedInput seed z.1), z.2) >>= fun _ ↦ r) (pure ())) =
      ((out.2.map fun z : PublicInput × Proof ↦ (seedOf₂ G.program (saltedInput seed z.1),
        programOf₂ G.program (saltedInput seed z.1), z.2)).foldr
          (fun v r ↦ refereeRun H v >>= fun _ ↦ r) (pure ())) by rw [List.foldr_map]]
  refine isTotalQueryBound_foldr _ _ _ fun v hv ↦ ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv
  rw [refereeRun_eq, show verifierQueries = verifierQueries + 0 from rfl]
  refine isTotalQueryBound_bind (isTotalQueryBound_refImpl _ _ _ ?_) fun _ ↦ trivial
  have := isTotalQueryBound_leanVm₂ (bytecodeWords G.program)
    (publicInputDigest (saltedInput seed z.1).first)
    (publicInputDigest (saltedInput seed z.1).second) z.2
  rw [leanVmQueryBound_eq] at this
  exact this

theorem queryCost_readStage (salt : Salt) (out : SaltedOutput) :
    Common.QueryCostAtMost (readStage G salt out) halfCost
      (2 * saltBlocks G + (2 * listingBlocks out.1 + (2 * (out.2.length * verifierQueries) + 0))) :=
  (queryCost_splitSeedCalls G salt).bind fun seed ↦ (queryCost_mapM_splitKeccak256 seed _).bind
    fun _ ↦ (queryCost_simulateQ_halfP _ _ (isTotalQueryBound_verifications G _ _ _)).bind
      fun _ ↦ trivial

theorem length_keysOf_le (out : SaltedOutput) (r : Digest × List Digest) (ℓ : SplitLog) :
    (keysOf G out r ℓ).length ≤ out.2.length * 2 ^ 37 := by
  unfold keysOf
  rw [List.length_flatMap]
  calc (out.2.map fun z ↦ (Seg.splitKeys G.program _).toList.length).sum
      ≤ (out.2.map fun _ ↦ 2 ^ 37).sum := List.sum_le_sum fun z _ ↦ by
          rw [Finset.length_toList]; exact Seg.splitKeys_card_le _ _
    _ = out.2.length * 2 ^ 37 := by simp

/-- **The game makes at most `4k + (2^23 + 2) Q` half queries**, for an adversary whose half
queries and the cost of its output are together at most `Q`. -/
theorem queryCost_pairGame (B : SaltedSplitAdversary) {Q : ℕ}
    (hB : ∀ salt seed, QueryCostThenAtMost (B salt seed) halfCost outputCost Q) :
    Common.QueryCostAtMost (pairGame G B) halfCost (4 * saltBlocks G + (2 ^ 23 + 2) * Q) := by
  set k := saltBlocks G
  set c := 2 ^ 23 + 2
  have hc : 1 ≤ c := by simp [c]
  have hX : ∀ salt, QueryCostThenAtMost (do
      let out ← seededSplit G B salt
      let r ← readStage G salt out
      pure (out, r)) halfCost (fun y ↦ y.1.2.length * 2 ^ 37) (2 * k + (c * Q + 2 * k)) := by
    intro salt
    unfold seededSplit
    simp only [bind_assoc, pure_bind]
    refine QueryCostThenAtMost.bind_left (queryCost_splitSeedCalls G salt) fun seed ↦ ?_
    refine QueryCostThenAtMost.bind_then (g := fun out ↦ c * outputCost out + 2 * k)
      (((hB salt seed).mul_final hc).add_final (2 * k)) fun out ↦ ?_
    refine (QueryCostThenAtMost.bind_left (queryCost_listingCalls seed out.1) fun _ ↦
      QueryCostThenAtMost.bind_left (queryCost_readStage G salt out)
        (b := out.2.length * 2 ^ 37) fun _ ↦ le_rfl).mono ?_
    have hv : verifierQueries = 12674 := rfl
    simp only [outputCost, hv, c]
    omega
  have hrest : ∀ salt : Salt, Common.QueryCostAtMost (do
      let y ← (simulateQ logSplit (do
        let out ← seededSplit G B salt
        let r ← readStage G salt out
        pure (out, r))).run []
      let w ← (simulateQ logSplit (askAll (keysOf G y.1.1 y.1.2 y.2))).run y.2
      pure (salt, y.1.1, w.2)) halfCost (2 * k + (c * Q + 2 * k)) := fun salt ↦ by
    refine (queryCost_run_logSplit (hX salt) []).bind fun y ↦ ?_
    have h := (queryCost_askAll (keysOf G y.1.1 y.1.2 y.2)).mono (length_keysOf_le G _ _ _)
    have h' := queryCost_run_logSplit
      (QueryCostThenAtMost.of_queryCostAtMost (f := fun _ ↦ 0) h fun _ ↦ le_rfl) y.2
    have h₃ := QueryCostThenAtMost.bind (k := fun w ↦ (pure (salt, y.1.1, w.2) :
      OracleComp SplitOracles (Salt × SaltedOutput × SplitLog))) h' fun _ ↦ trivial
    exact h₃.mono (by simp)
  unfold pairGame
  exact ((queryCost_liftComp_split _).bind hrest).mono (by omega)

/-! ## From preset edges -/

/-- **On the completions of the preset edges, the seeded simulation of the preset edges has the
seeded adversary's output law.** -/
theorem prEvent_seededSplit_presetSim (B : SaltedSplitAdversary) (salt : Salt) {ℓ₀ : SplitLog}
    {T : PermutationPair} (hT : T ∈ ext ℓ₀) (p : SaltedOutput → Prop) (ℓ ℓ' : SplitLog) :
    Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run ℓ}[p z.1] =
      Pr{let z ← (simulateQ (loggedSplit T)
        (seededSplit G (fun salt seed ↦ presetSim ℓ₀ (B salt seed)) salt)).run ℓ'}[p z.1] := by
  rw [run_seededSplit, run_seededSplit, prEvent_map, prEvent_map]
  exact (prEvent_presetSim ℓ₀ hT (fun y ↦ p y) _ _ _).symm

/-- **A salt among a list of digests** has probability at most the list's length times `2^-256`. -/
theorem prEvent_salt_mem_le (D : List Digest) :
    Pr{let salt ← $ᵗ Salt}[salt ∈ D] ≤ D.length * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  classical
  rw [SampleableType.prEvent_uniformSample, card_digest]
  have hc : (Finset.univ.filter fun salt : Salt ↦ salt ∈ D).card ≤ D.length :=
    (Finset.card_le_card fun salt hs ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hs).2).trans
      (List.toFinset_card_le D)
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  gcongr

/-- **The seeded adversary's run on a uniform salt** against the pair. -/
noncomputable def saltedRun (B : SaltedSplitAdversary) (T : PermutationPair) :
    ProbComp (Salt × SaltedOutput × SplitLog) :=
  ($ᵗ Salt) >>= fun salt ↦ (fun z ↦ (salt, z)) <$>
    (simulateQ (loggedSplit T) (seededSplit G B salt)).run []

/-- **The salted proof escape from preset edges**: over the completions of a log `ℓ₀` with no
forward `U` query, the escape over a uniform salt is at most the bound from preset edges at
`|ℓ₀|` preset entries. -/
theorem sum_ext_presetSalted_avg_le (B : SaltedSplitAdversary) {Q : ℕ}
    (hB : ∀ salt seed, QueryCostThenAtMost (B salt seed) halfCost outputCost Q) (ℓ₀ : SplitLog)
    (hℓ₀ : openU ℓ₀ = 0) :
    ∑ T ∈ ext ℓ₀, Pr{let z ← saltedRun G B T}[SaltedProofEscape G z.1 T z.2.1] ≤
      presetProofBound (saltBlocks G) (Q + 4 * saltBlocks G) ℓ₀.length * (ext ℓ₀).card := by
  classical
  set c : ℝ≥0∞ := (Fintype.card Salt : ℝ≥0∞)⁻¹
  set n := Q + 4 * saltBlocks G
  set R : ℝ≥0∞ := (n : ℕ) * pFlagPreset ℓ₀.length n +
      ((ℓ₀.length + 2 * saltBlocks G - ℓ₀.length : ℕ) : ℝ≥0∞) * pSeedRoot ℓ₀.length n +
    ((n : ℕ) * (aDisc (ℓ₀.length + n + 2 ^ 37) +
      ((2 : ℝ≥0∞)⁻¹ ^ 128 + eCouple groupStates
        (ℓ₀.length + n + 2 ^ 37 + 2 * groupStates + 2)) / 2) +
      (openU ℓ₀ : ℝ≥0∞) * (((2 : ℝ≥0∞)⁻¹ ^ 128 + eCouple groupStates
        (ℓ₀.length + n + 2 ^ 37 + 2 * groupStates + 2)) / 2))
  have hB' : ∀ salt seed, QueryCostThenAtMost (presetSim ℓ₀ (B salt seed)) halfCost outputCost Q :=
    fun salt seed ↦ queryCost_presetSim ℓ₀ _ Q (hB salt seed)
  have hsalt : ∀ salt : Salt, (∑ T ∈ ext ℓ₀,
      Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run []}[
        SaltedProofEscape G salt T z.1]) ≤
        (ind (salt ∈ (uDom ℓ₀).map laneDigest) + R) * (ext ℓ₀).card := fun salt ↦ by
    rw [Finset.sum_congr rfl fun T hT ↦ prEvent_seededSplit_presetSim G B salt hT
      (fun out ↦ SaltedProofEscape G salt T out) [] ℓ₀]
    refine (sum_ext_presetSalted_le G (fun salt seed ↦ presetSim ℓ₀ (B salt seed)) hB' salt ℓ₀
      (fun T seed ℓ y hy ↦ new_of_mem_support_presetSim ℓ₀ T (B salt seed) ℓ hy)).trans
      (le_of_eq ?_)
    simp only [R, n]
    ring
  have hrun : ∀ T, Pr{let z ← saltedRun G B T}[SaltedProofEscape G z.1 T z.2.1] =
      ∑ salt, c * Pr{let z ← (simulateQ (loggedSplit T) (seededSplit G B salt)).run []}[
        SaltedProofEscape G salt T z.1] := fun T ↦ by
    unfold saltedRun
    rw [prEvent_uniformSample_bind]
    exact Finset.sum_congr rfl fun salt _ ↦ by rw [prEvent_map]
  have hind : ∑ salt : Salt, c * ind (salt ∈ (uDom ℓ₀).map laneDigest) ≤
      ℓ₀.length * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
    have h := prEvent_salt_mem_le ((uDom ℓ₀).map laneDigest)
    rw [← bind_pure ($ᵗ Salt), prEvent_uniformSample_bind] at h
    simp only [prEvent_pure_eq_ind] at h
    refine h.trans ?_
    rw [List.length_map]
    gcongr
    have := length_uEdges_add_vEdges_le ℓ₀
    exact_mod_cast (show (uDom ℓ₀).length ≤ ℓ₀.length by simp only [uDom, List.length_map]; omega)
  have hc1 : ∑ _salt : Salt, c = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  calc ∑ T ∈ ext ℓ₀, Pr{let z ← saltedRun G B T}[SaltedProofEscape G z.1 T z.2.1]
      = ∑ salt, c * ∑ T ∈ ext ℓ₀, Pr{let z ← (simulateQ (loggedSplit T)
          (seededSplit G B salt)).run []}[SaltedProofEscape G salt T z.1] := by
        simp only [hrun, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ salt, c * ((ind (salt ∈ (uDom ℓ₀).map laneDigest) + R) * (ext ℓ₀).card) :=
        Finset.sum_le_sum fun salt _ ↦ mul_le_mul_right (hsalt salt) _
    _ = (∑ salt : Salt, c * ind (salt ∈ (uDom ℓ₀).map laneDigest) + (∑ _salt : Salt, c) * R) *
          (ext ℓ₀).card := by
        rw [Finset.sum_mul, add_mul, Finset.sum_mul]
        simp only [← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun salt _ ↦ by ring
    _ ≤ _ := by
        rw [hc1, one_mul]
        gcongr
        refine (add_le_add hind le_rfl).trans (le_of_eq ?_)
        simp only [R, presetProofBound, hℓ₀, Nat.cast_zero, zero_mul, add_zero,
          Nat.add_sub_cancel_left]
        push_cast
        ring

/-! ## Against stored data -/

theorem eCouple_mono (g : ℕ) {a b : ℕ} (h : a ≤ b) : eCouple g a ≤ eCouple g b := by
  unfold eCouple
  have h' : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  gcongr

/-- **The bound from preset edges grows with the preset entries.** -/
theorem presetProofBound_mono (k n : ℕ) {p p' : ℕ} (h : p ≤ p') :
    presetProofBound k n p ≤ presetProofBound k n p' := by
  have hp : (p : ℝ≥0∞) ≤ p' := by exact_mod_cast h
  unfold presetProofBound pFlagPreset pSeedRoot
  gcongr
  all_goals first
    | exact pFlagAt_mono le_rfl (by omega)
    | exact aDisc_mono (by omega)
    | exact eCouple_mono _ (by omega)

/-- **The game against the pair is the seeded adversary's run on a uniform salt.** -/
theorem prEvent_pairWins (T : PermutationPair) (B : SaltedSplitAdversary) {Q : ℕ}
    (hB : ∀ salt seed, QueryCostThenAtMost (B salt seed) halfCost outputCost Q) :
    Pr{let z ← simulateQ (modelAnswers halvesAns T) (pairGame G B)}[PairWins G z] =
      Pr{let z ← saltedRun G B T}[SaltedProofEscape G z.1 T z.2.1] := by
  have h₁ : Pr{let z ← simulateQ (modelAnswers halvesAns T) (pairGame G B)}[PairWins G z] =
      Pr{let z ← simulateQ (modelAnswers halvesAns T) (pairGame G B)}[
        SaltedProofEscape G z.1 T z.2.1] :=
    le_antisymm (prEvent_mono_of_support _ _ _ fun z hz h ↦ (pairWins_iff G T B hB hz).mp h)
      (prEvent_mono_of_support _ _ _ fun z hz h ↦ (pairWins_iff G T B hB hz).mpr h)
  rw [h₁, simulateQ_pairGame, saltedRun]
  refine prEvent_bind_congr_fintype _ _ _ _ _ fun salt ↦ ?_
  rw [bind_pure_comp, prEvent_map, prEvent_map]

noncomputable instance (q : HalfQuery) : Fintype ((HalfQuery →ₒ KeccakState) q) :=
  inferInstanceAs (Fintype KeccakState)

/-- **The salted proof game against stored data about the halves**: for `S` bits computed from
the whole pair of permutations and an adversary on it whose half queries and the cost of its output
are together at most `Q`, the escape averaged over a uniform pair is at most twice the bound from
`P = 6 (S + 512) (4k + (2^23 + 2) Q)` preset entries, and `2 · 2^-256`. -/
theorem average_saltedStored_le {S : ℕ} (f : PermutationPair → BitVec S)
    (A : BitVec S → SaltedSplitAdversary) {Q : ℕ}
    (hA : ∀ a salt seed, QueryCostThenAtMost (A a salt seed) halfCost outputCost Q) :
    (Fintype.card PermutationPair : ℝ≥0∞)⁻¹ *
        ∑ T, Pr{let z ← saltedRun G (A (f T)) T}[SaltedProofEscape G z.1 T z.2.1] ≤
      2 * presetProofBound (saltBlocks G) (Q + 4 * saltBlocks G)
          (6 * (S + 512) * (4 * saltBlocks G + (2 ^ 23 + 2) * Q)) +
        2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  set q := 4 * saltBlocks G + (2 ^ 23 + 2) * Q
  set P := 6 * (S + 512) * q
  have hD : ∀ a, Common.QueryCostAtMost (pairGame G (A a)) (modelCost (spec := HalfQuery →ₒ
      KeccakState)) q := fun a ↦ halfCost_eq ▸ queryCost_pairGame G (A a) (hA a)
  have hBF : ∀ a, ∀ L : Finset HalfEdge, (containingIn pairHolds L).Nonempty → L.card ≤ P →
      ∑ T ∈ containingIn pairHolds L,
          Pr{let z ← simulateQ (modelAnswers halvesAns T) (pairGame G (A a))}[PairWins G z] ≤
        presetProofBound (saltBlocks G) (Q + 4 * saltBlocks G) P *
          (containingIn pairHolds L).card := by
    intro a L _ hLP
    rw [← ext_presetLogOf]
    simp only [prEvent_pairWins G _ _ (hA a)]
    refine (sum_ext_presetSalted_avg_le G (A a) (hA a) (presetLogOf L)
      (openU_presetLogOf L)).trans ?_
    gcongr
    exact presetProofBound_mono _ _ (by rw [length_presetLogOf]; exact hLP)
  have hγ : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 256 := by positivity
  have hP : 6 * ((S : ℝ) + 2 * Real.logb 2 ((2 : ℝ)⁻¹ ^ 256)⁻¹) * q ≤ P := by
    rw [logb_two_inv_pow]
    simp only [P]
    push_cast
    ring_nf
    exact le_rfl
  have h := average_advice_le_cdg (Ω := PermutationPair) (E := HalfEdge) (holds := pairHolds)
    (spec := HalfQuery →ₒ KeccakState) (ans := halvesAns) (edge := halfEdge) (α := Salt ×
      SaltedOutput × SplitLog) (S := S) (q := q) (P := P) pairHolds_halfEdge f
    (fun a ↦ pairGame G (A a)) hD (PairWins G)
    (presetProofBound (saltBlocks G) (Q + 4 * saltBlocks G) P) hBF hγ hP
  have hs : ∑ T, Pr{let z ← saltedRun G (A (f T)) T}[SaltedProofEscape G z.1 T z.2.1] =
      ∑ T, Pr{let z ← simulateQ (modelAnswers halvesAns T) (pairGame G (A (f T)))}[PairWins G z] :=
    Finset.sum_congr rfl fun T _ ↦ (prEvent_pairWins G T _ (hA _)).symm
  rw [hs]
  rw [ofReal_two_inv_pow] at h
  exact h

/-- **The split-permutation bound on the proof game's events against stored data.** -/
theorem saltedSplitStoredBound : SaltedSplitStoredBound := by
  intro G S f A Q hA
  have h := average_saltedStored_le G f A hA
  refine le_of_eq_of_le ?_ h
  unfold storedSplitExperiment
  rw [prEvent_uniformPair_bind, ENNReal.div_eq_inv_mul]
  refine congrArg _ (Finset.sum_congr rfl fun T _ ↦ ?_)
  unfold saltedRun
  refine prEvent_bind_congr_fintype _ _ _ _ _ fun salt ↦ ?_
  rw [bind_pure_comp, prEvent_map, prEvent_map]

end Recursion.Split