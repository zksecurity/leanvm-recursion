/-
  Recursion.Bounded.Halves

  The average advantage over a uniformly random pair in the proof-challenge game over a pair is at
  most the bound against stored data about the halves.
-/

import Recursion.Bounded.Average
import Recursion.Split.PairStored
import RecursionStatement.Salted.Halves

/-!
# The average over pairs

**The pair's queries as half queries** (`splitAsk`): a call of `V ∘ U` is two half queries, a half
query one (`pairWeight`); against a pair `T` they are answered as `pairAnswer T`
(`simulateQ_splitAsk`). A query costs the run at least its price and one step, and
`c · pairWeight q ≤ 2 · (pairPrice c q + 1)`, so a run of `t` steps asks at most `2t / c` half
queries.

**The adversary of a stored program** (`halvesAdversary G c time bits`): it reads a program from
its `bits + 1` stored bits (`programOfBits`), runs it on the salt and its seed with its queries
asked as half queries within `time - c · seedEvaluations G` steps (`continueCompWith`), and, if the
output's check is within `time`, outputs the records with each statement's digest computed with
half queries (`splitOutputComp`), nothing otherwise. Its half queries and the cost of its output
are together at most `2 (time - c · seedEvaluations G) / c` (`halvesAdversary_then`).

**`pairAverage_le`**: for a call price `c ≥ 1`, a time and a number of bits, the average over a
uniformly random pair of the advantage in the proof-challenge game over the pair is at most the
bound against `bits + 1` stored bits at that many half queries (`SaltedSplitStoredBound`). The
stored bits are those of the best program at the pair; where it wins at a salt, the adversary's
output is the records as a salted output, which is a salted proof escape.
-/

namespace Recursion.Bounded

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Node Recursion Recursion.Salted Recursion.Split
open Recursion.Advice Common
open OracleComp OracleSpec
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## The pair's queries as half queries -/

/-- A half query as a computation. -/
abbrev askHalf (q : HalfQuery) : OracleComp SplitOracles KeccakState :=
  (liftM (SplitOracles.query (.inr q)) : OracleComp SplitOracles KeccakState)

/-- **A query to the pair, asked as half queries**: a forward call a forward `U` query and a forward
`V` query at its answer, a backward call a backward `V` query and a backward `U` query at its
answer, a half query itself. -/
def splitAsk : PairQuery → OracleComp SplitOracles KeccakState
  | .call (.forward x) => askHalf (.fwd .u x) >>= fun m ↦ askHalf (.fwd .v m)
  | .call (.inverse y) => askHalf (.inv .v y) >>= fun m ↦ askHalf (.inv .u m)
  | .half q => askHalf q

/-- The half queries of a query to the pair: two for a call, one for a half query. -/
def pairWeight : PairQuery → ℕ
  | .call _ => 2
  | .half _ => 1

theorem simulateQ_askHalf (T : PermutationPair) (q : HalfQuery) :
    simulateQ (modelAnswers halvesAns T) (askHalf q) = pure (T.ans q) := by
  rw [← bind_pure (askHalf q), simulateQ_model_query_bind]
  simp [halvesAns]

/-- **Against the pair, a query asked as half queries is answered as the pair answers it.** -/
theorem simulateQ_splitAsk (T : PermutationPair) (q : PairQuery) :
    simulateQ (modelAnswers halvesAns T) (splitAsk q) = pure (pairAnswer T q) := by
  rcases q with (x | y) | q
  · simp only [splitAsk, simulateQ_bind, simulateQ_askHalf, pure_bind]
    rfl
  · simp only [splitAsk, simulateQ_bind, simulateQ_askHalf, pure_bind]
    rfl
  · exact simulateQ_askHalf T q

theorem queryCost_splitAsk (q : PairQuery) :
    QueryCostAtMost (splitAsk q) halfCost (pairWeight q) := by
  rcases q with (x | y) | q
  · exact (isWeightBound_query halfCost (.inr (.fwd .u x))).bind
      (ob := fun m ↦ askHalf (.fwd .v m)) (b := 1) fun m ↦
        isWeightBound_query halfCost (.inr (.fwd .v m))
  · exact (isWeightBound_query halfCost (.inr (.inv .v y))).bind
      (ob := fun m ↦ askHalf (.inv .u m)) (b := 1) fun m ↦
        isWeightBound_query halfCost (.inr (.inv .u m))
  · exact isWeightBound_query halfCost (.inr q)

theorem pairWeight_le {c : ℕ} (q : PairQuery) : c * pairWeight q ≤ 2 * (pairPrice c q + 1) := by
  rcases q with q | q <;> simp only [pairWeight, pairPrice] <;> omega

/-! ## Forgetting the log -/

/-- **The logged run's output is the run's**: against the pair, forgetting the log of a logged
run leaves the run with the pair's answers. -/
theorem fst_run_loggedSplit (T : PermutationPair) {β : Type} :
    ∀ (X : OracleComp SplitOracles β) (ℓ : SplitLog),
      Prod.fst <$> (simulateQ (loggedSplit T) X).run ℓ =
        simulateQ (modelAnswers halvesAns T) X := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro ℓ; simp
  | query_bind t k ih =>
    intro ℓ
    rw [run_simulateQ_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    rcases t with n | q
    · simp only [loggedSplit, modelAnswers, StateT.run, liftM, monadLift, MonadLift.monadLift,
        StateT.lift, bind_assoc, pure_bind]
      exact bind_congr fun a ↦ ih a _
    · rw [run_loggedSplit_half, pure_bind, ih]
      simp [modelAnswers, halvesAns]

theorem simulateQ_splitKeccak256 (T : PermutationPair) (data : Bytes) :
    simulateQ (modelAnswers halvesAns T) (splitKeccak256 data) =
      pure (Id.run (keccak256With (fun s ↦ pure (T.perm s)) data)) := by
  rw [← fst_run_loggedSplit T _ [], run_splitKeccak256]
  simp

/-! ## Proof records as half queries -/

variable (G : SaltedGuest)

/-- **Keccak-256 and Keccak-f[1600] as half queries**: Keccak-256 of an input over `V ∘ U`, a call
of `V ∘ U` a forward `U` and a forward `V` query. -/
def splitHash : QueryImpl KeccakCalls (OracleComp SplitOracles)
  | .inl x => splitKeccak256 x
  | .inr s => halfCalls s

/-- **A statement's digest with half queries**: its digest's calls, as half queries. -/
def splitStatementDigest (seed : Digest) (s : NodeStatement) (n : ℕ) :
    OracleComp SplitOracles Digest :=
  simulateQ splitHash (statementDigestCall seed s n)

/-- A statement's digest with its count under `seed` over `V ∘ U`. -/
noncomputable def statementDigestOver (T : PermutationPair) (seed : Digest) (s : NodeStatement)
    (n : ℕ) :
    Digest :=
  Id.run (keccak256With (fun x ↦ pure (T.perm x))
    (statementPreimageFrom seed
      (keyedDigest T seed (claimListPreimage xmssPublicKeyBytes s.claims.xmss))
      (keyedDigest T seed (claimListPreimage Sphincs.PublicKey.toBytes s.claims.sphincs)) s n))

theorem statementDigestWith_sponge (T : PermutationPair) (seed : Digest) (s : NodeStatement)
    (n : ℕ) :
    statementDigestWith (spongeAnswers T.perm) seed s n = some (statementDigestOver T seed s n) :=
  rfl

theorem simulateQ_splitStatementDigest (T : PermutationPair) (seed : Digest) (s : NodeStatement)
    (n : ℕ) :
    simulateQ (modelAnswers halvesAns T) (splitStatementDigest seed s n) =
      pure (statementDigestOver T seed s n) := by
  simp only [splitStatementDigest, statementDigestCall, keyedHashCall, callKeccak256,
    simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
  simp only [splitHash, simulateQ_splitKeccak256, pure_bind]
  rfl

theorem queryCost_mul {ι : Type} {spec : OracleSpec ι} {α : Type} {oa : OracleComp spec α}
    {w : ι → ℕ} {Q : ℕ} (h : QueryCostAtMost oa w Q) (k : ℕ) :
    QueryCostAtMost oa (fun t ↦ k * w t) (k * Q) := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t g ih =>
    rw [isWeightBound_query_bind_iff] at h ⊢
    refine ⟨Nat.mul_le_mul_left _ h.1, fun u ↦ (ih u (h.2 u)).mono ?_⟩
    rw [Nat.mul_sub]

theorem queryCost_splitStatementDigest (seed : Digest) (s : NodeStatement) (n : ℕ) :
    QueryCostAtMost (splitStatementDigest seed s n) halfCost (2 * statementEvaluations s) := by
  refine isWeightBound_simulateQ splitHash (fun t ↦ 2 * Salted.hashBlocks t) halfCost
    (fun t ↦ ?_) (queryCost_mul (cost_statementDigestCall seed s n) 2)
  rcases t with x | s
  · exact (queryCost_splitKeccak256 x).mono le_rfl
  · show QueryCostAtMost (askHalf (.fwd .u s) >>= fun m ↦ askHalf (.fwd .v m)) halfCost (2 * 1)
    exact (isWeightBound_query halfCost (.inr (.fwd .u s))).bind
      (ob := fun m ↦ askHalf (.fwd .v m)) (b := 1) fun m ↦
        isWeightBound_query halfCost (.inr (.fwd .v m))

/-- **Proof records as a salted output, with half queries**: the list, and each proof with the
public input of its statement's digest with its count under `seed`. -/
def splitOutputComp (seed : Digest) (r : ProofRecords) : OracleComp SplitOracles SaltedOutput :=
  (fun ps ↦ (r.list, ps)) <$> r.proofs.mapM fun p ↦
    (fun d ↦ (PublicInput.ofDigest d, p.2.2)) <$> splitStatementDigest seed p.1 p.2.1

theorem simulateQ_splitOutputComp (T : PermutationPair) (seed : Digest) (r : ProofRecords) :
    simulateQ (modelAnswers halvesAns T) (splitOutputComp seed r) =
      pure (splitRecords T seed r) := by
  have key : ∀ ps : List (NodeStatement × ℕ × Proof),
      simulateQ (modelAnswers halvesAns T) (ps.mapM fun p ↦
        (fun d ↦ (PublicInput.ofDigest d, p.2.2)) <$> splitStatementDigest seed p.1 p.2.1) =
      pure (ps.filterMap fun p ↦ (statementDigestWith (spongeAnswers T.perm) seed p.1 p.2.1).map
        fun d ↦ (PublicInput.ofDigest d, p.2.2)) := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.mapM_cons]
      simp only [simulateQ_bind, simulateQ_map, simulateQ_splitStatementDigest, map_pure,
        pure_bind, ih, simulateQ_pure, statementDigestWith_sponge, List.filterMap_cons,
        Option.map_some]
  simp only [splitOutputComp, simulateQ_map, key, map_pure]
  rfl

/-- **A list of computations and a charge in the length of their results**: each `g p` within
`w p`, the results' length counted `k` times. -/
theorem queryCost_mapM_length {α β : Type} (g : α → OracleComp SplitOracles β) (w : α → ℕ)
    (hg : ∀ p, QueryCostAtMost (g p) halfCost (w p)) (k : ℕ) :
    ∀ (ps : List α) (C : ℕ), QueryCostThenAtMost (ps.mapM g) halfCost
      (fun xs ↦ k * xs.length + C) ((ps.map w).sum + k * ps.length + C)
  | [], C => by
    show k * 0 + C ≤ 0 + k * 0 + C
    omega
  | p :: ps, C => by
    rw [List.mapM_cons]
    refine (QueryCostThenAtMost.bind_left (b := (ps.map w).sum + k * ps.length + (k + C))
      (hg p) fun a ↦ ?_).mono (by simp only [List.map_cons, List.sum_cons, List.length_cons]; ring_nf; omega)
    rw [bind_pure_comp, QueryCostThenAtMost.map_iff]
    refine (queryCost_mapM_length g w hg k ps (k + C)).mono_final fun xs ↦ ?_
    simp only [Function.comp, List.length_cons]
    ring_nf
    omega

/-- **The records as a salted output with half queries**: the statements' digests and the cost of
the output are together at most twice the evaluations of checking the records besides the
seed's. -/
theorem queryCost_splitOutputComp (seed : Digest) (r : ProofRecords) :
    QueryCostThenAtMost (splitOutputComp seed r) halfCost outputCost
      (2 * (proofEvaluationsFor G r - seedEvaluations G)) := by
  unfold splitOutputComp
  rw [QueryCostThenAtMost.map_iff]
  have h := queryCost_mapM_length (fun p : NodeStatement × ℕ × Proof ↦
      (fun d ↦ (PublicInput.ofDigest d, p.2.2)) <$> splitStatementDigest seed p.1 p.2.1)
    (fun p ↦ 2 * statementEvaluations p.1)
    (fun p ↦ by
      rw [show (fun d ↦ (PublicInput.ofDigest d, p.2.2)) <$> splitStatementDigest seed p.1 p.2.1 =
        splitStatementDigest seed p.1 p.2.1 >>= fun d ↦ pure (PublicInput.ofDigest d, p.2.2)
        from (bind_pure_comp _ _).symm]
      exact ((queryCost_splitStatementDigest seed p.1 p.2.1).bind
        (ob := fun d ↦ (pure (PublicInput.ofDigest d, p.2.2) :
          OracleComp SplitOracles (PublicInput × Proof))) (b := 0) fun _ ↦ trivial).mono
        (by omega))
    (2 * verifierQueries) r.proofs (2 * listingBlocks r.list)
  refine (h.mono_final fun xs ↦ ?_).mono ?_
  · simp only [Function.comp, outputCost]
    ring_nf
    omega
  · have hv : verifierQueries ≤ 12674 := le_rfl
    have hsum : ∀ ps : List (NodeStatement × ℕ × Proof),
        (ps.map fun p ↦ 2 * statementEvaluations p.1).sum + 2 * verifierQueries * ps.length ≤
          2 * (ps.map fun p ↦ statementEvaluations p.1 + proofEvaluations p.2.2).sum := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have : 12674 ≤ proofEvaluations p.2.2 := Nat.le_add_right _ _
        nlinarith
    have hl : listingBlocks r.list = (r.list.map fun x ↦ keccakBlocks (272 + x.length)).sum := rfl
    unfold proofEvaluationsFor
    have := hsum r.proofs
    omega

/-! ## The adversary of a stored program -/

/-- **The salted output a run returns**: if the run returns records whose check is within `time`
at `c` steps an evaluation, the records with their statements' digests computed with half queries;
nothing otherwise. -/
def finishSplit (c time : ℕ) (seed : Digest) :
    Option (MachineValue × ℕ) → OracleComp SplitOracles SaltedOutput
  | some (result, steps) =>
    match (decodeValue result : Option ProofRecords) with
    | some r =>
      if steps + c * proofEvaluationsFor G r ≤ time then splitOutputComp seed r else pure ([], [])
    | none => pure ([], [])
  | none => pure ([], [])

/-- **What the finish takes**: twice the evaluations of checking the records besides the seed's,
for records whose check is within the time. -/
def finishBudget (c time : ℕ) : Option (MachineValue × ℕ) → ℕ
  | some (result, steps) =>
    match (decodeValue result : Option ProofRecords) with
    | some r =>
      if steps + c * proofEvaluationsFor G r ≤ time then
        2 * (proofEvaluationsFor G r - seedEvaluations G)
      else 0
    | none => 0
  | none => 0

/-- **The adversary of a stored program**: on the salt and its seed, the program stored in the
bits run with its queries asked as half queries within `time - c · seedEvaluations G` steps, then
the salted output of the records it returns. -/
noncomputable def halvesAdversary (c time bits : ℕ) (stored : BitVec (bits + 1)) :
    SaltedSplitAdversary := fun salt seed ↦
  let P := programOfBits bits stored
  match runMachineProgram P time (encodeValue (salt, seed)) with
  | none => pure ([], [])
  | some first =>
    continueCompWith P splitAsk (pairPrice c) (time - c * seedEvaluations G) time (time + 1)
      first >>= finishSplit G c time seed

theorem seedEvaluations_le_proof (r : ProofRecords) :
    seedEvaluations G ≤ proofEvaluationsFor G r := by
  unfold proofEvaluationsFor
  omega

/-- **The adversary's half queries and the cost of its output are together at most
`2 (time - c · seedEvaluations G) / c`.** -/
theorem halvesAdversary_then {c : ℕ} (hc : 1 ≤ c) (time bits : ℕ) (stored : BitVec (bits + 1))
    (salt : Salt) (seed : Digest) :
    QueryCostThenAtMost (halvesAdversary G c time bits stored salt seed) halfCost outputCost
      (2 * (time - c * seedEvaluations G) / c) := by
  unfold halvesAdversary
  dsimp only
  split
  · show outputCost ([], []) ≤ _
    simp [outputCost, listingBlocks]
  · rename_i first _
    have h := continueCompWith_then (programOfBits bits stored) splitAsk (pairPrice c) halfCost
      pairWeight queryCost_splitAsk hc (by norm_num : 1 ≤ 2) (fun q ↦ pairWeight_le q)
      (time - c * seedEvaluations G) 0 time (finishBudget G c time) (fun o ↦ ?_)
      (time + 1) first
    · simp only [Nat.mul_zero, Nat.sub_zero] at h
      refine (h.bind_then fun o ↦ ?_).mono ?_
      · rcases o with _ | ⟨result, steps⟩
        · show outputCost ([], []) ≤ 0
          simp [outputCost, listingBlocks]
        · simp only [finishSplit, finishBudget]
          split
          · split
            · exact queryCost_splitOutputComp G seed _
            · show outputCost ([], []) ≤ 0
              simp [outputCost, listingBlocks]
          · show outputCost ([], []) ≤ 0
            simp [outputCost, listingBlocks]
      · refine max_le (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) (Nat.zero_le _)
    · rcases o with _ | ⟨result, steps⟩
      · left; rfl
      · simp only [finishBudget]
        split
        · split
          · rename_i r _ hle
            right
            refine ⟨result, steps, rfl, ?_⟩
            show 2 * (proofEvaluationsFor G r - seedEvaluations G) ≤
              2 * (time - c * seedEvaluations G - steps) / c
            refine (Nat.le_div_iff_mul_le hc).mpr ?_
            have hs := seedEvaluations_le_proof G r
            have h1 : c * (proofEvaluationsFor G r - seedEvaluations G) =
                c * proofEvaluationsFor G r - c * seedEvaluations G := Nat.mul_sub _ _ _
            have h2 : c * seedEvaluations G ≤ c * proofEvaluationsFor G r :=
              Nat.mul_le_mul_left _ hs
            rw [Nat.mul_assoc, Nat.mul_comm _ c, h1]
            omega
          · left; rfl
        · left; rfl

/-! ## The best program at a pair -/

theorem proofAdvantageFor_attained (c : ℕ) (T : PermutationPair) (time bits : ℕ)
    (hne : ∃ P : OracleProgram, P.bits ≤ bits) :
    ∃ P : OracleProgram, P.bits ≤ bits ∧ (proofGameFor G).advantageFor G c T time bits =
      Pr[salt | ∃ r ∈ P.pairOutputFor G (proofGameFor G) c T salt time, WinsProofAt G T salt r] :=
  iSup_programs_attained _ bits hne

open Classical in
/-- **The best program at a pair**: one that attains the advantage. -/
noncomputable def bestHalvesProgram (c time bits : ℕ) (T : PermutationPair) : OracleProgram :=
  if h : ∃ P : OracleProgram, P.bits ≤ bits then
    Classical.choose (proofAdvantageFor_attained G c T time bits h)
  else #[]

theorem simulateQ_listingCalls (T : PermutationPair) (seed : Digest) (L : List Bytes) :
    simulateQ (modelAnswers halvesAns T) (listingCalls seed L) = pure () := by
  rw [← fst_run_loggedSplit T _ [], run_listingCalls]
  simp

/-- **The seeded adversary's output against the pair is the adversary's on the seed.** -/
theorem fst_run_seededSplit (T : PermutationPair) (B : SaltedSplitAdversary) (salt : Salt) :
    Prod.fst <$> (simulateQ (loggedSplit T) (seededSplit G B salt)).run [] =
      simulateQ (modelAnswers halvesAns T) (B salt (splitSeed G T salt)) := by
  rw [fst_run_loggedSplit]
  simp only [seededSplit, splitSeedCalls, simulateQ_bind, simulateQ_splitKeccak256, pure_bind,
    simulateQ_listingCalls, simulateQ_pure]
  exact bind_pure _

/-- **Where the stored program's checked output wins, the adversary's output against the pair is a
salted proof escape**, and so the event holds on every run. -/
theorem halvesAdversary_wins {c : ℕ} (time bits : ℕ) {P : OracleProgram} (hP : P.bits ≤ bits)
    (T : PermutationPair) (salt : Salt) {r : ProofRecords}
    (hr : r ∈ P.pairOutputFor G (proofGameFor G) c T salt time) :
    simulateQ (modelAnswers halvesAns T)
        (halvesAdversary G c time bits (programBits bits P) salt (splitSeed G T salt)) =
      pure (splitRecords T (splitSeed G T salt) r) := by
  have hr' : P.pairOutputFor G (proofGameFor G) c T salt time = some r := hr
  unfold OracleProgram.pairOutputFor at hr'
  obtain ⟨⟨result, steps⟩, hrun, hr'⟩ := Option.bind_eq_some_iff.mp hr'
  obtain ⟨r', hdec, hr'⟩ := Option.bind_eq_some_iff.mp hr'
  obtain ⟨⟨⟩, hguard, hr'⟩ := Option.bind_eq_some_iff.mp hr'
  have hrr : r' = r := Option.some_injective _ hr'
  subst hrr
  have hdec : (decodeValue result : Option ProofRecords) = some r' := hdec
  have hle : steps + c * proofEvaluationsFor G r' ≤ time := by
    unfold guard at hguard
    split at hguard
    · assumption
    · cases hguard
  unfold OracleProgram.runWith at hrun
  obtain ⟨first, hfirst, hrest⟩ := Option.bind_eq_some_iff.mp hrun
  have hcont := continuesWith_of_continueRunWith P (pairAnswer T) (pairPrice c) time (time + 1)
    first _ hrest
  have hseedle : c * seedEvaluations G ≤ c * proofEvaluationsFor G r' :=
    Nat.mul_le_mul_left _ (seedEvaluations_le_proof G r')
  have hsim := simulateQ_continueCompWith (modelAnswers halvesAns T) (simulateQ_splitAsk T) hcont
    (time - c * seedEvaluations G) time (time + 1) (by simp only; omega) (by simp only; omega)
    (by simp only; omega)
  have hfirst' : runMachineProgram P time (encodeValue (salt, splitSeed G T salt)) = some first :=
    hfirst
  unfold halvesAdversary
  dsimp only
  rw [programOfBits_programBits hP, hfirst']
  dsimp only
  rw [simulateQ_bind, hsim, pure_bind]
  simp only [finishSplit, hdec, hle, ↓reduceIte]
  exact simulateQ_splitOutputComp T _ r'

open Classical in
theorem uniformProbability_le_sum {α : Type} [Fintype α] [Nonempty α] (P : α → Prop)
    (g : α → ℝ≥0∞) (h : ∀ a, P a → 1 ≤ g a) :
    uniformProbability P ≤ ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * g a := by
  calc uniformProbability P = ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * (if P a then 1 else 0) := by
        rw [uniformProbability_eq_card, ← Finset.mul_sum, Finset.sum_boole, div_eq_mul_inv,
          mul_comm]
    _ ≤ ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * g a := Finset.sum_le_sum fun a _ ↦ by
        gcongr
        split
        · exact h a ‹_›
        · exact bot_le

theorem prEvent_uniformSalt_bind {β : Type} (k : Salt → ProbComp β) (E : β → Prop) :
    Pr{let z ← ($ᵗ Salt) >>= k}[E z] =
      ∑ salt, (Fintype.card Salt : ℝ≥0∞)⁻¹ * Pr{let z ← k salt}[E z] := by
  rw [prEvent_bind_eq_sum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]

/-- **The advantage at a pair is at most the escape of the adversary of its best program.** -/
theorem proofAdvantage_le_saltedRun {c : ℕ} (time bits : ℕ)
    (hne : ∃ P : OracleProgram, P.bits ≤ bits) (T : PermutationPair) :
    (proofGameFor G).advantageFor G c T time bits ≤
      Pr{let z ← saltedRun G (halvesAdversary G c time bits
          (programBits bits (bestHalvesProgram G c time bits T))) T}[
        SaltedProofEscape G z.1 T z.2.1] := by
  set P := bestHalvesProgram G c time bits T
  have hspec := Classical.choose_spec (proofAdvantageFor_attained G c T time bits hne)
  have hbest : P = Classical.choose (proofAdvantageFor_attained G c T time bits hne) := by
    simp only [P, bestHalvesProgram, hne, ↓reduceDIte]
  rw [← hbest] at hspec
  rw [hspec.2, saltedRun, prEvent_uniformSalt_bind]
  refine uniformProbability_le_sum _ _ fun salt h ↦ ?_
  classical
  obtain ⟨r, hr, hw⟩ := h
  rw [prEvent_map]
  have := prEvent_map ((simulateQ (loggedSplit T) (seededSplit G (halvesAdversary G c time
    bits (programBits bits P)) salt)).run []) Prod.fst (fun out ↦ SaltedProofEscape G salt T out)
  rw [← this, fst_run_seededSplit, halvesAdversary_wins G time bits hspec.1 T salt hr,
    prEvent_pure]
  simp only [WinsProofAt] at hw
  simp [hw]

/-- **The average advantage over a uniformly random pair is at most the bound against stored
data**, at `bits + 1` stored bits and `2 (time - c · seedEvaluations G) / c` half queries. -/
theorem pairAverage_le {c : ℕ} (hc : 1 ≤ c) (time bits : ℕ) :
    let Q := 2 * (time - c * seedEvaluations G) / c
    𝔼[T | (proofGameFor G).advantageFor G c T time bits] ≤
      2 * presetProofBound (saltBlocks G) (Q + 4 * saltBlocks G)
          (6 * (bits + 1 + 512) * (4 * saltBlocks G + (2 ^ 23 + 2) * Q)) +
        2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  intro Q
  by_cases hne : ∃ P : OracleProgram, P.bits ≤ bits
  · refine le_trans ?_ (average_saltedStored_le G
      (fun T ↦ programBits bits (bestHalvesProgram G c time bits T))
      (halvesAdversary G c time bits) (Q := Q) (halvesAdversary_then G hc time bits))
    unfold pairAverage
    rw [ENNReal.div_eq_inv_mul]
    gcongr with T
    exact proofAdvantage_le_saltedRun G time bits hne T
  · have h0 : ∀ T, (proofGameFor G).advantageFor G c T time bits = 0 := fun T ↦
      le_antisymm (iSup₂_le fun P hP ↦ absurd ⟨P, hP⟩ hne) bot_le
    simp only [pairAverage, h0, Finset.sum_const_zero, ENNReal.zero_div, zero_le]

end Recursion.Bounded
