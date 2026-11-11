/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.AuthenticatedRandomOracle

/-! Random-oracle bounds for preimage awareness. The listed hash inputs are the adversary's own
commitment-query log, read through `MerkleTrace.recover`: a digest's first logged preimage decoded at
the requested node stage. Unexplained openings cost only chronological hash exceptions. Column-query
escapes on the recovered words cost their query error at each queried key, because on a
nonexceptional trace those words are already fixed before the key's first query. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section

namespace LeanVmSecurity.Compiled.MerkleTrace
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open OracleComp OracleSpec Interaction.Oracle.Security
open Commit.RandomOracleTrace

variable {Key : Type} {Response : Key → Type}

/-- A recovered preimage is a logged commitment query answered with its digest. -/
theorem lookup_mem (log : QueryLog (Spec Response)) (value : Commit.Digest) (input : ByteArray)
    (found : Commit.RandomOracleTrace.lookup log value = some input) :
    (⟨.inl input, value⟩ : (query : ByteArray ⊕ Key) × (Spec Response).Range query) ∈ log := by
  induction log with
  | nil => cases found
  | cons entry log ih =>
    rcases entry with ⟨query, answer⟩
    cases query with
    | inl other =>
      rw [Commit.RandomOracleTrace.lookup.eq_2] at found
      split_ifs at found with same
      · cases found
        change answer = value at same
        subst same
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih found)
    | inr key => exact List.mem_cons_of_mem _ (ih found)

/-- A digest protected by an older log is never answered by a later fresh commitment query. -/
theorem lookup_append_protected (roots : Key → List Commit.Digest)
    (before later : QueryLog (Spec Response)) (good : ¬ Bad (references roots) (later ++ before))
    (value : Commit.Digest) (protectedValue : value ∈ targets (references roots) before) :
    Commit.RandomOracleTrace.lookup (later ++ before) value =
      Commit.RandomOracleTrace.lookup before value := by
  induction later with
  | nil => rfl
  | cons entry later ih =>
    have tail : ¬ Bad (references roots) (later ++ before) := fun bad => good (Or.inl bad)
    rcases entry with ⟨query, answer⟩
    cases query with
    | inl input =>
      have different : answer ≠ value := by
        intro same
        subst same
        apply good
        refine Or.inr ?_
        change answer ∈ references roots (.inl input) ++ targets (references roots) (later ++ before)
        rw [targets_append]
        exact List.mem_append_right _ (List.mem_append_right _ protectedValue)
      rw [List.cons_append, Commit.RandomOracleTrace.lookup.eq_2]
      split
      · rename_i same
        exact absurd same different
      · exact ih tail
    | inr key => rw [List.cons_append, Commit.RandomOracleTrace.lookup.eq_3, ih tail]

/-- Both children of a recovered compression are protected by the log that recovered it. -/
theorem recover_children_protected (roots : Key → List Commit.Digest)
    (log : QueryLog (Spec Response)) (root : Commit.Digest) (position : Position)
    (pair : Commit.Digest × Commit.Digest) (recovered : recover log root position = some (.inr pair)) :
    pair.1 ∈ targets (references roots) log ∧ pair.2 ∈ targets (references roots) log := by
  rw [recover] at recovered
  obtain ⟨value, -, found⟩ := Option.bind_eq_some_iff.mp recovered
  obtain ⟨input, lookedUp, decoded⟩ := Option.bind_eq_some_iff.mp found
  have member := lookup_mem log value input lookedUp
  have referenced : references roots (.inl input) = [pair.1, pair.2] := by
    cases stage : position.stage <;> rw [stage] at decoded <;>
      simp only [Wire.decodeOperationInput] at decoded
    · split at decoded <;> cases decoded
    · obtain ⟨decodedPair, decodedEq, equal⟩ := Option.map_eq_some_iff.mp decoded
      rw [← Sum.inr.inj equal]
      simp only [references, Sum.elim_inl, Wire.merkleReferences, decodedEq]
    · split at decoded <;> cases decoded
    · obtain ⟨decodedPair, decodedEq, equal⟩ := Option.map_eq_some_iff.mp decoded
      rw [← Sum.inr.inj equal]
      simp only [references, Sum.elim_inl, Wire.merkleReferences, decodedEq]
  have contained : ∀ digest ∈ references roots (.inl input), digest ∈ targets (references roots) log :=
    fun digest mem => List.mem_flatMap.mpr ⟨_, member, List.mem_append_left _ mem⟩
  rw [referenced] at contained
  exact ⟨contained _ List.mem_cons_self, contained _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- Recovery under a protected root ignores every later commitment query of a good trace. -/
theorem recover_append (roots : Key → List Commit.Digest) (before later : QueryLog (Spec Response))
    (good : ¬ Bad (references roots) (later ++ before)) (root : Commit.Digest)
    (retained : root ∈ targets (references roots) before) (position : Position) :
    recover (later ++ before) root position = recover before root position := by
  induction position using (measure Position.rank).wf.induction with
  | h position ih =>
      rw [recover, recover]
      cases edge : position.parent 0 (fun _ => false) with
      | none =>
          simp only [Option.bind_some, lookup_append_protected roots before later good root retained]
      | some pair =>
          obtain ⟨parent, right⟩ := pair
          dsimp only
          rw [ih parent (position.parent_rank_lt 0 (fun _ => false) parent right edge)]
          cases recovered : recover before root parent with
          | none => rfl
          | some op =>
              cases op with
              | inl payload => rfl
              | inr children =>
                  have protectedChildren := recover_children_protected roots before root parent children
                    recovered
                  have protectedValue : (if right then children.2 else children.1) ∈
                      targets (references roots) before := by
                    cases right
                    · exact protectedChildren.1
                    · exact protectedChildren.2
                  simp only [bind, Option.bind_some,
                    lookup_append_protected roots before later good _ protectedValue]

/-- Typed challenge entries before a log change no recovered operation. -/
theorem recover_challenges (log extra : QueryLog (Spec Response))
    (challenges : ∀ entry ∈ extra, entry.1.isRight = true) (root : Commit.Digest) (position : Position) :
    recover (extra ++ log) root position = recover log root position := by
  induction extra with
  | nil => rfl
  | cons entry extra ih =>
      rcases entry with ⟨query, value⟩
      cases query with
      | inl input => cases challenges _ List.mem_cons_self
      | inr key =>
          rw [List.cons_append, recover_cons_challenge]
          exact ih fun entry member => challenges entry (List.mem_cons_of_mem _ member)

end LeanVmSecurity.Compiled.MerkleTrace

namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field MixedMerkleTree.Knowledge
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec Commit.RandomOracleTrace

/-- Words recovered under protected roots ignore every later commitment query of a good trace. -/
theorem Presentation.snapshotMessages_append {Key : Type} {Response : Key → Type}
    (roots : Key → List Commit.Digest) (before later : QueryLog (MerkleTrace.Spec Response))
    (good : ¬ Bad (MerkleTrace.references roots) (later ++ before))
    {original : Protocol} (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (table : PrefixTable PUnit (compiledCoin Commit.Digest presentation.coin))
    (retained : ∀ root ∈ presentation.prefixRoots pre, root ∈ targets (MerkleTrace.references roots) before) :
    presentation.snapshotMessages (later ++ before) pre table = presentation.snapshotMessages before pre table := by
  induction presentation with
  | refine wire projection ih => exact ih pre table retained
  | done => exact nomatch pre
  | sender encode next ih => exact ih pre.1 pre.2 _ retained
  | reveal encode next ih => exact ih pre.2 _ retained
  | merkle layout next ih =>
      apply Prod.ext
      · apply congrArg layout.decode
        apply congrArg leafMaskNat
        funext index
        simp only [MerkleTrace.snapshotMask,
          MerkleTrace.recover_append roots before later good pre.1 (retained _ List.mem_cons_self)]
      · exact ih pre.2 _ (fun root member => retained root (List.mem_cons_of_mem _ member))
  | announce encode valid next ih => exact ih pre.1 pre.2 _ retained
  | grind bits next ih => exact ih pre.2 _ retained
  | challenge move shape draw next ih =>
      cases pre with
      | inl => rfl
      | inr pair => exact congrArg (Prod.mk _) (ih pair.2 _ retained)

/-- Typed challenge entries before a log change no recovered word. -/
theorem Presentation.snapshotMessages_challenges {Key : Type} {Response : Key → Type}
    (log extra : QueryLog (MerkleTrace.Spec Response)) (challenges : ∀ entry ∈ extra, entry.1.isRight = true)
    {original : Protocol} (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (table : PrefixTable PUnit (compiledCoin Commit.Digest presentation.coin)) :
    presentation.snapshotMessages (extra ++ log) pre table = presentation.snapshotMessages log pre table := by
  induction extra with
  | nil => rfl
  | cons entry extra ih =>
      rcases entry with ⟨query, value⟩
      cases query with
      | inl input => cases challenges _ List.mem_cons_self
      | inr key =>
          rw [List.cons_append, presentation.snapshotMessages_cons_challenge]
          exact ih fun entry member => challenges entry (List.mem_cons_of_mem _ member)

/-- Some checked operation of a root's authentication, at a node of the root-only tree, differs from
its recovery from a log. -/
def rootUnexplained {Key : Type} {Response : Key → Type} (log : QueryLog (MerkleTrace.Spec Response))
    (height : ℕ) (root : Commit.Digest) (auth : Commit.MixedAuthentication height) : Bool :=
  (List.finRange (2 ^ height)).any fun index =>
    (auth.leaves.word index).isSome &&
      (extractionPathPositions 0 (fun _ => false) ⟨height, index.val, .leaf⟩).any fun u =>
        decide (u ∈ Indexed.rootPositions height) &&
          MerkleTrace.recover log root u != some (auth.leaves.operations u)

/-- Some checked operation of a prefix authentication differs from its recovery from a log. -/
def Presentation.unexplained {Key : Type} {Response : Key → Type}
    (log : QueryLog (MerkleTrace.Spec Response)) :
    {original : Protocol} → (presentation : Presentation original) →
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) →
    presentation.PrefixAuthentication pre → Bool
  | _, .refine wire _, pre, auth => wire.unexplained log pre auth
  | _, .done, pre, _ => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre, auth => (next pre.1).unexplained log pre.2 auth
  | _, @Presentation.reveal _ _ _ _ _ next, pre, auth => next.unexplained log pre.2 auth
  | _, @Presentation.merkle _ _ _ _ layout next, pre, auth =>
      rootUnexplained log layout.height pre.1 auth.1 || next.unexplained log pre.2 auth.2
  | _, @Presentation.announce _ _ _ _ _ next, pre, auth => (next pre.1).unexplained log pre.2 auth
  | _, .grind _ next, pre, auth => next.unexplained log pre.2 auth
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre, auth => match pre with
      | .inl _ => false
      | .inr ⟨_, pre⟩ => next.unexplained log pre auth

/-- On a good coherent trace, every checked operation under a protected root is recovered from the
older log. -/
theorem Presentation.unexplained_false {Key : Type} [DecidableEq Key] {Response : Key → Type}
    (roots : Key → List Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query)
    (before later : QueryLog (MerkleTrace.Spec Response))
    (coherent : Agrees table (later ++ before))
    (good : ¬ Bad (MerkleTrace.references roots) (later ++ before))
    {original : Protocol} (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (words : PrefixMessages presentation.coin pre) (auth : presentation.PrefixAuthentication pre)
    (checked : presentation.authenticatePrefixWith (fun input => table (.inl input)) pre words auth = true)
    (retained : ∀ root ∈ presentation.prefixRoots pre, root ∈ targets (MerkleTrace.references roots) before)
    (queried : ∀ input ∈ presentation.authenticationInputs pre auth,
      Bcs.cacheOf (later ++ before) (.inl input) = some (table (.inl input))) :
    presentation.unexplained before pre auth = false := by
  induction presentation with
  | refine wire projection ih => exact ih pre words auth checked retained queried
  | done => exact nomatch pre
  | sender encode next ih => exact ih pre.1 pre.2 words auth checked retained queried
  | reveal encode next ih => exact ih pre.2 words auth checked retained queried
  | merkle layout next ih =>
      obtain ⟨⟨rootChecked, -⟩, suffixChecked⟩ :=
        Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
      have leavesChecked := (Bool.and_eq_true_iff.mp rootChecked).1
      have head : rootUnexplained before layout.height pre.1 auth.1 = false := by
        unfold rootUnexplained
        rw [List.any_eq_false]
        intro index _
        rw [Bool.not_eq_true, Bool.and_eq_false_iff]
        cases known : auth.1.leaves.word index with
        | none => exact Or.inl rfl
        | some payload =>
          refine Or.inr (List.any_eq_false.mpr fun u member => ?_)
          rw [Bool.not_eq_true, Bool.and_eq_false_iff]
          by_cases position : u ∈ Indexed.rootPositions layout.height
          · obtain ⟨path, -⟩ := auth.1.leaves.check_known _ _ [] layout.height 0 (fun _ => false)
              [pre.1] leavesChecked index payload known
            have valid := (MixedMerkleTree.Knowledge.mem_positions layout.height 0 (fun _ => false) u).mp
              ((Indexed.mem_rootPositions layout.height u).mp position)
            refine Or.inr (bne_eq_false_iff_eq.mpr ?_)
            exact MerkleTrace.checkedPath_recover roots table before later coherent good layout.height
              pre.1 (retained _ List.mem_cons_self) auth.1.leaves.operations
              ⟨layout.height, index.val, .leaf⟩ path
              (fun v pathMember => queried _ (List.mem_append_left _
                (OracleAuthentication.rootInputs_contains layout.height auth.1 index payload known v
                  pathMember))) u member valid
          · exact Or.inl (decide_eq_false position)
      have tail := ih pre.2 words.2 auth.2 suffixChecked
        (fun root member => retained root (List.mem_cons_of_mem _ member))
        (fun input member => queried input (List.mem_append_right _ member))
      exact Bool.or_eq_false_iff.mpr ⟨head, tail⟩
  | announce encode valid next ih => exact ih pre.1 pre.2 words auth checked retained queried
  | grind bits next ih => exact ih pre.2 words auth checked retained queried
  | challenge move shape draw next ih =>
      cases pre with
      | inl => rfl
      | inr pair => exact ih pair.2 words.2 auth checked retained queried

/-- Unexplained checks read no typed challenge entry before the log. -/
theorem Presentation.unexplained_challenges {Key : Type} {Response : Key → Type}
    (log extra : QueryLog (MerkleTrace.Spec Response)) (challenges : ∀ entry ∈ extra, entry.1.isRight = true)
    {original : Protocol} (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (auth : presentation.PrefixAuthentication pre) :
    presentation.unexplained (extra ++ log) pre auth = presentation.unexplained log pre auth := by
  induction presentation with
  | refine wire projection ih => exact ih pre auth
  | done => exact nomatch pre
  | sender encode next ih => exact ih pre.1 pre.2 auth
  | reveal encode next ih => exact ih pre.2 auth
  | merkle layout next ih =>
      have head : rootUnexplained (extra ++ log) layout.height pre.1 auth.1 =
          rootUnexplained log layout.height pre.1 auth.1 := by
        simp only [rootUnexplained, MerkleTrace.recover_challenges log extra challenges]
      exact congrArg₂ (· || ·) head (ih pre.2 auth.2)
  | announce encode valid next ih => exact ih pre.1 pre.2 auth
  | grind bits next ih => exact ih pre.2 auth
  | challenge move shape draw next ih =>
      cases pre with
      | inl => rfl
      | inr pair => exact ih pair.2 auth

end LeanVmSecurity.Compiled

namespace LeanVmSecurity.Compiled.ChallengeSnapshot
open OracleComp OracleSpec Interaction.Oracle.Security

variable {D : Type} {R : D → Type} [DecidableEq D]

/-- Freshening prepends only entries drawn from the processed chronological log. -/
theorem freshen_prepends (log retained : QueryLog (ofFn R)) :
    ∃ later, freshen log retained = later ++ retained ∧ ∀ entry ∈ later, entry ∈ log := by
  induction log generalizing retained with
  | nil => exact ⟨[], rfl, fun _ member => nomatch member⟩
  | cons entry rest ih =>
      rw [freshen.eq_2]
      split
      · obtain ⟨later, equal, member⟩ := ih retained
        exact ⟨later, equal, fun e m => List.mem_cons_of_mem _ (member e m)⟩
      · obtain ⟨later, equal, member⟩ := ih (entry :: retained)
        refine ⟨later ++ [entry], by rw [equal, List.append_assoc]; rfl, ?_⟩
        intro e m
        rcases List.mem_append.mp m with m | m
        · exact List.mem_cons_of_mem _ (member e m)
        · rw [List.mem_singleton.mp m]
          exact List.mem_cons_self

end LeanVmSecurity.Compiled.ChallengeSnapshot

namespace LeanVmSecurity.Compiled.JointWitnessOracle
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec Commit.RandomOracleTrace ChallengeSnapshot
open scoped ENNReal

variable {S : Type} (family : Indexed.Family S) [DecidableEq (Key family)]

/-- A queried key protects every root of its strict prefix in the log that cached it. -/
theorem roots_protected (log : QueryLog (Spec family)) (key : Key family)
    (cached : Bcs.cacheOf log (.inr key) ≠ none) :
    ∀ root ∈ roots family key, root ∈ targets (MerkleTrace.references (roots family)) log := by
  intro root member
  induction log with
  | nil => exact (cached rfl).elim
  | cons entry log ih =>
      by_cases same : entry.1 = .inr key
      · rcases entry with ⟨query, value⟩
        dsimp only at same
        subst same
        exact List.mem_append_left _ (List.mem_append_left _ member)
      · have tail : Bcs.cacheOf log (.inr key) ≠ none :=
          fun absent => cached (Bcs.cacheOf_cons_eq_none.mpr ⟨same, absent⟩)
        exact List.mem_append_right _ (ih tail)

/-- A key's strict-prefix words recovered from a commitment-query log, with earlier challenges read
from the table. -/
def recoveredWords (log : QueryLog (Spec family)) (key : Key family)
    (challenges : Table S PUnit (fun s => compiledCoin Commit.Digest (Indexed.coin family s))) :
    PrefixMessages (Indexed.coin family key.1) key.2 :=
  (presentation (family.params key.1)).snapshotMessages (freshen log []) key.2
    (fun pre => challenges ⟨key.1, pre⟩)

/-- The query-awareness experiment: the adversary names a challenge key, the verifier reads its strict
ancestors and its answer, and the words come from the adversary's own commitment-query log. A win
is a column-query key with an incomplete recovered prefix whose bad event holds. -/
noncomputable def queryAwareExperiment (A : OracleComp (Spec family) (Key family)) :
    OracleComp (Spec family) Bool := do
  let named ← A.withQueryLog
  let challenges ← readChallenges family named.1
  let relation := (Indexed.witnessRefinement family).toWitnessCIRelation
  let words := recoveredWords family named.2 named.1 challenges
  return relation.isQuery named.1 && !relation.complete named.1 words &&
    relation.check named.1 words (challenges named.1)

/-- Column-query challenges carry their authored query error; every other call has zero charge. -/
noncomputable def queryKeyError : ByteArray ⊕ Key family → ℝ≥0∞
  | .inl _ => 0
  | .inr key => if (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key then
      Indexed.witnessQueryError family key else 0

/-- On a nonexceptional trace, a query-awareness win is a bad event at a queried column-query key on
the prefix frozen before that key's first query. -/
theorem queryAware_frozenBad (A : OracleComp (Spec family) (Key family))
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query)
    (good : ¬ Bad (MerkleTrace.references (roots family))
      (freshen (tableQueryLog (queryAwareExperiment family A) table) []))
    (won : evalWithAnswerFn (QueryImpl.ofFn table) (queryAwareExperiment family A) = true) :
    ∃ key, ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (queryAwareExperiment family A) table ∧
      (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key = true ∧
      FrozenBad family (queryAwareExperiment family A) key table := by
  classical
  let relation := (Indexed.witnessRefinement family).toWitnessCIRelation
  let key := evalWithAnswerFn (QueryImpl.ofFn table) A
  let logA := tableQueryLog A table
  let challenges := evalWithAnswerFn (QueryImpl.ofFn table) (readChallenges family key)
  have log : tableQueryLog (queryAwareExperiment family A) table =
      logA ++ (WitnessRandomOracle.verificationKeys key).map
        (fun q => (⟨.inr q, table (.inr q)⟩ : (query : ByteArray ⊕ Key family) × (Spec family).Range query)) := by
    simp only [queryAwareExperiment, tableQueryLog_bind, tableLog_withQueryLog, eval_withQueryLog,
      tableQueryLog_pure, List.append_nil, readChallenges_log, logA, key]
  have result : evalWithAnswerFn (QueryImpl.ofFn table) (queryAwareExperiment family A) =
      (relation.isQuery key && !relation.complete key (recoveredWords family logA key challenges) &&
        relation.check key (recoveredWords family logA key challenges) (challenges key)) := by
    have named : evalWithAnswerFn (QueryImpl.ofFn table) A.withQueryLog = (key, logA) :=
      eval_withQueryLog A table
    simp only [queryAwareExperiment, evalWithAnswerFn_bind]
    rw [named]
    rfl
  rw [result] at won
  obtain ⟨⟨query, -⟩, bad⟩ := Bool.and_eq_true_iff.mp won |>.imp_left Bool.and_eq_true_iff.mp
  have target : challenges key = table (.inr key) :=
    readChallenges_agrees family key table key (WitnessRandomOracle.target_mem_verificationKeys key)
  have queried : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (queryAwareExperiment family A) table := by
    rw [log]
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨key, WitnessRandomOracle.target_mem_verificationKeys key, rfl⟩)
  refine ⟨key, queried, query, ?_⟩
  have readWords : recoveredWords family logA key challenges =
      (presentation (family.params key.1)).snapshotMessages (freshen logA []) key.2
        (fun pre => table (.inr ⟨key.1, pre⟩)) := by
    apply Presentation.snapshotMessages_congr
    intro pre member
    exact readChallenges_agrees family key table ⟨key.1, pre⟩
      (List.mem_append_left _ (List.mem_map.mpr ⟨pre, member, rfl⟩))
  let challengeLog := (WitnessRandomOracle.verificationKeys key).map
    (fun q => (⟨.inr q, table (.inr q)⟩ : (query : ByteArray ⊕ Key family) × (Spec family).Range query))
  obtain ⟨extra, extraEq, extraMember⟩ := freshen_prepends challengeLog (freshen logA [])
  have extraChallenges : ∀ entry ∈ extra, entry.1.isRight = true := by
    intro entry member
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp (extraMember entry member)
    rfl
  have fullLog : freshen (tableQueryLog (queryAwareExperiment family A) table) [] =
      extra ++ freshen logA [] := by
    rw [log, freshen_append, extraEq]
  obtain ⟨later, split⟩ := freshen_tableLog_split (queryAwareExperiment family A) table (.inr key) queried
  have frozen : (presentation (family.params key.1)).snapshotMessages (freshen logA []) key.2
      (fun pre => table (.inr ⟨key.1, pre⟩)) = frozenWords family (queryAwareExperiment family A) table key := by
    rw [← Presentation.snapshotMessages_challenges (freshen logA []) extra extraChallenges, ← fullLog, split,
      Presentation.snapshotMessages_append (roots family) _ later (split ▸ good)]
    · rw [Presentation.snapshotMessages_cons_challenge]
      rfl
    · intro root member
      exact MerkleTrace.challenge_root_protected (roots family) _ key _ root member
  rw [target, readWords, frozen] at bad
  exact (relation.check_iff _ _ _).mp bad

/-- On nonexceptional traces, query-awareness wins pay the summed query errors of the queried
column-query keys. -/
theorem good_queryAware_le_weighted (A : OracleComp (Spec family) (Key family)) (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound (queryAwareExperiment family A) ⟨queryKeyError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (queryAwareExperiment family A).withQueryLog).run' ∅}[
      result.1 = true ∧ ¬ Bad (MerkleTrace.references (roots family)) (freshen result.2 [])] ≤
        budget := by
  classical
  apply prEvent_randomOracle_le_of_bad_queries_weighted (queryAwareExperiment family A).withQueryLog
    (queryKeyError family) budget ((costBound_withQueryLog_iff _ _ _).mpr bounded) _
    (fun query table => match query with
      | .inl _ => False
      | .inr key => (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key = true ∧
          FrozenBad family (queryAwareExperiment family A) key table)
  · intro query table
    cases query with
    | inl input => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le
    | inr key =>
        cases kind : (Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key with
        | true =>
            simp only [queryKeyError, kind, ↓reduceIte, true_and]
            exact frozenBad_density family (queryAwareExperiment family A) key table
        | false =>
            have empty : ∀ value, ¬ ((Indexed.witnessRefinement family).toWitnessCIRelation.isQuery key = true ∧
                FrozenBad family (queryAwareExperiment family A) key (Function.update table (.inr key) value)) :=
              fun _ bad => Bool.noConfusion (kind.symm.trans bad.1)
            simpa only [queryKeyError, kind, Bool.false_eq_true, ↓reduceIte] using
              (prEvent_eq_zero_of_forall_not _ _ empty).le
  · intro table event
    rw [eval_withQueryLog] at event
    obtain ⟨key, queried, query, bad⟩ := queryAware_frozenBad family A table event.2 event.1
    refine ⟨⟨.inr key, table (.inr key)⟩, ?_, query, bad⟩
    rw [tableLog_withQueryLog]
    exact queried

/-- With the adversary's commitment-query log as its listed inputs, a column-query escape on the
recovered words costs the summed query errors of its column-query calls plus the chronological
hash-exception term. -/
theorem queryAware_le (A : OracleComp (Spec family) (Key family))
    (queries : ℕ) (bounded : IsTotalQueryBound (queryAwareExperiment family A) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (roots family key).length ≤ rootCount)
    (budget : ℝ≥0∞)
    (weighted : WorstCaseCostBound (queryAwareExperiment family A) ⟨queryKeyError family⟩ budget) :
    Pr{let won ← (simulateQ randomOracle (queryAwareExperiment family A)).run' ∅}[won = true] ≤
      budget + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  classical
  let run := (simulateQ randomOracle (queryAwareExperiment family A).withQueryLog).run' ∅
  have projection : Prod.fst <$> run = (simulateQ randomOracle (queryAwareExperiment family A)).run' ∅ := by
    have eq := congrArg (fun computation => Prod.fst <$> computation)
      (randomOracle_fresh_log (queryAwareExperiment family A))
    simpa only [Functor.map_map, Function.comp_def, handler_output, Bcs.cacheOf_nil, run] using eq
  have exception : Pr{let result ← run}[Bad (MerkleTrace.references (roots family)) (freshen result.2 [])] ≤
      ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
    have bound := MerkleTrace.exception_probability_le (roots family) rootCount boundedRoots
      (queryAwareExperiment family A) queries bounded
    rw [← randomOracle_fresh_log] at bound
    simpa only [prEvent_map] using bound
  have split := prEvent_le_prEvent_add_prEvent_and_not run
    (fun result => result.1 = true)
    (fun result => Bad (MerkleTrace.references (roots family)) (freshen result.2 []))
  have bound := split.trans (add_le_add exception (good_queryAware_le_weighted family A budget weighted))
  rw [← projection, prEvent_map]
  exact bound.trans_eq (add_comm _ _)

/-- The opening-awareness experiment: the adversary outputs an authenticated prefix; the verifier reads
the key's challenges and checks every revealed path through the oracle. A win is a passing check
with some checked operation that differs from its recovery from the adversary's own
commitment-query log. -/
noncomputable def openingAwareExperiment (A : OracleComp (Spec family) (Output family)) :
    OracleComp (Spec family) Bool := do
  let named ← A.withQueryLog
  let output := named.1
  let _ ← readChallenges family output.1
  let authenticated ← OracleAuthentication.checkPrefix (presentation (family.params output.1.1))
    output.1.2 output.2.1 output.2.2
  return authenticated &&
    (presentation (family.params output.1.1)).unexplained (freshen named.2 []) output.1.2 output.2.2

/-- An opening-awareness win needs a chronological hash exception. -/
theorem openingAware_exception (A : OracleComp (Spec family) (Output family))
    (table : (query : ByteArray ⊕ Key family) → (Spec family).Range query)
    (won : evalWithAnswerFn (QueryImpl.ofFn table) (openingAwareExperiment family A) = true) :
    Bad (MerkleTrace.references (roots family))
      (freshen (tableQueryLog (openingAwareExperiment family A) table) []) := by
  classical
  by_contra good
  let output := evalWithAnswerFn (QueryImpl.ofFn table) A
  let logA := tableQueryLog A table
  let key := output.1
  let present := presentation (family.params key.1)
  let challengeLog := (WitnessRandomOracle.verificationKeys key).map
    (fun q => (⟨.inr q, table (.inr q)⟩ : (query : ByteArray ⊕ Key family) × (Spec family).Range query))
  let hashLog := tableQueryLog (OracleAuthentication.checkPrefix present key.2 output.2.1 output.2.2) table
  have named : evalWithAnswerFn (QueryImpl.ofFn table) A.withQueryLog = (output, logA) :=
    eval_withQueryLog A table
  have log : tableQueryLog (openingAwareExperiment family A) table = logA ++ (challengeLog ++ hashLog) := by
    simp only [openingAwareExperiment, tableQueryLog_bind, tableLog_withQueryLog]
    rw [named]
    simp only [readChallenges_log, tableQueryLog_pure, List.append_nil]
    rfl
  have result : evalWithAnswerFn (QueryImpl.ofFn table) (openingAwareExperiment family A) =
      (present.authenticatePrefixWith (fun input => table (.inl input)) key.2 output.2.1 output.2.2 &&
        present.unexplained (freshen logA []) key.2 output.2.2) := by
    simp only [openingAwareExperiment, evalWithAnswerFn_bind]
    rw [named]
    simp only [evalWithAnswerFn_pure, OracleAuthentication.checkPrefix_eq]
    rfl
  rw [result] at won
  obtain ⟨checked, unexplained⟩ := Bool.and_eq_true_iff.mp won
  obtain ⟨challengeFresh, challengeEq, challengeMember⟩ := freshen_prepends challengeLog (freshen logA [])
  obtain ⟨hashFresh, hashEq, -⟩ := freshen_prepends hashLog (freshen challengeLog (freshen logA []))
  have fullLog : freshen (tableQueryLog (openingAwareExperiment family A) table) [] =
      hashFresh ++ (challengeFresh ++ freshen logA []) := by
    rw [log, ← List.append_assoc, freshen_append, freshen_append, hashEq, challengeEq]
  have challengeOnly : ∀ entry ∈ challengeFresh, entry.1.isRight = true := by
    intro entry member
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp (challengeMember entry member)
    rfl
  have coherent := freshen_agrees table (tableQueryLog (openingAwareExperiment family A) table) []
    (tableLog_agrees _ table) (fun _ h => nomatch h)
  rw [fullLog] at coherent good
  have keyCached : Bcs.cacheOf (challengeFresh ++ freshen logA []) (.inr key) ≠ none := by
    rw [← challengeEq]
    exact freshen_records_key challengeLog (freshen logA []) ⟨.inr key, table (.inr key)⟩
      (List.mem_map.mpr ⟨key, WitnessRandomOracle.target_mem_verificationKeys key, rfl⟩)
  have cleared := present.unexplained_false (roots family) table (challengeFresh ++ freshen logA [])
    hashFresh coherent good key.2 output.2.1 output.2.2 checked
    (fun root member => roots_protected family _ key keyCached root member)
    (fun input member => by
      have hashed := OracleAuthentication.checkPrefix_queried present key.2 output.2.1 output.2.2 table input
        member
      have logged : (⟨.inl input, table (.inl input)⟩ : (query : ByteArray ⊕ Key family) ×
          (Spec family).Range query) ∈ tableQueryLog (openingAwareExperiment family A) table := by
        rw [log]
        exact List.mem_append_right _ (List.mem_append_right _ hashed)
      rw [← fullLog]
      exact freshen_tableLog_known (openingAwareExperiment family A) table _ logged)
  rw [Presentation.unexplained_challenges (freshen logA []) challengeFresh challengeOnly] at cleared
  rw [cleared] at unexplained
  exact Bool.false_ne_true unexplained

/-- With the adversary's commitment-query log as its listed inputs, an authenticated opening that
differs from the recovered operation costs only the chronological hash-exception term. -/
theorem openingAware_le (A : OracleComp (Spec family) (Output family))
    (queries : ℕ) (bounded : IsTotalQueryBound (openingAwareExperiment family A) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (roots family key).length ≤ rootCount) :
    Pr{let won ← (simulateQ randomOracle (openingAwareExperiment family A)).run' ∅}[won = true] ≤
      ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  classical
  let run := (simulateQ randomOracle (openingAwareExperiment family A).withQueryLog).run' ∅
  have projection : Prod.fst <$> run = (simulateQ randomOracle (openingAwareExperiment family A)).run' ∅ := by
    have eq := congrArg (fun computation => Prod.fst <$> computation)
      (randomOracle_fresh_log (openingAwareExperiment family A))
    simpa only [Functor.map_map, Function.comp_def, handler_output, Bcs.cacheOf_nil, run] using eq
  have exception : Pr{let result ← run}[Bad (MerkleTrace.references (roots family)) (freshen result.2 [])] ≤
      ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
    have bound := MerkleTrace.exception_probability_le (roots family) rootCount boundedRoots
      (openingAwareExperiment family A) queries bounded
    rw [← randomOracle_fresh_log] at bound
    simpa only [prEvent_map] using bound
  have goodWins : Pr{let result ← run}[result.1 = true ∧
      ¬ Bad (MerkleTrace.references (roots family)) (freshen result.2 [])] ≤ queries * 0 := by
    apply prEvent_randomOracle_le_of_bad_queries (openingAwareExperiment family A).withQueryLog queries
      ((isTotalQueryBound_withQueryLog_iff _ _).mpr bounded) _ (fun _ _ => False) 0
    · intro query table
      exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le
    · intro table event
      rw [eval_withQueryLog] at event
      exact (event.2 (openingAware_exception family A table event.1)).elim
  have split := prEvent_le_prEvent_add_prEvent_and_not run
    (fun result => result.1 = true)
    (fun result => Bad (MerkleTrace.references (roots family)) (freshen result.2 []))
  rw [← projection, prEvent_map]
  simpa only [mul_zero, add_zero] using split.trans (add_le_add exception goodWins)

end LeanVmSecurity.Compiled.JointWitnessOracle
