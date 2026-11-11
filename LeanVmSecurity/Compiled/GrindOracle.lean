/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.RecordOracle
public import LeanVmSecurity.Compiled.GrindKeys
public import VCVio.OracleComp.EvalDist.Sum

/-! Query grinding in the record game. In the random-oracle model, the squeeze that WHIR grinding
discards before a challenge is part of that challenge's oracle answer: its low seventeen bits are the
answer's grinding probe, and a record grinds (`Indexed.Grinds`) at the probes the log records. A record
that grinds and wins is bad at a key of its own path whose probe passed, so a key drawn after a 17-bit
nonce pays `2^-17` times its error. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec Commit.RandomOracleTrace ChallengeSnapshot
open scoped ENNReal

/-- Every setup announcement on a compiled path is valid. -/
def Presentation.announced : {original : Protocol} → (presentation : Presentation original) →
    (StandardBcs.compile Commit.Digest presentation.coin).tree.ExecutionPath → Prop
  | _, .refine wire _, path => wire.announced path
  | _, .done, _ => True
  | _, @Presentation.sender _ _ _ _ next, path => (next path.1).announced path.2
  | _, @Presentation.reveal _ _ _ _ _ next, path => next.announced path.2
  | _, @Presentation.merkle _ _ _ _ _ next, path => next.announced path.2
  | _, @Presentation.announce _ _ _ _ valid next, path => valid path.1 ∧ (next path.1).announced path.2
  | _, .grind _ next, path => next.announced path.2
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, path => next.announced path.2

/-- A uniform 17-bit probe is zero with probability `2^-17`, independently of the challenge. -/
theorem prEvent_probe_le {α : Type} [SampleableType α] (event : α → Prop) (error : ℝ≥0∞)
    (bounded : Pr{let x ← ($ᵗ α : ProbComp α)}[event x] ≤ error) :
    Pr{let z ← ($ᵗ (α × GrindProbe) : ProbComp _)}[event z.1 ∧ z.2 = 0] ≤
      error * ((2 : ℝ≥0∞) ^ 17)⁻¹ := by
  classical
  rw [← SampleableType.prEvent_uniformSample_pair_of_bijective (g := fun y x => (x, y))
    (Equiv.prodComm GrindProbe α).bijective]
  rw [prEvent_bind_eq_tsum_prEvent]
  have each : ∀ y : GrindProbe,
      Pr{let x ← ($ᵗ α : ProbComp α)}[event x ∧ y = 0] ≤ if y = 0 then error else 0 := by
    intro y
    split
    · exact (prEvent_mono _ _ _ fun _ both => both.1).trans bounded
    · exact (prEvent_eq_zero_of_forall_not _ _ fun _ both => by simp_all).le
  calc _ ≤ ∑' y, Pr{let z ← ($ᵗ GrindProbe : ProbComp _)}[z = y] *
          (if y = 0 then error else 0) := ENNReal.tsum_le_tsum fun y => by gcongr; exact each y
    _ = Pr{let z ← ($ᵗ GrindProbe : ProbComp _)}[z = 0] * error := by
        simp only [mul_ite, mul_zero]
        exact tsum_ite_eq 0 _
    _ = error * ((2 : ℝ≥0∞) ^ 17)⁻¹ := by
        rw [SampleableType.prEvent_uniformSample, mul_comm]
        congr 1
        simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div]

namespace RecordOracle

variable {S : Type} (family : Indexed.Family S) [DecidableEq (JointWitnessOracle.Key family)]

/-- The grinding probes recorded in a log; unrecorded keys read zero. -/
noncomputable def logProbes (log : QueryLog (JointWitnessOracle.Spec family)) :
    JointWitnessOracle.Key family → GrindProbe :=
  fun key => ((Bcs.cacheOf (freshen log []) (.inr key)).getD (Classical.arbitrary _)).2

/-- The logged probes return every recorded probe of an actual execution. -/
theorem logProbes_eq {α : Type} (program : OracleComp (JointWitnessOracle.Spec family) α)
    (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)
    (key : JointWitnessOracle.Key family)
    (member : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog program table) :
    logProbes family (tableQueryLog program table) key = (table (.inr key)).2 := by
  unfold logProbes
  rw [freshen_tableLog_known program table _ member]
  rfl

/-- Accepted extraction failure in the grinding record game: some listed proof's transcript and opening
verify at the logged answers, its announcement is valid, its seed is the program's, it grinds at the
logged probes, and the extractor reading the dictionary of the adversary's log fails the input relation. -/
def FailsGrind (bytecode : ByteArray) (result : List (Indexed.Proof family) ×
    List (Commit.Digest × ByteArray) × QueryLog (JointWitnessOracle.Spec family)) : Prop :=
  ∃ proof ∈ result.1,
    Indexed.openingVerify (logHash family result.2.2) family (logTable family result.2.2) proof ∧
      (presentation (family.params proof.1)).announced proof.2.1 ∧
      bytecode = Commit.programBytes family.program ∧
      Indexed.Grinds family (logProbes family result.2.2) proof ∧
      ¬ (Compose.inputState (family.params proof.1)).holds
        (Indexed.compositeExtractor (logHash family result.2.2) family (fun _ : PUnit => proof)
          (Indexed.dictionaryExtractor result.2.1) PUnit.unit)

/-- A grinding record-game win: some listed record grinds at the logged probes and is unaware or wins
the witness game. -/
def WinGrind (result : List (Indexed.Proof family) × List (Commit.Digest × ByteArray) ×
    QueryLog (JointWitnessOracle.Spec family)) : Prop :=
  ∃ proof ∈ result.1, Indexed.Grinds family (logProbes family result.2.2) proof ∧
    (Indexed.Aware (logHash family result.2.2) family result.2.1 (logTable family result.2.2) proof ∨
      Indexed.WitnessBad (logHash family result.2.2) family result.2.1 (logTable family result.2.2) proof)

/-- Accepted extraction failure of a grinding record is a grinding win. -/
theorem failsGrind_win (bytecode : ByteArray) (result : List (Indexed.Proof family) ×
    List (Commit.Digest × ByteArray) × QueryLog (JointWitnessOracle.Spec family))
    (fails : FailsGrind family bytecode result) : WinGrind family result := by
  obtain ⟨proof, member, opened, -, -, grinds, failed⟩ := fails
  exact ⟨proof, member, grinds, failure_win family result proof ⟨opened, failed⟩⟩

/-- A queried key is bad on its frozen prefix and, when drawn after a 17-bit nonce, has a zero probe. -/
def GrindBad {α : Type} (program : OracleComp (JointWitnessOracle.Spec family) α)
    (key : JointWitnessOracle.Key family)
    (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query) :
    Prop :=
  JointWitnessOracle.FrozenBad family program key table ∧
    ((presentation (family.params key.1)).keyGrind key.2 none = some 17 → (table (.inr key)).2 = 0)

/-- The charge of a key: its authored error, times `2^-17` when it is drawn after a 17-bit nonce. -/
noncomputable def grindError (key : JointWitnessOracle.Key family) : ℝ≥0∞ :=
  open Classical in
  Indexed.witnessQueryError family key *
    if (presentation (family.params key.1)).keyGrind key.2 none = some 17 then ((2 : ℝ≥0∞) ^ 17)⁻¹ else 1

/-- Raw hash calls are free; challenge calls pay their grinding charge. -/
noncomputable def grindQueryError : ByteArray ⊕ JointWitnessOracle.Key family → ℝ≥0∞
  | .inl _ => 0
  | .inr key => grindError family key

/-- The grinding bad event has density at most the key's grinding charge. -/
theorem grindBad_density {α : Type} (program : OracleComp (JointWitnessOracle.Spec family) α)
    (key : JointWitnessOracle.Key family)
    (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query) :
    Pr{let value ← ($ᵗ (key.Challenge × GrindProbe) :
        ProbComp (key.Challenge × GrindProbe))}[
      GrindBad family program key (Function.update table (.inr key) value)] ≤ grindError family key := by
  classical
  unfold grindError
  split
  · rename_i grinds
    simp only [GrindBad, JointWitnessOracle.FrozenBad, JointWitnessOracle.frozenWords_update,
      Function.update_self, grinds, forall_const]
    exact prEvent_probe_le _ _ (((Indexed.witnessRefinement family).toWitnessCIRelation.bad_bound key
      (JointWitnessOracle.frozenWords family program table key)).trans (Indexed.witness_error_le family key))
  · rw [mul_one]
    exact (prEvent_mono _ _ _ fun _ bad => bad.1).trans
      (JointWitnessOracle.frozenBad_density family program key table)

section Frozen
variable (table : (query : ByteArray ⊕ JointWitnessOracle.Key family) → (JointWitnessOracle.Spec family).Range query)

/-- On a nonexceptional trace, a grinding win is a grinding bad event at a queried key. -/
theorem experiment_grindBad (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (good : ¬ Bad (MerkleTrace.references (JointWitnessOracle.roots family))
      (freshen (tableQueryLog (experiment family A) table) []))
    (won : WinGrind family (evalWithAnswerFn (QueryImpl.ofFn table) (experiment family A))) :
    ∃ key, ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table ∧
      GrindBad family (experiment family A) key table := by
  rw [experiment_eval] at won
  obtain ⟨proof, member, grinds, events⟩ := won
  have found : ∃ key ∈ Indexed.recordKeys family proof,
      ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (experiment family A) table ∧
        JointWitnessOracle.FrozenBad family (experiment family A) key table := by
    rcases events with (unexplained | escape) | witness
    · exact (unexplained_false family table A good proof member
        (unexplained_table family table _ _ proof member unexplained)).elim
    · exact query_frozenBad family table A good proof member (incompleteQuery_table family table _ _ proof member escape)
    · exact witness_frozenBad family table A good proof member (witnessBad_table family table _ _ proof member witness)
  obtain ⟨key, keyMember, logged, bad⟩ := found
  refine ⟨key, logged, bad, fun grind => ?_⟩
  have read : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog (recordsReads family
      (MerkleTrace.logEntries (freshen (tableQueryLog A table) [])) (evalWithAnswerFn (QueryImpl.ofFn table) A))
      table := by
    rw [recordsReads_log]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨key, List.mem_flatMap.mpr ⟨proof, member, keyMember⟩, rfl⟩)
  have passes := grinds key keyMember 17 grind
  rw [logProbes_eq family _ table key read] at passes
  exact Fin.ext (by rw [Fin.val_zero]; simpa only [Nat.mod_eq_of_lt (table (.inr key)).2.isLt] using passes)

end Frozen

/-- Good-trace grinding wins are bounded by the summed grinding charges along each run. -/
theorem good_experimentGrind_le_weighted
    (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (budget : ℝ≥0∞)
    (bounded : WorstCaseCostBound (experiment family A) ⟨grindQueryError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment family A).withQueryLog).run' ∅}[
      WinGrind family result.1 ∧
        ¬ Bad (MerkleTrace.references (JointWitnessOracle.roots family)) (freshen result.2 [])] ≤ budget := by
  classical
  apply prEvent_randomOracle_le_of_bad_queries_weighted (experiment family A).withQueryLog
    (grindQueryError family) budget ((costBound_withQueryLog_iff _ _ _).mpr bounded) _
    (fun query table => match query with
      | .inl _ => False
      | .inr key => GrindBad family (experiment family A) key table)
  · intro query table
    cases query with
    | inl input => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le
    | inr key => exact grindBad_density family (experiment family A) key table
  · intro table event
    rw [eval_withQueryLog] at event
    obtain ⟨key, queried, bad⟩ := experiment_grindBad family table A event.2 event.1
    refine ⟨⟨.inr key, table (.inr key)⟩, ?_, bad⟩
    rw [tableLog_withQueryLog]
    exact queried

/-- Some listed record grinds and is unaware or wins the witness game with probability at most the
summed grinding charges of the challenge calls plus the chronological hash-exception bound. -/
theorem experimentGrind_le_weighted
    (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family A) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (JointWitnessOracle.roots family key).length ≤ rootCount)
    (budget : ℝ≥0∞)
    (weighted : WorstCaseCostBound (experiment family A) ⟨grindQueryError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment family A)).run' ∅}[WinGrind family result] ≤
      budget + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) := by
  classical
  let run := (simulateQ randomOracle (experiment family A).withQueryLog).run' ∅
  have projection : Prod.fst <$> run = (simulateQ randomOracle (experiment family A)).run' ∅ := by
    have eq := congrArg (fun computation => Prod.fst <$> computation) (randomOracle_fresh_log (experiment family A))
    simpa only [Functor.map_map, Function.comp_def, handler_output, Bcs.cacheOf_nil, run] using eq
  have split := prEvent_le_prEvent_add_prEvent_and_not run
    (fun result => WinGrind family result.1)
    (fun result => Bad (MerkleTrace.references (JointWitnessOracle.roots family)) (freshen result.2 []))
  have exception := MerkleTrace.exception_probability_le (JointWitnessOracle.roots family) rootCount boundedRoots
    (experiment family A) queries bounded
  rw [← randomOracle_fresh_log] at exception
  have bound := split.trans (add_le_add (by simpa only [prEvent_map] using exception)
    (good_experimentGrind_le_weighted family A budget weighted))
  rw [← projection, prEvent_map]
  exact bound.trans_eq (add_comm _ _)

/-- Some listed record grinds and is unaware with probability at most the grinding record-game bound. -/
theorem awareGrind_le_weighted
    (A : OracleComp (JointWitnessOracle.Spec family) (List (Indexed.Proof family)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family A) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (JointWitnessOracle.roots family key).length ≤ rootCount)
    (budget : ℝ≥0∞)
    (weighted : WorstCaseCostBound (experiment family A) ⟨grindQueryError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment family A)).run' ∅}[
      ∃ proof ∈ result.1, Indexed.Grinds family (logProbes family result.2.2) proof ∧
        Indexed.Aware (logHash family result.2.2) family result.2.1 (logTable family result.2.2) proof] ≤
      budget + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) :=
  (prEvent_mono _ _ _ (fun _ aware =>
    let ⟨proof, member, grinds, unaware⟩ := aware; ⟨proof, member, grinds, Or.inl unaware⟩)).trans
    (experimentGrind_le_weighted family A queries bounded rootCount boundedRoots budget weighted)

/-- Random-oracle knowledge soundness of one compiled proof with grinding at the oracle's probes: it
verifies and grinds while the extractor reading the dictionary of the adversary's own commitment-query
log fails, with probability at most the summed grinding charges plus the hash-exception bound. -/
theorem knowledgeSoundnessGrind_le_weighted (bytecode : ByteArray)
    (A : OracleComp (JointWitnessOracle.Spec family) (Indexed.Proof family))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment family ((fun proof => [proof]) <$> A)) queries)
    (rootCount : ℕ) (boundedRoots : ∀ key, (JointWitnessOracle.roots family key).length ≤ rootCount)
    (budget : ℝ≥0∞) (weighted : WorstCaseCostBound (experiment family ((fun proof => [proof]) <$> A))
      ⟨grindQueryError family⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment family ((fun proof => [proof]) <$> A))).run' ∅}[
      FailsGrind family bytecode result] ≤
      budget + ((max 2 rootCount + 1) * queries * queries : ℕ) / (2 ^ 256 : ℝ≥0∞) :=
  (prEvent_mono _ _ _ (fun result fails => failsGrind_win family bytecode result fails)).trans
    (experimentGrind_le_weighted family _ queries bounded rootCount boundedRoots budget weighted)

end RecordOracle

end LeanVmSecurity.Compiled
