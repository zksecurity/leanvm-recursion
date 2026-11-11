/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Soundness
public import LeanVmSecurity.Compiled.WitnessRandomOracle

/-! The batching game of the headline against a random oracle. `BatchEscape setup challenges` is the
headline's event at `Batch.challengeTable setup`; with a lazily sampled challenge oracle it is won
only by a bad answer at a challenge call, because the fixed relation `Batch.Bad` reads the table at
strict ancestors only. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Recursion.Batch
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StateRestoration
open OracleComp OracleSpec
open scoped ENNReal

attribute [local instance] Protocol.RingSwitch.sampleableE

variable (setup : Setup)

/-- A batching challenge key: the child inputs and the strict prefix of the batching path. -/
abbrev Key := StateRestoration.Key (List (Input setup)) PUnit (coin setup)

/-- The batching challenge oracle answers each key with its typed challenge. -/
abbrev Spec := OracleSpec.ofFn fun key : Key setup => key.Challenge

variable [DecidableEq (Key setup)]

/-- A key is bad for a table when its answer completes a rank-selected false-to-true step. -/
def KeyBad (key : Key setup) (table : (key : Key setup) → key.Challenge) : Prop :=
  ∃ r, Bad setup table r key (table key)

/-- The exact density of the bad event at a key: the worst uniform-answer probability over every
assignment of the other keys. -/
noncomputable def density (key : Key setup) : ℝ≥0∞ :=
  ⨆ table : (key : Key setup) → key.Challenge,
    Pr{let value ← ($ᵗ key.Challenge : ProbComp key.Challenge)}[∃ r, Bad setup table r key value]

/-- The challenge keys the escape event reads for one transcript: every path key and its strict ancestors. -/
def readKeys (transcript : Transcript setup) : List (Key setup) :=
  (CorrelationIntractable.proofKeys (coin setup) transcript).flatMap fun key =>
    (CorrelationIntractable.strictAncestors (coin setup key.1) key.2).map (fun pre => ⟨key.1, pre⟩) ++ [key]

/-- The batching game against a random oracle: the adversary outputs transcripts and the verifier reads
every challenge the escape event reads. -/
noncomputable def experiment (A : OracleComp (Spec setup) (List (Transcript setup))) :
    OracleComp (Spec setup) (List (Transcript setup) × ((key : Key setup) → key.Challenge)) := do
  let transcripts ← A
  let table ← Compiled.WitnessRandomOracle.readTable (fun key => Classical.arbitrary key.Challenge)
    (transcripts.flatMap (readKeys setup))
  return (transcripts, table)

omit [DecidableEq (Key setup)] in
/-- A transcript escapes under a table read at its keys exactly when it escapes under the full table. -/
theorem escape_congr (transcript : Transcript setup) (table other : (key : Key setup) → key.Challenge)
    (agree : ∀ key ∈ readKeys setup transcript, table key = other key) :
    BatchEscape setup table transcript ↔ BatchEscape setup other transcript := by
  unfold BatchEscape
  apply exists_congr; intro r
  apply and_congr Iff.rfl
  apply exists_congr; intro key
  constructor
  · rintro ⟨selected, bad⟩
    have member : key ∈ CorrelationIntractable.proofKeys (coin setup) transcript :=
      List.mem_of_getElem? selected
    have self := agree key (List.mem_flatMap.mpr ⟨key, member, List.mem_append_right _ List.mem_cons_self⟩)
    refine ⟨selected, ?_⟩
    rw [← self]
    exact (Bad_congr setup table other r key _ (fun ancestor ancestorMember =>
      agree _ (List.mem_flatMap.mpr ⟨key, member, List.mem_append_left _
        (List.mem_map.mpr ⟨ancestor, ancestorMember, rfl⟩)⟩))).mp bad
  · rintro ⟨selected, bad⟩
    have member : key ∈ CorrelationIntractable.proofKeys (coin setup) transcript :=
      List.mem_of_getElem? selected
    have self := agree key (List.mem_flatMap.mpr ⟨key, member, List.mem_append_right _ List.mem_cons_self⟩)
    refine ⟨selected, ?_⟩
    rw [self]
    exact (Bad_congr setup table other r key _ (fun ancestor ancestorMember =>
      agree _ (List.mem_flatMap.mpr ⟨key, member, List.mem_append_left _
        (List.mem_map.mpr ⟨ancestor, ancestorMember, rfl⟩)⟩))).mpr bad

/-- Resampling a key's own answer leaves its strict-ancestor relation fixed, so its bad event has at
most the exact density. -/
theorem keyBad_density (key : Key setup) (table : (key : Key setup) → key.Challenge) :
    Pr{let value ← ($ᵗ key.Challenge : ProbComp key.Challenge)}[
      KeyBad setup key (Function.update table key value)] ≤ density setup key := by
  classical
  refine le_trans (le_of_eq ?_) (le_iSup (fun table : (key : Key setup) → key.Challenge =>
    Pr{let value ← ($ᵗ key.Challenge : ProbComp key.Challenge)}[∃ r, Bad setup table r key value]) table)
  congr 2
  funext value
  simp only [KeyBad, Function.update_self]
  apply propext
  apply exists_congr; intro r
  apply Bad_congr
  intro ancestor member
  apply Function.update_of_ne
  intro same
  have equal : ancestor = key.2 := congrArg Sigma.snd same
  exact CorrelationIntractable.not_mem_strictAncestors _ key.2 (equal ▸ member)

/-- A win in the batching game is a bad answer at a read challenge key. -/
theorem experiment_keyBad (A : OracleComp (Spec setup) (List (Transcript setup)))
    (table : (key : Key setup) → key.Challenge)
    (won : ∃ transcript ∈ (evalWithAnswerFn (QueryImpl.ofFn table) (experiment setup A)).1,
      BatchEscape setup (evalWithAnswerFn (QueryImpl.ofFn table) (experiment setup A)).2 transcript) :
    ∃ entry ∈ tableQueryLog (experiment setup A) table, KeyBad setup entry.1 table := by
  classical
  let transcripts := evalWithAnswerFn (QueryImpl.ofFn table) A
  let keys := transcripts.flatMap (readKeys setup)
  have result : evalWithAnswerFn (QueryImpl.ofFn table) (experiment setup A) =
      (transcripts, evalWithAnswerFn (QueryImpl.ofFn table)
        (Compiled.WitnessRandomOracle.readTable (fun key => Classical.arbitrary key.Challenge) keys)) := by
    simp only [experiment, evalWithAnswerFn_bind, evalWithAnswerFn_pure, transcripts, keys]
  have log : tableQueryLog (experiment setup A) table =
      tableQueryLog A table ++ keys.map (fun key => ⟨key, table key⟩) := by
    simp only [experiment, tableQueryLog_bind, tableQueryLog_pure, List.append_nil,
      Compiled.WitnessRandomOracle.readTable_log, transcripts, keys]
  rw [result] at won
  obtain ⟨transcript, member, escape⟩ := won
  have agree : ∀ key ∈ readKeys setup transcript, evalWithAnswerFn (QueryImpl.ofFn table)
      (Compiled.WitnessRandomOracle.readTable (fun key => Classical.arbitrary key.Challenge) keys) key =
        table key := fun key keyMember =>
    Compiled.WitnessRandomOracle.readTable_agrees _ table keys key
      (List.mem_flatMap.mpr ⟨transcript, member, keyMember⟩)
  obtain ⟨r, -, key, selected, bad⟩ := (escape_congr setup transcript _ table agree).mp escape
  have keyMember : key ∈ readKeys setup transcript :=
    List.mem_flatMap.mpr ⟨key, List.mem_of_getElem? selected, List.mem_append_right _ List.mem_cons_self⟩
  refine ⟨⟨key, table key⟩, ?_, r, bad⟩
  rw [log]
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨key, List.mem_flatMap.mpr ⟨transcript, member, keyMember⟩, rfl⟩)

/-- With a lazily sampled challenge oracle, some listed transcript escapes with probability at most the
summed key densities of the challenge calls along every execution. -/
theorem escape_randomOracle_le_weighted (A : OracleComp (Spec setup) (List (Transcript setup)))
    (budget : ℝ≥0∞) (bounded : WorstCaseCostBound (experiment setup A) ⟨density setup⟩ budget) :
    Pr{let result ← (simulateQ randomOracle (experiment setup A)).run' ∅}[
      ∃ transcript ∈ result.1, BatchEscape setup result.2 transcript] ≤ budget := by
  classical
  exact prEvent_randomOracle_le_of_bad_queries_weighted (experiment setup A) (density setup) budget
    bounded _ (fun key table => KeyBad setup key table) (fun key table => keyBad_density setup key table)
    (fun table won => experiment_keyBad setup A table won)

/-- With every key density at most `error`, some listed transcript escapes with probability at most
the number of challenge calls times `error`. -/
theorem escape_randomOracle_le (A : OracleComp (Spec setup) (List (Transcript setup)))
    (queries : ℕ) (bounded : IsTotalQueryBound (experiment setup A) queries)
    (error : ℝ≥0∞) (errors : ∀ key, density setup key ≤ error) :
    Pr{let result ← (simulateQ randomOracle (experiment setup A)).run' ∅}[
      ∃ transcript ∈ result.1, BatchEscape setup result.2 transcript] ≤ queries * error := by
  classical
  exact prEvent_randomOracle_le_of_bad_queries (experiment setup A) queries bounded _
    (fun key table => KeyBad setup key table) error
    (fun key table => (keyBad_density setup key table).trans (errors key))
    (fun table won => experiment_keyBad setup A table won)

end LeanVmSecurity.Recursion.Batch
