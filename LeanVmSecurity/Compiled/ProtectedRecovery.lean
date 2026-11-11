/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.AuthenticatedRandomOracle

/-! Recovery under protected roots. On a nonexceptional trace, `MerkleTrace.recover` below a root bound
by an earlier challenge key ignores every later commitment query, so the words recovered from the
final log equal those recovered from the snapshot before the key's first query. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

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

end LeanVmSecurity.Compiled.JointWitnessOracle
