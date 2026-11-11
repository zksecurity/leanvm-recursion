/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.SnapshotOrder
public import LeanVmSecurity.Compiled.FreshSnapshot

/-! Authentication from actual verification queries is dominated by the first-query snapshot. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec Commit.RandomOracleTrace ChallengeSnapshot

/-- Actual verification queries discharge the checked-operation premise of prefix snapshot recovery. -/
theorem Presentation.authenticated_first_snapshot {Key α : Type} [DecidableEq Key] {Response : Key → Type}
    (roots : Key → List Commit.Digest) (program : OracleComp (MerkleTrace.Spec Response) α)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) (key : Key)
    (targetQueried : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog program table)
    (good : ¬ Bad (MerkleTrace.references roots) (freshen (tableQueryLog program table) []))
    {original : Protocol} (presentation : Presentation original)
    (orders : MessageOrders presentation.coin) (ordered : presentation.DecodingOrdered orders)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (words : PrefixMessages presentation.coin pre) (auth : presentation.PrefixAuthentication pre)
    (rootReferences : ∀ root ∈ presentation.prefixRoots pre, root ∈ roots key)
    (challenges : PrefixTable PUnit (compiledCoin Commit.Digest presentation.coin))
    (equality : (q : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) → DecidableEq q.Challenge)
    (consistent : prefixConsistent presentation.coin pre words challenges equality = true)
    (checked : evalWithAnswerFn (QueryImpl.ofFn table) (OracleAuthentication.checkPrefix presentation pre words auth) = true)
    (verification : ∀ entry ∈ tableQueryLog (OracleAuthentication.checkPrefix presentation pre words auth) table,
      entry ∈ tableQueryLog program table) :
    PrefixRelated presentation.coin orders pre words
      (presentation.snapshotMessages (freshen (before program table (.inr key)) []) pre challenges) := by
  obtain ⟨later, split⟩ := freshen_tableLog_split program table (.inr key) targetQueried
  have coherent := freshen_agrees table (tableQueryLog program table) [] (tableLog_agrees program table)
    (fun _ h => nomatch h)
  rw [split] at coherent good
  have result := presentation.snapshotMessages_related roots table
    (⟨.inr key, table (.inr key)⟩ :: freshen (before program table (.inr key)) []) later
    coherent good orders ordered pre words auth challenges equality consistent
    ((OracleAuthentication.checkPrefix_eq presentation pre words auth table) ▸ checked)
    (fun root member => MerkleTrace.challenge_root_protected roots _ key _ root (rootReferences root member))
    (fun input member => by
      rw [← split]
      exact freshen_tableLog_known program table _
        (verification _ (OracleAuthentication.checkPrefix_queried presentation pre words auth table input member)))
  rw [presentation.snapshotMessages_cons_challenge] at result
  exact result

/-- Production authentication gives the exact witness-game input order at the first challenge query. -/
theorem composed_authenticated_first_snapshot {Key α : Type} [DecidableEq Key] {Response : Key → Type}
    (roots : Key → List Commit.Digest) (program : OracleComp (MerkleTrace.Spec Response) α)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query) (key : Key)
    (targetQueried : ⟨.inr key, table (.inr key)⟩ ∈ tableQueryLog program table)
    (good : ¬ Bad (MerkleTrace.references roots) (freshen (tableQueryLog program table) []))
    {prog : Semantics.Program} {input : Semantics.PublicInput} {M p : ℕ}
    (params : Compose.Parameters prog input M p)
    (pre : Prefix PUnit (compiledCoin Commit.Digest (coin params)))
    (words : PrefixMessages (coin params) pre) (auth : (presentation params).PrefixAuthentication pre)
    (rootReferences : ∀ root ∈ (presentation params).prefixRoots pre, root ∈ roots key)
    (challenges : PrefixTable PUnit (compiledCoin Commit.Digest (coin params)))
    (equality : (q : Prefix PUnit (compiledCoin Commit.Digest (coin params))) → DecidableEq q.Challenge)
    (consistent : prefixConsistent (coin params) pre words challenges equality = true)
    (checked : evalWithAnswerFn (QueryImpl.ofFn table) (OracleAuthentication.checkPrefix (presentation params) pre words auth) = true)
    (verification : ∀ entry ∈ tableQueryLog (OracleAuthentication.checkPrefix (presentation params) pre words auth) table,
      entry ∈ tableQueryLog program table) :
    (witnessCertificate params).toWitnessCIRelation.MaskLE ⟨PUnit.unit, pre⟩ words
      ((presentation params).snapshotMessages (freshen (before program table (.inr key)) []) pre challenges) :=
  composed_input_ordered params pre _ _
    ((presentation params).authenticated_first_snapshot roots program table key targetQueried good
      (composedOrders params) (composed_decodingOrdered params) pre words auth rootReferences challenges equality
      consistent checked verification)

end LeanVmSecurity.Compiled
