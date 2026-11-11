/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.OracleAuthentication
public import LeanVmSecurity.Compiled.ComposedWitnessOrder
public import LeanVmSecurity.Compiled.ChallengeSnapshot

/-! Frozen authenticated prefixes reconstructed from a shared oracle trace. -/

set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compiled
open LeanVmSecurity.Field
open Interaction Interaction.Oracle Interaction.Oracle.Security StandardBcs StateRestoration
open OracleComp OracleSpec Commit.RandomOracleTrace

/-- Earlier commitment roots are public data in a strict challenge key. -/
def Presentation.prefixRoots : {original : Protocol} → (presentation : Presentation original) →
    Prefix PUnit (compiledCoin Commit.Digest presentation.coin) → List Commit.Digest
  | _, .refine wire _, pre => wire.prefixRoots pre
  | _, .done, pre => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre => (next pre.1).prefixRoots pre.2
  | _, @Presentation.reveal _ _ _ _ _ next, pre => next.prefixRoots pre.2
  | _, @Presentation.merkle _ _ _ _ _ next, pre => pre.1 :: next.prefixRoots pre.2
  | _, @Presentation.announce _ _ _ _ _ next, pre => (next pre.1).prefixRoots pre.2
  | _, .grind _ next, pre => next.prefixRoots pre.2
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre => match pre with
      | .inl _ => []
      | .inr pair => next.prefixRoots pair.2

/-- Every retained layout preserves the specified message order when raw leaves are revealed. -/
def Presentation.DecodingOrdered : {original : Protocol} → (presentation : Presentation original) →
    MessageOrders presentation.coin → Prop
  | _, .refine wire _, orders => wire.DecodingOrdered orders
  | _, .done, _ => True
  | _, @Presentation.sender _ _ _ _ next, orders => ∀ move, (next move).DecodingOrdered (orders move)
  | _, @Presentation.reveal _ _ _ _ _ next, orders => ∀ move, next.DecodingOrdered (orders move)
  | _, @Presentation.merkle _ _ _ _ layout next, orders =>
      (∀ small large, LeafMaskLE small large → orders.1 (layout.decode small) (layout.decode large)) ∧
        next.DecodingOrdered orders.2
  | _, @Presentation.announce _ _ _ _ _ next, orders => ∀ move, (next move).DecodingOrdered (orders move)
  | _, .grind _ next, orders => ∀ move, next.DecodingOrdered (orders move)
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, orders => next.DecodingOrdered orders
termination_by structural _ presentation => presentation

/-- Reconstruct every earlier oracle word from one finite snapshot and earlier challenge answers. -/
def Presentation.snapshotMessages {Key : Type} {Response : Key → Type}
    (log : QueryLog (MerkleTrace.Spec Response)) :
    {original : Protocol} → (presentation : Presentation original) →
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) →
    PrefixTable PUnit (compiledCoin Commit.Digest presentation.coin) → PrefixMessages presentation.coin pre
  | _, .refine wire _, pre, table => wire.snapshotMessages log pre table
  | _, .done, pre, _ => nomatch pre
  | _, @Presentation.sender _ _ _ _ next, pre, table =>
      (next pre.1).snapshotMessages log pre.2 (fun q => table ⟨pre.1, q⟩)
  | _, @Presentation.reveal _ _ _ _ _ next, pre, table =>
      next.snapshotMessages log pre.2 (fun q => table ⟨pre.1, q⟩)
  | _, @Presentation.merkle _ _ _ _ layout next, pre, table =>
      (layout.decode (leafMaskNat (MerkleTrace.snapshotMask log layout.height pre.1)),
        next.snapshotMessages log pre.2 (fun q => table ⟨pre.1, q⟩))
  | _, @Presentation.announce _ _ _ _ _ next, pre, table =>
      (next pre.1).snapshotMessages log pre.2 (fun q => table ⟨pre.1, q⟩)
  | _, .grind _ next, pre, table => next.snapshotMessages log pre.2 (fun q => table ⟨pre.1, q⟩)
  | _, @Presentation.challenge _ _ _ _ _ _ _ _ next, pre, table => match pre with
      | .inl _ => PUnit.unit
      | .inr ⟨salt, pre⟩ =>
          (table (.inl salt), next.snapshotMessages log pre (fun q => table (.inr ⟨salt, q⟩)))

/-- Extending a finite leaf mask preserves the unbounded mask used by production decoders. -/
theorem leafMaskNat_mono {height : ℕ} (small large : Fin (2 ^ height) → Option (List K))
    (ordered : ∀ index payload, small index = some payload → large index = some payload) :
    LeafMaskLE (leafMaskNat small) (leafMaskNat large) := by
  intro index payload known
  unfold leafMaskNat at known ⊢
  split at known
  · rename_i bounded
    rw [dite_eq_left bounded]
    exact ordered _ _ known
  · cases known

/-- A good coherent trace's frozen masks dominate every later authenticated, consistent prefix. -/
theorem Presentation.snapshotMessages_related {Key : Type} [DecidableEq Key] {Response : Key → Type}
    (roots : Key → List Commit.Digest)
    (table : (query : ByteArray ⊕ Key) → (MerkleTrace.Spec Response).Range query)
    (before later : QueryLog (MerkleTrace.Spec Response))
    (coherent : Agrees table (later ++ before))
    (good : ¬ Bad (MerkleTrace.references roots) (later ++ before))
    {original : Protocol} (presentation : Presentation original)
    (orders : MessageOrders presentation.coin) (ordered : presentation.DecodingOrdered orders)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (words : PrefixMessages presentation.coin pre) (auth : presentation.PrefixAuthentication pre)
    (challenges : PrefixTable PUnit (compiledCoin Commit.Digest presentation.coin))
    (equality : (q : Prefix PUnit (compiledCoin Commit.Digest presentation.coin)) → DecidableEq q.Challenge)
    (consistent : prefixConsistent presentation.coin pre words challenges equality = true)
    (checked : presentation.authenticatePrefixWith (fun input => table (.inl input)) pre words auth = true)
    (retained : ∀ root ∈ presentation.prefixRoots pre, root ∈ targets (MerkleTrace.references roots) before)
    (queried : ∀ input ∈ presentation.authenticationInputs pre auth,
      Bcs.cacheOf (later ++ before) (.inl input) = some (table (.inl input))) :
    PrefixRelated presentation.coin orders pre words (presentation.snapshotMessages before pre challenges) := by
  induction presentation with
  | refine wire projection ih => exact ih orders ordered pre words auth challenges equality consistent checked retained queried
  | done => exact nomatch pre
  | sender encode next ih =>
      exact ih pre.1 (orders pre.1) (ordered pre.1) pre.2 words auth _ _ consistent checked retained queried
  | reveal encode next ih =>
      exact ih (orders pre.1) (ordered pre.1) pre.2 words auth _ _ consistent checked retained queried
  | merkle layout next ih =>
      obtain ⟨⟨rootChecked, decoded⟩, suffixChecked⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
      constructor
      · rw [of_decide_eq_true decoded]
        apply ordered.1
        apply leafMaskNat_mono
        exact MerkleTrace.authenticatedMask_dominated roots table before later coherent good layout.height pre.1
          (retained _ List.mem_cons_self) auth.1.leaves (Bool.and_eq_true_iff.mp rootChecked).1
          (fun index payload known position member => queried _ (List.mem_append_left _
            (OracleAuthentication.rootInputs_contains layout.height auth.1 index payload known position member)))
      · exact ih orders.2 ordered.2 pre.2 words.2 auth.2 _ _ consistent suffixChecked
          (fun root member => retained root (List.mem_cons_of_mem _ member))
          (fun input member => queried input (List.mem_append_right _ member))
  | announce encode valid next ih =>
      exact ih pre.1 (orders pre.1) (ordered pre.1) pre.2 words auth _ _ consistent checked retained queried
  | grind bits next ih =>
      exact ih (orders pre.1) (ordered pre.1) pre.2 words auth _ _ consistent checked retained queried
  | challenge move shape draw next ih =>
      cases pre with
      | inl => trivial
      | inr pair =>
          obtain ⟨salt, pre⟩ := pair
          obtain ⟨equal, consistent⟩ := Bool.and_eq_true_iff.mp consistent
          have valueEqual : words.1 = challenges (.inl salt) := @of_decide_eq_true _ (equality (.inl salt) _ _) equal
          exact ⟨valueEqual, ih orders ordered pre words.2 auth _ _ consistent checked retained queried⟩

/-- Typed challenge entries do not change any word recovered from a Merkle snapshot. -/
theorem Presentation.snapshotMessages_cons_challenge {Key : Type} {Response : Key → Type}
    (log : QueryLog (MerkleTrace.Spec Response)) (key : Key) (value : Response key)
    {original : Protocol} (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (table : PrefixTable PUnit (compiledCoin Commit.Digest presentation.coin)) :
    presentation.snapshotMessages (⟨.inr key, value⟩ :: log) pre table =
      presentation.snapshotMessages log pre table := by
  induction presentation with
  | refine wire projection ih => exact ih pre table
  | done => exact nomatch pre
  | sender encode next ih => exact ih pre.1 pre.2 _
  | reveal encode next ih => exact ih pre.2 _
  | merkle layout next ih =>
      apply Prod.ext
      · apply congrArg layout.decode
        apply congrArg leafMaskNat
        funext index
        simp only [MerkleTrace.snapshotMask, MerkleTrace.recover_cons_challenge]
      · exact ih pre.2 _
  | announce encode valid next ih => exact ih pre.1 pre.2 _
  | grind bits next ih => exact ih pre.2 _
  | challenge move shape draw next ih =>
      cases pre with
      | inl => rfl
      | inr pair => exact congrArg (Prod.mk _) (ih pair.2 _)

/-- Snapshot reconstruction reads challenge values only at strict ancestors of its selected key. -/
theorem Presentation.snapshotMessages_congr {Key : Type} {Response : Key → Type}
    (log : QueryLog (MerkleTrace.Spec Response)) {original : Protocol} (presentation : Presentation original)
    (pre : Prefix PUnit (compiledCoin Commit.Digest presentation.coin))
    (table other : PrefixTable PUnit (compiledCoin Commit.Digest presentation.coin))
    (agree : ∀ q ∈ CorrelationIntractable.strictAncestors (compiledCoin Commit.Digest presentation.coin) pre,
      table q = other q) :
    presentation.snapshotMessages log pre table = presentation.snapshotMessages log pre other := by
  induction presentation with
  | refine wire projection ih => exact ih pre table other agree
  | done => exact nomatch pre
  | sender encode next ih =>
      exact ih pre.1 pre.2 _ _ (fun q member => agree ⟨pre.1, q⟩ (List.mem_map.mpr ⟨q, member, rfl⟩))
  | reveal encode next ih =>
      exact ih pre.2 _ _ (fun q member => agree ⟨pre.1, q⟩ (List.mem_map.mpr ⟨q, member, rfl⟩))
  | merkle layout next ih =>
      exact congrArg (Prod.mk _) (ih pre.2 _ _
        (fun q member => agree ⟨pre.1, q⟩ (List.mem_map.mpr ⟨q, member, rfl⟩)))
  | announce encode valid next ih =>
      exact ih pre.1 pre.2 _ _ (fun q member => agree ⟨pre.1, q⟩ (List.mem_map.mpr ⟨q, member, rfl⟩))
  | grind bits next ih =>
      exact ih pre.2 _ _ (fun q member => agree ⟨pre.1, q⟩ (List.mem_map.mpr ⟨q, member, rfl⟩))
  | challenge move shape draw next ih =>
      cases pre with
      | inl => rfl
      | inr pair =>
          obtain ⟨salt, pre⟩ := pair
          exact congrArg₂ Prod.mk (agree (.inl salt) List.mem_cons_self)
            (ih pre _ _ (fun q member => agree (.inr ⟨salt, q⟩)
              (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, member, rfl⟩))))

end LeanVmSecurity.Compiled
