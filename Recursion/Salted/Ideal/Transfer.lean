/-
  Recursion.Salted.Ideal.Transfer

  The salted experiment, moved from one random permutation to two random functions on the
  ordered log.
-/

import Recursion.Rpm.WithLog
import Recursion.Rom.Membership
import Recursion.Salted.Evaluations
import Recursion.Salted.Ideal.Answers
import Common.CostCombinators

/-!
# From the permutation to two random functions

`saltedExperiment_le`: for a check that follows the duplex discipline and weighs at most the
records' evaluations less the seed's hash, an event of the check's answers that more answers keep
(`Extends`) has, in the salted experiment, at most the probability of the same event of the
ordered log of a two-oracle run of at most `Q + w` queries, plus leanVM's transfer term
`rpmError (Q + w)`. The steps are leanVM's: coins do not help (`rpmRun_le_det`), the transfer
(`detRun_le_rom`), and the ordered log (`romStep_le_logged`), where the check's answers are the
log's (`recorded_lookH`, `recorded_lookF`). The adversary computes the seed in
`seedBlocks G` calls of `π` (`cost_seededAdversary`), and `Records.evaluations` counts that hash
twice, so the adversary and the check call `π` at most `Q + w` times.

The four checks keep the discipline (`duplexVm_collisionCheck`, `duplexVm_seedLinkCheck`,
`duplexVm_batchingCheck`, `duplexVm_matrixCheck`) and weigh at most the records' evaluations less
the seed's hash (`cost_collisionCheck'` and the others).
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Rpm Recursion.Rpm Recursion.Rom
open OracleComp OracleSpec
open scoped ENNReal

/-- **The calls of the seed's hash**: the blocks of the salt's `32` bytes and the guest's IV
input. -/
def seedBlocks (G : SaltedGuest) : ℕ := keccakBlocks (32 + (ivInput G.program).length)

theorem seedBlocks_le_evaluations (G : SaltedGuest) (r : Records) :
    2 * seedBlocks G ≤ r.evaluations G := by
  unfold Records.evaluations seedBlocks
  dsimp only
  omega

theorem hashBlocks_eq : Recursion.Salted.hashBlocks = LeanVM.Rpm.hashBlocks := by
  funext t
  rcases t with x | s <;> rfl

/-! ## The adversary -/

/-- **The adversary on a salt calls `π` at most `seedBlocks G + Q` times.** -/
theorem cost_seededAdversary (G : SaltedGuest)
    {B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records} {Q : ℕ}
    (hB : ∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) (salt : Salt) :
    Common.QueryCostAtMost (seededAdversary G B salt) Common.permutationCallCost
      (seedBlocks G + Q) := by
  unfold seededAdversary
  have h := Common.keccak256With_cost (digestBytes salt ++ ivInput G.program)
  rw [List.length_append, digestBytes_length] at h
  exact h.bind fun seed ↦ hB (salt, seed)

/-! ## The check's calls -/

theorem isTotalQueryBound_of_hashBlocks {α : Type} {X : OracleComp KeccakCalls α} {n : ℕ}
    (h : Common.QueryCostAtMost X Recursion.Salted.hashBlocks n) : IsTotalQueryBound X n :=
  isTotalQueryBound_of_cost (h.mono_weight fun t ↦ by rcases t with x | s <;> simp [hashBlocks,
    keccakBlocks])

/-! ## The transfer -/

/-- **The salted experiment, on the ordered log of two random functions.** -/
theorem saltedExperiment_le (G : SaltedGuest)
    (B : Salt × Digest → OracleComp Common.RandomPermutationOracles Records) (Q : ℕ)
    (hB : ∀ x, Common.QueryCostAtMost (B x) Common.permutationCallCost Q) (w : ℕ) (salt : Salt)
    (check : Records → OracleComp KeccakCalls Unit)
    (hcost : ∀ r, Common.QueryCostAtMost (check r) Recursion.Salted.hashBlocks
      (r.evaluations G - seedBlocks G))
    (hduplex : ∀ r, DuplexVm (check r) []) (ev : Records → Log → Prop)
    (hmono : ∀ r ℓ ℓ', Extends (lookH ℓ) (lookH ℓ') → Extends (lookF ℓ) (lookF ℓ') → ev r ℓ →
      ev r ℓ')
    (bound : ℝ≥0∞)
    (hrom : ∀ (A : OracleComp KeccakCalls Records) (QA : ℕ), IsTotalQueryBound A QA →
      ∀ (V : Records → OracleComp KeccakCalls (Unit × Log)) (QV : ℕ),
        (∀ r, IsTotalQueryBound (V r) QV) → QA + QV ≤ Q + w →
        Pr{let y ← (simulateQ loggedRO (A >>= fun a ↦ (fun b ↦ (a, b)) <$> V a)).run []}[
          ev y.1.1 y.2] ≤ bound) :
    Pr{let z ← saltedExperiment G B salt w check}[z.1.1.evaluations G ≤ w ∧ ev z.1.1 z.1.2.2] ≤
      bound + rpmError (Q + w) := by
  by_cases hw : seedBlocks G ≤ w
  swap
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ ⟨hz, _⟩ ↦ ?_) bot_le
    have := seedBlocks_le_evaluations G z.1.1
    omega
  set V := checkWithin G w check
  set E := fun z : Records × (Unit × Log) ↦ z.1.evaluations G ≤ w ∧ ev z.1 z.2.2
  have hVd : ∀ r, DuplexVm (V r) [] := fun r ↦ by
    simp only [V, checkWithin]
    split
    · exact duplexVm_withLog (hduplex r)
    · trivial
  have hVc : ∀ r, Common.QueryCostAtMost (V r) Recursion.Salted.hashBlocks (w - seedBlocks G) :=
    fun r ↦ by
      simp only [V, checkWithin]
      split
      · exact cost_withLog _ ((hcost r).mono (by omega))
      · trivial
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det (cost_seededAdversary G hB salt) V E
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A V hVd hA (fun r ↦ hashBlocks_eq ▸ hVc r) E
  have h3 := romStep_le_logged A' V E (fun a ℓ ↦ ev a ℓ) (fun a b ℓ hb ⟨hle, hev⟩ ↦ by
    simp only [V, checkWithin, hle, ↓reduceIte] at hb
    exact hmono a b.2 ℓ (fun x d h ↦ recorded_lookH hb h) (fun s u h ↦ recorded_lookF hb h) hev)
  have h4 := hrom A' _ hA' V (w - seedBlocks G) (fun r ↦ isTotalQueryBound_of_hashBlocks (hVc r))
    (by omega)
  have e : seedBlocks G + Q + (w - seedBlocks G) = Q + w := by omega
  rw [e] at h2
  exact h1.trans (h2.trans (add_le_add (h3.trans h4) le_rfl))

/-! ## The four checks -/

theorem duplexVm_mapM {β γ : Type} (f : β → OracleComp KeccakCalls γ)
    (hf : ∀ b, DuplexVm (f b) []) : ∀ l : List β, DuplexVm (l.mapM f) []
  | [] => trivial
  | b :: l => by
    rw [List.mapM_cons]
    exact (hf b).bind fun _ ↦ (duplexVm_mapM f hf l).bind fun _ ↦ trivial

theorem duplexVm_seedThen {β : Type} (G : SaltedGuest) (salt : Salt)
    (k : Digest → OracleComp KeccakCalls β) (hk : ∀ seed, DuplexVm (k seed) []) :
    DuplexVm (callKeccak256 (digestBytes salt ++ ivInput G.program) >>= k) [] :=
  (duplexVm_query_bind (.inl _) _ []).mpr hk

theorem cost_seedThen {β : Type} (G : SaltedGuest) (salt : Salt) (r : Records)
    (k : Digest → OracleComp KeccakCalls β) (n : ℕ)
    (hk : ∀ seed, Common.QueryCostAtMost (k seed) Recursion.Salted.hashBlocks n)
    (hn : seedBlocks G + n ≤ r.evaluations G - seedBlocks G) :
    Common.QueryCostAtMost (callKeccak256 (digestBytes salt ++ ivInput G.program) >>= k)
      Recursion.Salted.hashBlocks (r.evaluations G - seedBlocks G) := by
  refine ((cost_callKeccak256_of_length (n := 32 + (ivInput G.program).length)
    (by simp [digestBytes_length])).bind hk).mono ?_
  exact hn

theorem hOnly_keyedHashCall (seed : Digest) (x : Bytes) : HOnly (keyedHashCall seed x) :=
  hOnly_queryH _

theorem hOnly_statementDigestCall (seed : Digest) (s : NodeStatement) :
    HOnly (statementDigestCall seed s) :=
  (hOnly_queryH _).bind fun _ ↦ (hOnly_queryH _).bind fun _ ↦ hOnly_queryH _

theorem duplexP_membershipChallengeCall (seed root : Digest) (h : List KeccakState) :
    DuplexP (membershipChallengeCall seed root) h fun _ _ ↦ True := by
  unfold membershipChallengeCall
  refine (duplexP_query_bind (.inl _) _ h _).mpr fun label ↦ ?_
  refine (duplexP_query_bind (.inr _) _ h _).mpr ⟨Or.inl fun i hi ↦ ?_, fun state ↦ ?_⟩
  · simp only [membershipSeedInput, Fin.getElem_fin, Vector.getElem_ofFn,
      show ¬ (i : ℕ) < 4 by omega, show ¬ (i : ℕ) < 8 by omega, show ¬ (i : ℕ) < 12 by omega,
      ↓reduceDIte]
  · exact (duplexP_squeeze (sp := ⟨state, []⟩) List.mem_cons_self).bind fun r _ _ ↦ by
      rcases r with ⟨c, sp⟩
      trivial

theorem duplexP_collisionRecordCheck (seed : Digest) (r : CollisionRecord) (h : List KeccakState) :
    DuplexP (r.check seed) h fun _ _ ↦ True := by
  cases r with
  | payloads inputs =>
    exact ((hOnly_mapM _ (hOnly_keyedHashCall seed) inputs).duplexP h).mono fun _ _ _ ↦ trivial
  | statement s =>
    refine (((hOnly_queryH _).bind fun _ ↦ (hOnly_queryH _).bind fun _ ↦ (hOnly_queryH _).bind
      fun _ ↦ hOnly_pure _).duplexP h).mono fun _ _ _ ↦ trivial
  | daClaim claim =>
    exact (((hOnly_queryH _).bind fun _ ↦ hOnly_pure _).duplexP h).mono fun _ _ _ ↦ trivial
  | derivedDaClaim root =>
    exact (duplexP_membershipChallengeCall seed root h).bind fun _ h' _ ↦
      (((hOnly_queryH _).bind fun _ ↦ hOnly_pure _).duplexP h').mono fun _ _ _ ↦ trivial

theorem duplexP_mapM {β γ : Type} (f : β → OracleComp KeccakCalls γ)
    (hf : ∀ b h, DuplexP (f b) h fun _ _ ↦ True) :
    ∀ (l : List β) (h : List KeccakState), DuplexP (l.mapM f) h fun _ _ ↦ True
  | [], _ => trivial
  | b :: l, h => by
    rw [List.mapM_cons]
    exact (hf b h).bind fun _ h' _ ↦ (duplexP_mapM f hf l h').bind fun _ _ _ ↦ trivial

theorem duplexP_absorbAllCall :
    ∀ (xs : List E) {sp : Sponge} {h : List KeccakState}, sp.state ∈ h →
      DuplexP (absorbAllCall sp xs) h fun sp' h' ↦ sp'.state ∈ h'
  | [], _, _, hs => hs
  | x :: xs, sp, h, hs => by
    unfold absorbAllCall
    rw [List.foldlM_cons]
    exact (duplexP_absorb hs x _).bind fun _ _ hsp ↦ duplexP_absorbAllCall xs hsp

theorem duplexP_childrenFold (seed : Digest) :
    ∀ (children : List Child) {sp : Sponge} {h : List KeccakState}, sp.state ∈ h →
      DuplexP (children.foldlM (fun sponge child ↦ do
          let digest ← statementDigestCall seed child.statement
          let claims : ChildClaims := ⟨digest, child.freshClaim, child.statement.deferredClaim⟩
          absorbAllCall sponge (Guest.Batch.childCells claims)) sp) h
        fun sp' h' ↦ sp'.state ∈ h'
  | [], _, _, hs => hs
  | child :: children, sp, h, hs => by
    rw [List.foldlM_cons]
    refine DuplexP.bind (Q := fun sp' h' ↦ sp'.state ∈ h') ?_ fun _ _ hsp ↦
      duplexP_childrenFold seed children hsp
    exact ((hOnly_statementDigestCall seed child.statement).duplexP h).bind fun _ h' hh ↦ by
      subst hh
      exact duplexP_absorbAllCall _ hs

theorem duplexP_roundsCall :
    ∀ (rounds : List (E × E)) {state : KeccakState} {h : List KeccakState}, state ∈ h →
      DuplexP (roundsCall state rounds) h fun _ _ ↦ True
  | [], _, _, _ => trivial
  | round :: rounds, state, h, hs => by
    unfold roundsCall
    exact (duplexP_absorb (sp := ⟨state, []⟩) hs _ _).bind fun _ _ h1 ↦
      (duplexP_absorb h1 _ _).bind fun _ _ h2 ↦ (duplexP_squeeze h2).bind fun r _ h3 ↦ by
        rcases r with ⟨c, sp⟩
        exact (duplexP_roundsCall rounds h3).bind fun _ _ _ ↦ trivial

theorem duplexP_batchingRecordCheck (seed : Digest) (r : BatchingRecord) (h : List KeccakState) :
    DuplexP (r.check seed) h fun _ _ ↦ True := by
  unfold BatchingRecord.check
  refine (duplexP_query_bind (.inl _) _ h _).mpr fun label ↦ ?_
  refine (duplexP_query_bind (.inr _) _ h _).mpr ⟨admissibleVm_seedInput _ _ _, fun state ↦ ?_⟩
  refine (duplexP_absorbAllCall _ (sp := ⟨state, []⟩) List.mem_cons_self).bind fun _ _ h1 ↦ ?_
  refine (duplexP_childrenFold seed r.children h1).bind fun _ _ h2 ↦ ?_
  refine (duplexP_squeeze h2).bind fun p _ h3 ↦ ?_
  rcases p with ⟨c, sp⟩
  exact (duplexP_roundsCall _ h3).bind fun _ _ _ ↦ trivial

theorem hOnly_keyedMerkleRootM (seed : Digest) :
    ∀ (d : ℕ) (f : ℕ → OracleComp KeccakCalls Common.DigestBytes), (∀ i, HOnly (f i)) →
      HOnly (LeanDa.merkleRootMWithHash (keyedDaHash seed) d f)
  | 0, _, hf => hf 0
  | d + 1, _, hf => hOnly_keyedMerkleRootM seed d _ fun _ ↦
      (hf _).bind fun _ ↦ (hf _).bind fun _ ↦ by
        rw [keyedDaHash, map_eq_bind_pure_comp]
        exact (hOnly_queryH _).bind fun _ ↦ hOnly_pure _

theorem duplexP_matrixRecordCheck (seed : Digest) (r : MatrixRecord) (h : List KeccakState) :
    DuplexP (r.check seed) h fun _ _ ↦ True := by
  unfold MatrixRecord.check
  refine (duplexP_membershipChallengeCall seed r.root h).bind fun _ h' _ ↦ ?_
  have hc : HOnly (LeanDa.commitCellsMWithHash (keyedDaHash seed)
      (LeanDa.cellsOfRows r.matrix.rows)) :=
    hOnly_keyedMerkleRootM seed _ _ fun _ ↦ hOnly_keyedMerkleRootM seed 7 _ fun _ ↦ by
      rw [LeanDa.cellLeavesMWithHash, keyedDaHash, map_eq_bind_pure_comp]
      exact (hOnly_queryH _).bind fun _ ↦ hOnly_pure _
  exact (hc.duplexP h').bind fun _ _ _ ↦ trivial

theorem duplexVm_check (G : SaltedGuest) (salt : Salt) {β γ : Type}
    (f : Digest → β → OracleComp KeccakCalls γ)
    (hf : ∀ seed b h, DuplexP (f seed b) h fun _ _ ↦ True) (l : Records → List β) (r : Records) :
    DuplexVm (do
      let seed ← callKeccak256 (digestBytes salt ++ ivInput G.program)
      let _ ← (l r).mapM (f seed)
      pure ()) [] :=
  duplexVm_seedThen G salt _ fun seed ↦ by
    rw [duplexVm_iff_duplexP]
    exact (duplexP_mapM _ (hf seed) _ []).bind fun _ _ _ ↦ trivial

theorem duplexVm_collisionCheck (G : SaltedGuest) (salt : Salt) (r : Records) :
    DuplexVm (collisionCheck G salt r) [] :=
  duplexVm_check G salt (fun seed (c : CollisionRecord) ↦ c.check seed)
    (fun seed c h ↦ duplexP_collisionRecordCheck seed c h) (·.collisions) r

theorem duplexVm_seedLinkCheck (G : SaltedGuest) (salt : Salt) (r : Records) :
    DuplexVm (seedLinkCheck G salt r) [] :=
  duplexVm_check G salt (fun seed (l : SeedLinkRecord) ↦ l.check seed)
    (fun _ _ h ↦ (((hOnly_statementDigestCall _ _).bind fun _ ↦
      (hOnly_statementDigestCall _ _).bind fun _ ↦ hOnly_pure _).duplexP h).mono
        fun _ _ _ ↦ trivial) (·.seedLinks) r

theorem duplexVm_batchingCheck (G : SaltedGuest) (salt : Salt) (r : Records) :
    DuplexVm (batchingCheck G salt r) [] :=
  duplexVm_check G salt (fun seed (b : BatchingRecord) ↦ b.check seed)
    (fun seed b h ↦ duplexP_batchingRecordCheck seed b h) (·.batchings) r

theorem duplexVm_matrixCheck (G : SaltedGuest) (salt : Salt) (r : Records) :
    DuplexVm (matrixCheck G salt r) [] :=
  duplexVm_check G salt (fun seed (m : MatrixRecord) ↦ m.check seed)
    (fun seed m h ↦ duplexP_matrixRecordCheck seed m h) (·.matrices) r

/-! ## The weights of the four checks -/

theorem cost_collisionCheck' (G : SaltedGuest) (salt : Salt) (r : Records) :
    Common.QueryCostAtMost (collisionCheck G salt r) Recursion.Salted.hashBlocks
      (r.evaluations G - seedBlocks G) :=
  cost_seedThen G salt r _ _ (fun seed ↦
    ((cost_mapM _ _ (cost_collisionCheck seed) r.collisions).bind fun _ ↦
      Common.isWeightBound_pure _ _ 0).mono le_rfl)
    (by unfold Records.evaluations seedBlocks; dsimp only; omega)

theorem cost_seedLinkCheck' (G : SaltedGuest) (salt : Salt) (r : Records) :
    Common.QueryCostAtMost (seedLinkCheck G salt r) Recursion.Salted.hashBlocks
      (r.evaluations G - seedBlocks G) :=
  cost_seedThen G salt r _ _ (fun seed ↦
    ((cost_mapM _ _ (cost_seedLinkCheck seed) r.seedLinks).bind fun _ ↦
      Common.isWeightBound_pure _ _ 0).mono le_rfl)
    (by unfold Records.evaluations seedBlocks; dsimp only; omega)

theorem cost_batchingCheck' (G : SaltedGuest) (salt : Salt) (r : Records) :
    Common.QueryCostAtMost (batchingCheck G salt r) Recursion.Salted.hashBlocks
      (r.evaluations G - seedBlocks G) :=
  cost_seedThen G salt r _ _ (fun seed ↦
    ((cost_mapM _ _ (cost_batchingCheck seed) r.batchings).bind fun _ ↦
      Common.isWeightBound_pure _ _ 0).mono le_rfl)
    (by unfold Records.evaluations seedBlocks; dsimp only; omega)

theorem cost_matrixCheck' (G : SaltedGuest) (salt : Salt) (r : Records) :
    Common.QueryCostAtMost (matrixCheck G salt r) Recursion.Salted.hashBlocks
      (r.evaluations G - seedBlocks G) :=
  cost_seedThen G salt r _ _ (fun seed ↦
    ((cost_mapM _ _ (cost_matrixCheck seed) r.matrices).bind fun _ ↦
      Common.isWeightBound_pure _ _ 0).mono le_rfl)
    (by unfold Records.evaluations seedBlocks; dsimp only; omega)

end Recursion.Salted
