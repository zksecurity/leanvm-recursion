/-
  Recursion.Fresh

  Soundness for fresh messages under the zero-testing hypothesis, for any decoder program with
  leanVM's guest soundness.
-/

module

public import RecursionStatement.Fresh
public import Recursion.Tree
public import Recursion.Cost
public import LeanVM.Protocol.EndToEnd.Sound.Theorem
public import LeanVM.Guest.Batch.Rom
public import LeanVM.Cost.Bounds.Step
public import LeanDa.Security

/-!
# Soundness for fresh messages, proved

* `keccakF_le_keccakFPrice`: leanVM's compiled Keccak-f costs at most `keccakFPrice` (its
  `keccakF_cost`).
* `certEscapeBound_le`: the certificate's escape bound is at most `2^-128` (leanVM's
  `leanVmCert_bound`).
* `membershipDensity_le`: the density of bad membership challenges is at most
  `(2^14 - 1)·2^-192` (leanDA's `card_acceptSet_le`, `card_E`).
* `xmss_claim_event`, `sphincs_claim_event`: **a root claim that is neither backed nor at the
  frontier gives an event at a node that lists it**: an event of that node's proof or decoding, or a
  bad batching challenge at a node that passes the claim to a child, or a collision among the
  listed inputs. The proof follows the claim's path down the tree: at an explained node the claim
  is held by a raw signature or passed to a child that lists it, and that child's proof is accepted
  unless the node's batching is bad (leanVM's `children_sound`).
* `da_digest_event`: **a DA digest other than zero that is not at the frontier is opened at a node
  carrying it, or gives an event at such a node**, or a collision among the listed inputs, by the
  same path: at an explained node the digest is a matrix's claim's or passed to a child.
* `freshMessageSoundness_of`: `FreshMessageSoundness` for every decoder program with leanVM's guest
  soundness. A broken claim on `ρ` gives an event at a node carrying `ρ`; for the DA root, an opened
  claim is the derived one (its rows not codewords: a bad membership challenge for a fresh root) or
  collides with it. Awareness and collisions are read on the advantages, and the escapes, bad
  batchings and bad membership challenges at such nodes, without a list collision, on the
  hypothesis, whose densities `certEscapeBound_le`, leanVM's `batchε_eq_pow` and
  `membershipDensity_le` bound.
* `expectedAttempts_le`, `expectedAttempts_le_depth`: the expected attempts are at most the
  attempts at `N` nodes where no output has more than `N` nodes carrying `ρ`, and at
  `maxTreeNodes d` nodes for a decoder program with leanVM's guest soundness (the tree's size,
  `extractorRunningTime_of`).
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## The constants -/

section KeccakCost

open LeanVM.Cost LeanVM.Cost.Extractor LeanVM.Cost.Library Auto.LeanVM.Cost.Extractor

/-- **leanVM's compiled Keccak-f costs at most `keccakFPrice`.** -/
theorem keccakF_le_keccakFPrice (P : MachineProgram)
    (hP : Includes P executeWithShared.c260.lam5.lam0.lam0.costDeps)
    (hF : Includes P listFoldl.costDeps) (a : KeccakState) :
    machineCost P listFoldl.costIdx
      [.closure executeWithShared.c260.lam5.lam0.lam0.costIdx [], encodeValue a,
        encodeValue keccakRC] ≤ keccakFPrice :=
  Bounds.keccakF_cost P hP hF a

end KeccakCost

/-- **The density of bad challenges is at most `2^-128`.** -/
theorem certEscapeBound_le : certEscapeBound ≤ 2⁻¹ ^ 128 :=
  iSup₂_le fun input h ↦ LeanVM.Protocol.EndToEnd.Sound.leanVmCert_bound _ input h

/-- **The density of bad membership challenges is at most `(2^14 - 1)·2^-192`.** -/
theorem membershipDensity_le : membershipDensity ≤ (2 ^ 14 - 1) * 2⁻¹ ^ 192 := by
  refine iSup₂_le fun w hw ↦ ?_
  rw [LeanDa.card_E, ENNReal.div_eq_inv_mul, mul_comm]
  have hc : ((LeanDa.acceptSet w).card : ℝ≥0∞) ≤ 2 ^ 14 - 1 := by
    have := LeanDa.card_acceptSet_le hw
    exact_mod_cast this
  calc ((LeanDa.acceptSet w).card : ℝ≥0∞) * ((2 ^ 192 : ℕ) : ℝ≥0∞)⁻¹
      ≤ (2 ^ 14 - 1) * ((2 ^ 192 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
    _ = (2 ^ 14 - 1) * 2⁻¹ ^ 192 := by rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-! ## A claim's path -/

/-- An event at a node a claim's path reaches: of its proof or decoding, or a bad batching
challenge with a child whose statement has `P`. -/
def PathEvent (L : List Bytes) (P : NodeStatement → Prop) (n : TreeNode) : Prop :=
  Unaware L n ∨ EscapeAt L n ∨ DigestCollisionAt n ∨
    ∃ dec, n.decoding = some dec ∧ (∃ c ∈ dec.witness.children, P c.statement) ∧
      Guest.Batch.BatchBad guestBytecode (Guest.Batch.childClaimsOf guestSeed dec.witness)
        dec.witness.batchingHints

variable {D : Cost.MachineProgram}

/-- **A leanXMSS claim neither backed nor at the frontier gives an event at a node listing it**,
or a collision among the listed inputs. -/
theorem xmss_claim_event (hG : GuestKnowledgeSoundness D) (L : List Bytes) (claim : LeanXmssClaim) :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      Verifier.verify guestBytecode (statementDigest guestSeed s) π = true →
      s.deferredClaim.HoldsWithShape guestBytecode → claim ∈ s.claims.xmss →
      ¬ XmssBacked (treeNodes D L level depth s π) claim →
      ¬ (∃ n ∈ treeNodes D L level depth s π, n.level = level + depth ∧
        claim ∈ n.statement.claims.xmss) →
      ListCollision L ∨ ∃ n ∈ treeNodes D L level depth s π, claim ∈ n.statement.claims.xmss ∧
        PathEvent L (fun st ↦ claim ∈ st.claims.xmss) n
  | 0, level, s, π, _, _, hc, _, hf =>
    absurd ⟨_, root_mem_treeNodes L level 0 s π, rfl, hc⟩ hf
  | depth + 1, level, s, π, hacc, hs, hc, hb, hf => by
    rcases node_sound hG (L := L) level hacc hs with ⟨dec, hdec, -, -, hrel⟩ | he
    · have hdec : nodeDecoding D L s π = some dec := hdec
      obtain ⟨hx, -, hxc, -⟩ := hrel.1
      rcases hxc claim hc with hraw | ⟨c, hcm, hcl⟩
      · obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp hraw
        exact absurd ⟨_, root_mem_treeNodes L level (depth + 1) s π, dec, hdec, raw.2, hmem,
          hx raw hmem⟩ hb
      · rcases Guest.Batch.children_sound (bytecode := guestBytecode) hrel hs with hch | hbad
        · rcases xmss_claim_event hG L claim depth (level + 1) c.statement c.proof (hch c hcm).1
              (hch c hcm).2 hcl
              (fun ⟨n, hn, h⟩ ↦ hb ⟨n, mem_treeNodes_child hdec hcm hn, h⟩)
              (fun ⟨n, hn, hl, h⟩ ↦ hf ⟨n, mem_treeNodes_child hdec hcm hn, by rw [hl]; omega, h⟩)
            with hcol | ⟨n, hn, hcn, he⟩
          · exact Or.inl hcol
          · exact Or.inr ⟨n, mem_treeNodes_child hdec hcm hn, hcn, he⟩
        · exact Or.inr ⟨_, root_mem_treeNodes L level (depth + 1) s π, hc,
            Or.inr (Or.inr (Or.inr ⟨dec, hdec, ⟨c, hcm, hcl⟩, hbad⟩))⟩
    · have hr := root_mem_treeNodes (D := D) L level (depth + 1) s π
      rcases he with h | h | h | h
      · exact Or.inr ⟨_, hr, hc, Or.inl h⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, hr, hc, Or.inr (Or.inl h)⟩
      · exact Or.inr ⟨_, hr, hc, Or.inr (Or.inr (Or.inl h))⟩

/-- **A leanSPHINCS claim neither backed nor at the frontier gives an event at a node listing
it**, or a collision among the listed inputs. -/
theorem sphincs_claim_event (hG : GuestKnowledgeSoundness D) (L : List Bytes)
    (claim : LeanSphincsClaim) :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      Verifier.verify guestBytecode (statementDigest guestSeed s) π = true →
      s.deferredClaim.HoldsWithShape guestBytecode → claim ∈ s.claims.sphincs →
      ¬ SphincsBacked (treeNodes D L level depth s π) claim →
      ¬ (∃ n ∈ treeNodes D L level depth s π, n.level = level + depth ∧
        claim ∈ n.statement.claims.sphincs) →
      ListCollision L ∨ ∃ n ∈ treeNodes D L level depth s π, claim ∈ n.statement.claims.sphincs ∧
        PathEvent L (fun st ↦ claim ∈ st.claims.sphincs) n
  | 0, level, s, π, _, _, hc, _, hf =>
    absurd ⟨_, root_mem_treeNodes L level 0 s π, rfl, hc⟩ hf
  | depth + 1, level, s, π, hacc, hs, hc, hb, hf => by
    rcases node_sound hG (L := L) level hacc hs with ⟨dec, hdec, -, -, hrel⟩ | he
    · have hdec : nodeDecoding D L s π = some dec := hdec
      obtain ⟨-, hx, -, hxc⟩ := hrel.1
      rcases hxc claim hc with hraw | ⟨c, hcm, hcl⟩
      · obtain ⟨raw, hmem, rfl⟩ := List.mem_map.mp hraw
        exact absurd ⟨_, root_mem_treeNodes L level (depth + 1) s π, dec, hdec, raw.2, hmem,
          hx raw hmem⟩ hb
      · rcases Guest.Batch.children_sound (bytecode := guestBytecode) hrel hs with hch | hbad
        · rcases sphincs_claim_event hG L claim depth (level + 1) c.statement c.proof (hch c hcm).1
              (hch c hcm).2 hcl
              (fun ⟨n, hn, h⟩ ↦ hb ⟨n, mem_treeNodes_child hdec hcm hn, h⟩)
              (fun ⟨n, hn, hl, h⟩ ↦ hf ⟨n, mem_treeNodes_child hdec hcm hn, by rw [hl]; omega, h⟩)
            with hcol | ⟨n, hn, hcn, he⟩
          · exact Or.inl hcol
          · exact Or.inr ⟨n, mem_treeNodes_child hdec hcm hn, hcn, he⟩
        · exact Or.inr ⟨_, root_mem_treeNodes L level (depth + 1) s π, hc,
            Or.inr (Or.inr (Or.inr ⟨dec, hdec, ⟨c, hcm, hcl⟩, hbad⟩))⟩
    · have hr := root_mem_treeNodes (D := D) L level (depth + 1) s π
      rcases he with h | h | h | h
      · exact Or.inr ⟨_, hr, hc, Or.inl h⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, hr, hc, Or.inr (Or.inl h)⟩
      · exact Or.inr ⟨_, hr, hc, Or.inr (Or.inr (Or.inl h))⟩

/-- **A DA digest other than zero that is not at the frontier is opened at a node carrying it**, or
gives an event at a node carrying it, or a collision among the listed inputs. -/
theorem da_digest_event (hG : GuestKnowledgeSoundness D) (L : List Bytes) {δ : Digest}
    (hδ : δ ≠ zeroDigest) :
    ∀ (depth level : ℕ) (s : NodeStatement) (π : Proof),
      Verifier.verify guestBytecode (statementDigest guestSeed s) π = true →
      s.deferredClaim.HoldsWithShape guestBytecode → s.claims.daDigest = δ →
      ¬ (∃ n ∈ treeNodes D L level depth s π, n.level = level + depth ∧
        n.statement.claims.daDigest = δ) →
      ListCollision L ∨
        (∃ n ∈ treeNodes D L level depth s π, ∃ dec, n.decoding = some dec ∧ ∃ c matrix,
          dec.witness.daMatrix = some (c, matrix) ∧ daClaimDigest c = δ ∧
          Da.MatrixWitness.Opens c.daRoot c.membershipChallenge matrix) ∨
        ∃ n ∈ treeNodes D L level depth s π, n.statement.claims.daDigest = δ ∧
          PathEvent L (fun st ↦ st.claims.daDigest = δ) n
  | 0, level, s, π, _, _, hd, hf =>
    absurd ⟨_, root_mem_treeNodes L level 0 s π, rfl, hd⟩ hf
  | depth + 1, level, s, π, hacc, hs, hd, hf => by
    have hr := root_mem_treeNodes (D := D) L level (depth + 1) s π
    rcases node_sound hG (L := L) level hacc hs with ⟨dec, hdec, -, -, hrel⟩ | he
    · have hdec : nodeDecoding D L s π = some dec := hdec
      have hda := hrel.2.1
      unfold DaDigestHeld at hda
      rcases hm : dec.witness.daMatrix with _ | ⟨c, matrix⟩
      · rw [hm] at hda
        rcases hda with hz | ⟨c, hcm, hcd⟩
        · exact absurd (hd ▸ hz) hδ
        · rcases Guest.Batch.children_sound (bytecode := guestBytecode) hrel hs with hch | hbad
          · rcases da_digest_event hG L hδ depth (level + 1) c.statement c.proof (hch c hcm).1
                (hch c hcm).2 (hcd.trans hd)
                (fun ⟨n, hn, hl, h⟩ ↦ hf ⟨n, mem_treeNodes_child hdec hcm hn, by rw [hl]; omega, h⟩)
              with hcol | ⟨n, hn, h⟩ | ⟨n, hn, hcn, he⟩
            · exact Or.inl hcol
            · exact Or.inr (Or.inl ⟨n, mem_treeNodes_child hdec hcm hn, h⟩)
            · exact Or.inr (Or.inr ⟨n, mem_treeNodes_child hdec hcm hn, hcn, he⟩)
          · exact Or.inr (Or.inr ⟨_, hr, hd,
              Or.inr (Or.inr (Or.inr ⟨dec, hdec, ⟨c, hcm, hcd.trans hd⟩, hbad⟩))⟩)
      · rw [hm] at hda
        exact Or.inr (Or.inl ⟨_, hr, dec, hdec, c, matrix, hm, hda.1.symm.trans hd, hda.2⟩)
    · rcases he with h | h | h | h
      · exact Or.inr (Or.inr ⟨_, hr, hd, Or.inl h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨_, hr, hd, Or.inr (Or.inl h)⟩)
      · exact Or.inr (Or.inr ⟨_, hr, hd, Or.inr (Or.inr (Or.inl h))⟩)

/-! ## The bound -/

/-- A broken claim on `ρ` is an awareness break, a collision, or one of the three salted
events. -/
theorem freshClaimBroken_cases (hG : GuestKnowledgeSoundness D) {d : ℕ} {ρ : HashSig.Message}
    {o : TreeOutput} (h : FreshClaimBroken D d ρ o) :
    BreaksAwareness D d o ∨ FindsCollision D d o ∨ SaltedEscape D d ρ o ∨
      SaltedBatchBad D d ρ o ∨ SaltedMembership D d ρ o := by
  obtain ⟨hacc, hcl⟩ := h
  by_cases hlc : ListCollision o.list
  · exact Or.inr (Or.inl (Or.inl hlc))
  have hv := verify_of_rootAccepted hacc
  have hcases : ∀ {P : NodeStatement → Prop},
      (∀ st, P st → CarriesMessage o.list ρ o.daRoot st) →
      (ListCollision o.list ∨ ∃ n ∈ o.tree D d, P n.statement ∧ PathEvent o.list P n) →
      BreaksAwareness D d o ∨ FindsCollision D d o ∨ SaltedEscape D d ρ o ∨
        SaltedBatchBad D d ρ o ∨ SaltedMembership D d ρ o := by
    intro P hP he
    rcases he with hlc' | ⟨n, hn, hpn, he⟩
    · exact absurd hlc' hlc
    rcases he with h | h | h | ⟨dec, hdec, ⟨c, hc, hpc⟩, hbad⟩
    · exact Or.inl ⟨n, hn, h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hlc, n, hn, hP _ hpn, h⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨n, hn, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hlc, n, hn, hP _ hpn, dec, hdec, ⟨c, hc, hP _ hpc⟩, hbad⟩)))
  rcases hcl with ⟨claim, hcm, hρ, hnb, hnf⟩ | ⟨claim, hcm, hρ, hnb, hnf⟩ |
      ⟨R, hR, hreach, hnd⟩
  · exact hcases (fun st h ↦ Or.inl (Or.inl ⟨claim, h, hρ⟩))
      (xmss_claim_event hG o.list claim d 0 o.statement o.proof hv hacc.2.1 hcm hnb
        fun ⟨n, hn, hl, h⟩ ↦ hnf ⟨n, hn, by simpa using hl, h⟩)
  · exact hcases (fun st h ↦ Or.inl (Or.inr ⟨claim, h, hρ⟩))
      (sphincs_claim_event hG o.list claim d 0 o.statement o.proof hv hacc.2.1 hcm hnb
        fun ⟨n, hn, hl, h⟩ ↦ hnf ⟨n, hn, by simpa using hl, h⟩)
  · have hnot : ∀ {Q : Digest → Prop}, (∀ R', o.daRoot = some R' → Q R' → False) → ¬ Q R :=
      fun h hq ↦ h R hR hq
    have hA := hnot (Q := fun R' ↦ ∃ n ∈ o.tree D d, ∃ decoding, n.decoding = some decoding ∧
        ∃ matrix, decoding.witness.daMatrix = some (daClaimOf R', matrix) ∧
          Da.MatrixWitness.Opens R' (daClaimOf R').membershipChallenge matrix ∧
          RowsAreCodewords matrix)
      fun R' hR' h ↦ hnd fun R'' hR'' ↦ by
        obtain rfl := Option.some.inj (hR'.symm.trans hR'')
        exact Or.inl h
    have hB := hnot (Q := fun _ ↦ ∃ n ∈ o.tree D d, n.level = d ∧
        n.statement.claims.daDigest = o.statement.claims.daDigest)
      fun R' hR' h ↦ hnd fun R'' hR'' ↦ Or.inr (Or.inl h)
    have hC := hnot (Q := fun R' ↦ daDigestOf (some R') = zeroDigest)
      fun R' hR' h ↦ hnd fun R'' hR'' ↦ by
        obtain rfl := Option.some.inj (hR'.symm.trans hR'')
        exact Or.inr (Or.inr h)
    have hroot : o.statement.claims.daDigest = daDigestOf (some R) := by rw [hacc.2.2, hR]
    have hcarry : ∀ st : NodeStatement, st.claims.daDigest = daDigestOf (some R) →
        CarriesMessage o.list ρ o.daRoot st := fun st h ↦ Or.inr ⟨R, hR, hreach, h, hC⟩
    rcases da_digest_event hG o.list hC d 0 o.statement o.proof hv hacc.2.1 hroot
        (fun ⟨n, hn, hl, h⟩ ↦ hB ⟨n, hn, by simpa using hl, h.trans hroot.symm⟩) with
      hlc' | ⟨n, hn, dec, hdec, c, m, hm, hcd, ho⟩ | ⟨n, hn, hcn, he⟩
    · exact absurd hlc' hlc
    · by_cases hpre : daClaimPreimage c = daClaimPreimage (daClaimOf R)
      · obtain rfl := daClaimPreimage_injective hpre
        by_cases hcw : RowsAreCodewords m
        · exact absurd ⟨n, hn, dec, hdec, m, hm, ho, hcw⟩ hA
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hlc, n, hn, dec, hdec, R, m, hm, hreach,
            ho, hcw⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨R, hR, n, hn, dec, hdec, c, m, hm, hpre, hcd⟩)))
    · exact hcases hcarry (Or.inr ⟨n, hn, hcn, he⟩)

/-- **Soundness for fresh messages** for a decoder program with leanVM's guest soundness. -/
theorem freshMessageSoundness_of (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D) :
    FreshMessageSoundness D := by
  intro d s t κ hZT A
  set m := uniformMessage.toOuterMeasure
  let S1 := {ρ | BreaksAwareness D d (outputOn A s t ρ)}
  let S2 := {ρ | FindsCollision D d (outputOn A s t ρ)}
  let S3 := {ρ | ∃ o, runOn A s t ρ = some o ∧ SaltedEscape D d ρ o}
  let S4 := {ρ | ∃ o, runOn A s t ρ = some o ∧ SaltedBatchBad D d ρ o}
  let S5 := {ρ | ∃ o, runOn A s t ρ = some o ∧ SaltedMembership D d ρ o}
  have hsub : {ρ | ∃ o, runOn A s t ρ = some o ∧ FreshClaimBroken D d ρ o} ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    rintro ρ ⟨o, ho, hb⟩
    have hout : outputOn A s t ρ = o := by simp [outputOn, ho]
    rcases freshClaimBroken_cases hG hb with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl
        (show BreaksAwareness D d (outputOn A s t ρ) by rw [hout]; exact h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        (show FindsCollision D d (outputOn A s t ρ) by rw [hout]; exact h))))
    · exact Or.inl (Or.inl (Or.inr ⟨o, ho, h⟩))
    · exact Or.inl (Or.inr ⟨o, ho, h⟩)
    · exact Or.inr ⟨o, ho, h⟩
  obtain ⟨hw, hbt, hmb⟩ := hZT A
  have h3 : m S3 ≤ κ * expectedAttempts D d A s t * 2⁻¹ ^ 128 + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 :=
    hw.trans (by gcongr; exact certEscapeBound_le)
  have h4 : m S4 ≤ κ * expectedAttempts D d A s t * (17 * 2⁻¹ ^ 191) + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 := by
    refine hbt.trans (le_of_eq ?_)
    rw [Guest.Batch.batchε_eq_pow]
    norm_num
  have h5 : m S5 ≤ κ * expectedAttempts D d A s t * ((2 ^ 14 - 1) * 2⁻¹ ^ 192) +
      (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 :=
    hmb.trans (by gcongr; exact membershipDensity_le)
  calc m {ρ | ∃ o, runOn A s t ρ = some o ∧ FreshClaimBroken D d ρ o}
      ≤ m (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) := MeasureTheory.measure_mono hsub
    _ ≤ m S1 + m S2 + m S3 + m S4 + m S5 := by
      refine (MeasureTheory.measure_union_le _ _).trans ?_
      gcongr
      refine (MeasureTheory.measure_union_le _ _).trans ?_
      gcongr
      refine (MeasureTheory.measure_union_le _ _).trans ?_
      gcongr
      exact MeasureTheory.measure_union_le _ _
    _ ≤ m S1 + m S2 + (κ * expectedAttempts D d A s t * 2⁻¹ ^ 128 + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256) +
        (κ * expectedAttempts D d A s t * (17 * 2⁻¹ ^ 191) + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256) +
        (κ * expectedAttempts D d A s t * ((2 ^ 14 - 1) * 2⁻¹ ^ 192) + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256) := by
      gcongr
    _ = Adv.aware uniformMessage (outputOn A s t) D d +
          Adv.collision uniformMessage (outputOn A s t) D d +
          κ * expectedAttempts D d A s t * (2⁻¹ ^ 128 + 17 * 2⁻¹ ^ 191 + (2 ^ 14 - 1) * 2⁻¹ ^ 192) +
          3 * (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 := by
      simp only [Adv.aware, Adv.collision]
      ring

/-! ## The expected attempts -/

/-- The attempts grow with the number of nodes. -/
theorem attempts_mono {N N' : ℕ} (h : N ≤ N') (t : ℕ) : attempts N t ≤ attempts N' t := by
  unfold attempts
  gcongr

/-- **The expected attempts are at most the attempts at `N` nodes** where every output of the
program has at most `N` nodes carrying `ρ`, distinct as statement and proof. -/
theorem expectedAttempts_le {d N : ℕ} {A : Cost.MachineProgram} {s t : ℕ}
    (h : ∀ ρ o, runOn A s t ρ = some o → (messageNodes D d ρ o).ncard ≤ N) :
    expectedAttempts D d A s t ≤ attempts N t := by
  unfold expectedAttempts
  calc ∑' ρ, uniformMessage ρ *
        attempts ((runOn A s t ρ).elim 0 fun o ↦ (messageNodes D d ρ o).ncard) t
      ≤ ∑' ρ, uniformMessage ρ * attempts N t := by
        refine ENNReal.tsum_le_tsum fun ρ ↦ ?_
        gcongr
        refine attempts_mono ?_ t
        cases hr : runOn A s t ρ with
        | none => exact Nat.zero_le N
        | some o => exact h ρ o hr
    _ = attempts N t := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **A tree of depth `d` has at most `maxTreeNodes d` nodes carrying `ρ`**, for a decoder program
with leanVM's guest soundness. -/
theorem messageNodes_ncard_le (hG : GuestKnowledgeSoundness D) (d : ℕ) (ρ : HashSig.Message)
    (o : TreeOutput) : (messageNodes D d ρ o).ncard ≤ maxTreeNodes d := by
  classical
  have hsub : messageNodes D d ρ o ⊆
      ↑(((o.tree D d).map fun n ↦ (n.statement, n.proof)).toFinset) := by
    rintro p ⟨n, hn, -, rfl⟩
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨n, hn, rfl⟩
  calc (messageNodes D d ρ o).ncard
      ≤ (↑(((o.tree D d).map fun n ↦ (n.statement, n.proof)).toFinset) :
          Set (NodeStatement × Proof)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (((o.tree D d).map fun n ↦ (n.statement, n.proof)).toFinset).card := Set.ncard_coe_finset _
    _ ≤ ((o.tree D d).map fun n ↦ (n.statement, n.proof)).length := List.toFinset_card_le _
    _ = (o.tree D d).length := List.length_map _
    _ ≤ maxTreeNodes d :=
      ((extractorRunningTime_of D hG).2 o.list d o.statement o.proof).1

/-- **The expected attempts in a tree of depth `d`** are at most the attempts at `maxTreeNodes d`
nodes. -/
theorem expectedAttempts_le_depth (hG : GuestKnowledgeSoundness D) (d : ℕ)
    (A : Cost.MachineProgram) (s t : ℕ) :
    expectedAttempts D d A s t ≤ attempts (maxTreeNodes d) t :=
  expectedAttempts_le fun ρ o _ ↦ messageNodes_ncard_le hG d ρ o

end
end Recursion
