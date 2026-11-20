/-
  Recursion.Aggregation

  Aggregation soundness for any decoder program with leanVM's guest soundness.
-/

module

public import RecursionStatement.Aggregation
public import Recursion.Tree
public import Recursion.Cost
public import LeanVM.Protocol.EndToEnd.Sound.Theorem
public import LeanVM.Guest.Batch.Rom
public import LeanVM.Cost.Bounds.Step
public import LeanDa.Security

/-!
# Aggregation soundness, proved

* `roundError_le`: the round error is at most `2^-128` (leanVM's `leanVmCert_bound`).
* `batchingError_eq`: the batching error is `17·2^-191` (leanVM's `batchε_eq_pow`).
* `membershipError_le`: the membership error is at most `(2^14 - 1)·2^-192` (leanDA's
  `card_acceptSet_le`, `card_E`).
* `batching_add_membership_le`: the batching and membership errors' bounds sum to at most
  `2^-177`.
* `xmss_claim_event`, `sphincs_claim_event`: **a root claim that is neither backed nor at the
  frontier gives an event at a node that lists it**: an event of that node's proof or decoding, or a
  bad batching challenge at a node that passes the claim to a child, or a collision among the
  listed inputs. The proof follows the claim's path down the tree: at an explained node the claim
  is held by a raw signature or passed to a child that lists it, and that child's proof is accepted
  unless the node's batching is bad (leanVM's `children_sound`).
* `da_digest_event`: **a DA digest other than zero that is not at the frontier is opened at a node
  carrying it, or gives an event at such a node**, or a collision among the listed inputs, by the
  same path: at an explained node the digest is a matrix's claim's or passed to a child.
* `claimsNotHeld_cases`: an accepted root whose claims on the message are not held breaks
  awareness, finds a collision, or has one of the three events on the message. A claim on the
  message that is not held gives an event at a node that carries the message; for the DA root, an
  opened claim is the derived one (its rows not codewords: a bad membership challenge for a root
  that depends on the message) or collides with it.
* `aggregationSoundness_of`: `AggregationSoundness` for every decoder program with leanVM's guest
  soundness. Awareness and collisions are excluded by the event, and the three events on the
  message are bounded by the hypothesis, whose errors `roundError_le`, `batchingError_eq` and
  `membershipError_le` bound; `batching_add_membership_le` rounds the last two up to `2^-177`.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## The constants -/

/-- **The round error is at most `2^-128`.** -/
theorem roundError_le : roundError ≤ 2⁻¹ ^ 128 :=
  iSup₂_le fun input h ↦ LeanVM.Protocol.EndToEnd.Sound.leanVmCert_bound _ input h

/-- **The batching error is `17·2^-191`.** -/
theorem batchingError_eq : batchingError = 17 * 2⁻¹ ^ 191 := by
  rw [batchingError, Guest.Batch.batchε_eq_pow]
  norm_num

/-- **The membership error is at most `(2^14 - 1)·2^-192`.** -/
theorem membershipError_le : membershipError ≤ (2 ^ 14 - 1) * 2⁻¹ ^ 192 := by
  refine iSup₂_le fun w hw ↦ ?_
  rw [LeanDa.card_E, ENNReal.div_eq_inv_mul, mul_comm]
  have hc : ((LeanDa.acceptSet w).card : ℝ≥0∞) ≤ 2 ^ 14 - 1 := by
    have := LeanDa.card_acceptSet_le hw
    exact_mod_cast this
  calc ((LeanDa.acceptSet w).card : ℝ≥0∞) * ((2 ^ 192 : ℕ) : ℝ≥0∞)⁻¹
      ≤ (2 ^ 14 - 1) * ((2 ^ 192 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
    _ = (2 ^ 14 - 1) * 2⁻¹ ^ 192 := by rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-- `2^-n` is `2^k` times `2^-(n + k)`. -/
theorem two_inv_pow_eq_mul (n k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ n = 2 ^ k * 2⁻¹ ^ (n + k) := by
  rw [pow_add, ← mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ k), mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]

/-- **The bounds of the batching and membership errors sum to at most `2^-177`**:
`17·2^-191 + (2^14 - 1)·2^-192 = 16417·2^-192 ≤ 2^15·2^-192`. -/
theorem batching_add_membership_le :
    17 * 2⁻¹ ^ 191 + (2 ^ 14 - 1) * 2⁻¹ ^ 192 ≤ (2⁻¹ ^ 177 : ℝ≥0∞) := by
  have h14 : (2 ^ 14 - 1 : ℝ≥0∞) = 16383 :=
    ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)
  rw [two_inv_pow_eq_mul 191 1, two_inv_pow_eq_mul 177 15, h14]
  calc 17 * (2 ^ 1 * 2⁻¹ ^ (191 + 1)) + 16383 * (2 : ℝ≥0∞)⁻¹ ^ 192
      = 16417 * 2⁻¹ ^ 192 := by ring
    _ ≤ 2 ^ 15 * 2⁻¹ ^ (177 + 15) := by gcongr; norm_num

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

/-- **Claims on the message that are not held**: a leanXMSS or leanSPHINCS claim of the root on the
message with no raw signature and in no frontier node's list, or a DA root that reaches the
message and is not held. -/
theorem not_messageClaimsHeld {d : ℕ} {message : HashSig.Message} {o : TreeOutput}
    (h : ¬ MessageClaimsHeld D d message o) :
    (∃ claim ∈ o.statement.claims.xmss, claim.2 = message ∧ ¬ XmssBacked (o.tree D d) claim ∧
        ¬ ∃ n ∈ o.tree D d, n.level = d ∧ claim ∈ n.statement.claims.xmss) ∨
      (∃ claim ∈ o.statement.claims.sphincs, claim.2 = message ∧
        ¬ SphincsBacked (o.tree D d) claim ∧
        ¬ ∃ n ∈ o.tree D d, n.level = d ∧ claim ∈ n.statement.claims.sphincs) ∨
      ∃ R, o.daRoot = some R ∧ ReachesMessage o.list message R ∧
        ¬ DaHeld d o.daRoot o.statement (o.tree D d) :=
  Classical.byContradiction fun hn ↦ h
    ⟨fun claim hc hm ↦ Classical.byContradiction fun hx ↦
        hn (Or.inl ⟨claim, hc, hm, fun hb ↦ hx (Or.inl hb), fun hf ↦ hx (Or.inr hf)⟩),
      fun claim hc hm ↦ Classical.byContradiction fun hx ↦
        hn (Or.inr (Or.inl ⟨claim, hc, hm, fun hb ↦ hx (Or.inl hb), fun hf ↦ hx (Or.inr hf)⟩)),
      fun R hR hreach ↦ Classical.byContradiction fun hx ↦
        hn (Or.inr (Or.inr ⟨R, hR, hreach, hx⟩))⟩

/-- **An accepted root whose claims on the message are not held** breaks awareness, finds a
collision, or has one of the three events on the message. -/
theorem claimsNotHeld_cases (hG : GuestKnowledgeSoundness D) {d : ℕ} {message : HashSig.Message}
    {o : TreeOutput} (hacc : RootAccepted o.statement o.proof o.daRoot)
    (hnh : ¬ MessageClaimsHeld D d message o) :
    BreaksAwareness D d o ∨ FindsCollision D d o ∨ EscapeOnMessage D d message o ∨
      BadBatchingOnMessage D d message o ∨ BadMembershipOnMessage D d message o := by
  have hcl := not_messageClaimsHeld hnh
  by_cases hlc : ListCollision o.list
  · exact Or.inr (Or.inl (Or.inl hlc))
  have hv := verify_of_rootAccepted hacc
  have hcases : ∀ {P : NodeStatement → Prop},
      (∀ st, P st → CarriesMessage o.list message o.daRoot st) →
      (ListCollision o.list ∨ ∃ n ∈ o.tree D d, P n.statement ∧ PathEvent o.list P n) →
      BreaksAwareness D d o ∨ FindsCollision D d o ∨ EscapeOnMessage D d message o ∨
        BadBatchingOnMessage D d message o ∨ BadMembershipOnMessage D d message o := by
    intro P hP he
    rcases he with hlc' | ⟨n, hn, hpn, he⟩
    · exact absurd hlc' hlc
    rcases he with h | h | h | ⟨dec, hdec, ⟨c, hc, hpc⟩, hbad⟩
    · exact Or.inl ⟨n, hn, h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hlc, n, hn, hP _ hpn, h⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨n, hn, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hlc, n, hn, hP _ hpn, dec, hdec, ⟨c, hc, hP _ hpc⟩, hbad⟩)))
  rcases hcl with ⟨claim, hcm, hm, hnb, hnf⟩ | ⟨claim, hcm, hm, hnb, hnf⟩ |
      ⟨R, hR, hreach, hnd⟩
  · exact hcases (fun st h ↦ Or.inl (Or.inl ⟨claim, h, hm⟩))
      (xmss_claim_event hG o.list claim d 0 o.statement o.proof hv hacc.2.1 hcm hnb
        fun ⟨n, hn, hl, h⟩ ↦ hnf ⟨n, hn, by simpa using hl, h⟩)
  · exact hcases (fun st h ↦ Or.inl (Or.inr ⟨claim, h, hm⟩))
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
        CarriesMessage o.list message o.daRoot st := fun st h ↦ Or.inr ⟨R, hR, hreach, h, hC⟩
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

/-- **Aggregation soundness** for a decoder program with leanVM's guest soundness. -/
theorem aggregationSoundness_of (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D) :
    AggregationSoundness D := by
  intro keccakCost hKeccak A d budget
  obtain ⟨h1, h2, h3⟩ := hKeccak A d budget
  simp only [messageProbability] at h1 h2 h3 ⊢
  set μ := (Cslib.Probability.PMF.uniformOfFintype HashSig.Message).toOuterMeasure
  let S1 := {message | ∃ o ∈ A.treeOutput budget message, EscapeOnMessage D d message o}
  let S2 := {message | ∃ o ∈ A.treeOutput budget message, BadBatchingOnMessage D d message o}
  let S3 := {message | ∃ o ∈ A.treeOutput budget message, BadMembershipOnMessage D d message o}
  have hsub : {message | ∃ o ∈ A.treeOutput budget message,
      RootAccepted o.statement o.proof o.daRoot ∧ ¬ MessageClaimsHeld D d message o ∧
        ¬ BreaksAwareness D d o ∧ ¬ FindsCollision D d o} ⊆ S1 ∪ S2 ∪ S3 := by
    rintro message ⟨o, ho, hacc, hnh, hna, hnc⟩
    rcases claimsNotHeld_cases hG hacc hnh with h | h | h | h | h
    · exact absurd h hna
    · exact absurd h hnc
    · exact Or.inl (Or.inl ⟨o, ho, h⟩)
    · exact Or.inl (Or.inr ⟨o, ho, h⟩)
    · exact Or.inr ⟨o, ho, h⟩
  refine (MeasureTheory.measure_mono hsub).trans ?_
  refine ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [batchingError_eq]
  calc
    _ ≤ keccakEvaluations keccakCost d budget * 2⁻¹ ^ 128 +
          (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 +
        (keccakEvaluations keccakCost d budget * (17 * 2⁻¹ ^ 191) +
          (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256) +
        (keccakEvaluations keccakCost d budget * ((2 ^ 14 - 1) * 2⁻¹ ^ 192) +
          (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256) := by
      gcongr
      · exact roundError_le
      · exact membershipError_le
    _ = keccakEvaluations keccakCost d budget *
            (2⁻¹ ^ 128 + (17 * 2⁻¹ ^ 191 + (2 ^ 14 - 1) * 2⁻¹ ^ 192)) +
          3 * (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 := by
      ring
    _ ≤ keccakEvaluations keccakCost d budget * (2⁻¹ ^ 128 + 2⁻¹ ^ 177) +
          3 * (A.size : ℝ≥0∞) * budget * 2⁻¹ ^ 256 := by
      gcongr
      exact batching_add_membership_le

end
end Recursion
