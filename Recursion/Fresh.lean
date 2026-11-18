/-
  Recursion.Fresh

  Soundness for fresh messages under the zero-testing hypothesis, for any decoder program with
  leanVM's guest soundness.
-/

module

public import RecursionStatement.Fresh
public import Recursion.Tree
public import LeanVM.Protocol.EndToEnd.Sound.Theorem
public import LeanVM.Guest.Batch.Rom
public import LeanVM.Cost.Bounds.Step

/-!
# Soundness for fresh messages, proved

* `keccakF_le_keccakCost`: leanVM's compiled Keccak-f costs at most `keccakCost` (its
  `keccakF_cost`).
* `witnessDensity_le`: the density of bad challenges is at most `2^-128` (leanVM's
  `leanVmCert_bound`).
* `xmss_claim_event`, `sphincs_claim_event`: **a root claim that is neither backed nor at the
  frontier gives an event at a node that lists it**: an event of that node's proof or decoding, or a
  bad batching challenge at a node that passes the claim to a child, or a collision among the
  listed inputs. The proof follows the claim's path down the tree: at an explained node the claim
  is held by a raw signature or passed to a child that lists it, and that child's proof is accepted
  unless the node's batching is bad (leanVM's `children_sound`).
* `freshMessageSoundness_of`: `FreshMessageSoundness` for every decoder program with leanVM's guest
  soundness. A broken claim on `ρ` gives an event at a node listing `ρ`; awareness and collisions
  are read on the advantages, and the escapes and bad batchings at such nodes, without a list
  collision, on the hypothesis, whose densities `witnessDensity_le` and leanVM's `batchε_eq_pow`
  bound.
-/

namespace Recursion

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node
open scoped ENNReal

@[expose] public section

/-! ## The constants -/

section KeccakCost

open LeanVM.Cost LeanVM.Cost.Extractor LeanVM.Cost.Library Auto.LeanVM.Cost.Extractor

/-- **leanVM's compiled Keccak-f costs at most `keccakCost`.** -/
theorem keccakF_le_keccakCost (P : MachineProgram)
    (hP : Includes P executeWithShared.c260.lam5.lam0.lam0.costDeps)
    (hF : Includes P listFoldl.costDeps) (a : KeccakState) :
    machineCost P listFoldl.costIdx
      [.closure executeWithShared.c260.lam5.lam0.lam0.costIdx [], encodeValue a,
        encodeValue keccakRC] ≤ keccakCost :=
  Bounds.keccakF_cost P hP hF a

end KeccakCost

/-- **The density of bad challenges is at most `2^-128`.** -/
theorem witnessDensity_le : witnessDensity ≤ 2⁻¹ ^ 128 :=
  iSup₂_le fun input h ↦ LeanVM.Protocol.EndToEnd.Sound.leanVmCert_bound _ input h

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

/-! ## The bound -/

/-- A broken claim on `ρ` is an awareness break, a collision, or one of the two salted events. -/
theorem freshClaimBroken_cases (hG : GuestKnowledgeSoundness D) {d N : ℕ} {ρ : HashSig.Message}
    {o : TreeOutput} (h : FreshClaimBroken D d N ρ o) :
    BreaksAwareness D d o ∨ FindsCollision D d o ∨ SaltedEscape D d N ρ o ∨
      SaltedBatchBad D d N ρ o := by
  obtain ⟨hacc, hfew, hcl⟩ := h
  by_cases hlc : ListCollision o.list
  · exact Or.inr (Or.inl (Or.inl hlc))
  have hv := verify_of_rootAccepted hacc
  have hcases : ∀ {P : NodeStatement → Prop}, (∀ st, P st → ListsMessage ρ st) →
      (ListCollision o.list ∨ ∃ n ∈ o.tree D d, P n.statement ∧ PathEvent o.list P n) →
      BreaksAwareness D d o ∨ FindsCollision D d o ∨ SaltedEscape D d N ρ o ∨
        SaltedBatchBad D d N ρ o := by
    intro P hP he
    rcases he with hlc' | ⟨n, hn, hpn, he⟩
    · exact absurd hlc' hlc
    rcases he with h | h | h | ⟨dec, hdec, ⟨c, hc, hpc⟩, hbad⟩
    · exact Or.inl ⟨n, hn, h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hlc, hfew, n, hn, hP _ hpn, h⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨n, hn, h⟩)))
    · exact Or.inr (Or.inr (Or.inr ⟨hlc, hfew, n, hn, dec, hdec, ⟨c, hc, hP _ hpc⟩, hbad⟩))
  rcases hcl with ⟨claim, hcm, hρ, hnb, hnf⟩ | ⟨claim, hcm, hρ, hnb, hnf⟩
  · exact hcases (fun st h ↦ Or.inl ⟨claim, h, hρ⟩)
      (xmss_claim_event hG o.list claim d 0 o.statement o.proof hv hacc.2.1 hcm hnb
        fun ⟨n, hn, hl, h⟩ ↦ hnf ⟨n, hn, by simpa using hl, h⟩)
  · exact hcases (fun st h ↦ Or.inr ⟨claim, h, hρ⟩)
      (sphincs_claim_event hG o.list claim d 0 o.statement o.proof hv hacc.2.1 hcm hnb
        fun ⟨n, hn, hl, h⟩ ↦ hnf ⟨n, hn, by simpa using hl, h⟩)

/-- **Soundness for fresh messages** for a decoder program with leanVM's guest soundness. -/
theorem freshMessageSoundness_of (D : Cost.MachineProgram) (hG : GuestKnowledgeSoundness D) :
    FreshMessageSoundness D := by
  intro d N s t κ hZT A
  set m := uniformMessage.toOuterMeasure
  let S1 := {ρ | BreaksAwareness D d (outputOn A s t ρ)}
  let S2 := {ρ | FindsCollision D d (outputOn A s t ρ)}
  let S3 := {ρ | ∃ o, runOn A s t ρ = some o ∧ SaltedEscape D d N ρ o}
  let S4 := {ρ | ∃ o, runOn A s t ρ = some o ∧ SaltedBatchBad D d N ρ o}
  have hsub : {ρ | ∃ o, runOn A s t ρ = some o ∧ FreshClaimBroken D d N ρ o} ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 := by
    rintro ρ ⟨o, ho, hb⟩
    have hout : outputOn A s t ρ = o := by simp [outputOn, ho]
    rcases freshClaimBroken_cases hG hb with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (show BreaksAwareness D d (outputOn A s t ρ) by rw [hout]; exact h)))
    · exact Or.inl (Or.inl (Or.inr (show FindsCollision D d (outputOn A s t ρ) by rw [hout]; exact h)))
    · exact Or.inl (Or.inr ⟨o, ho, h⟩)
    · exact Or.inr ⟨o, ho, h⟩
  obtain ⟨hw, hbt⟩ := hZT A
  have h3 : m S3 ≤ κ * attempts N t * 2⁻¹ ^ 128 + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 :=
    hw.trans (by gcongr; exact witnessDensity_le)
  have h4 : m S4 ≤ κ * attempts N t * (17 * 2⁻¹ ^ 191) + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 := by
    refine hbt.trans (le_of_eq ?_)
    rw [Guest.Batch.batchε_eq_pow]
    norm_num
  calc m {ρ | ∃ o, runOn A s t ρ = some o ∧ FreshClaimBroken D d N ρ o}
      ≤ m (S1 ∪ S2 ∪ S3 ∪ S4) := MeasureTheory.measure_mono hsub
    _ ≤ m S1 + m S2 + m S3 + m S4 := by
      refine (MeasureTheory.measure_union_le _ _).trans ?_
      gcongr
      refine (MeasureTheory.measure_union_le _ _).trans ?_
      gcongr
      exact MeasureTheory.measure_union_le _ _
    _ ≤ m S1 + m S2 + (κ * attempts N t * 2⁻¹ ^ 128 + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256) +
        (κ * attempts N t * (17 * 2⁻¹ ^ 191) + (s : ℝ≥0∞) * t * 2⁻¹ ^ 256) := by
      gcongr
    _ = Adv.aware uniformMessage (outputOn A s t) D d +
          Adv.collision uniformMessage (outputOn A s t) D d +
          κ * attempts N t * (2⁻¹ ^ 128 + 17 * 2⁻¹ ^ 191) + 2 * (s : ℝ≥0∞) * t * 2⁻¹ ^ 256 := by
      simp only [Adv.aware, Adv.collision]
      ring

end
end Recursion
