/-
  Recursion.Salted.Batch

  The batching of a node's children from any seed state: an accepted batching whose deferred claim
  holds makes the children's claims true, unless a challenge is bad; and it defers a claim of the
  bytecode's shape.
-/

module

public import Recursion.Salted.Verify
public import LeanVM.Guest.Batch.Node

/-!
# The batching from a seed state

leanVM proves its batching sound from its fixed seed (`batch_sound`, `batchRun_batchOf_iff`). The
proofs read the seed only as the sponge the transcript starts from; here they are restated from any
seed state `S`, the batching's seed call under a seed among them.

* `runBatchFrom_eq`: the batching run from `S` is the compiled run from the sponge at `S`.
* `rounds_length_of_acceptsFrom`, `acceptsFrom_iff`: an accepting run has `log₂ |bytecode|` rounds,
  and accepts exactly where the sumcheck's final check passes at the claim it defers.
* `batchFrom_sound`: an accepted batching whose deferred claim holds, of children whose claims have
  the bytecode's shapes, makes every child's claims true, or a challenge is bad (`BatchBadFrom`).
* `saltedBatched_shape`: the deferred claim has the bytecode's shape.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Batch

@[expose] public section

/-- The sponge after the batching's absorptions, from the seed state `S`. -/
def batchSpongeFrom (S : KeccakState) (cs : List ChildClaims) : Sponge :=
  obsAll ⟨S, []⟩ (cellsBeforeChallenge cs)

/-- **The batching run from `S`** is the compiled run from the sponge at `S`. -/
theorem runBatchFrom_eq (P : VerifierProgram Bool) (S : KeccakState) (stream : List E) :
    Id.run (runProof (m := Id) keccakF1600 P S ⟨stream, []⟩) =
      match runD P ⟨⟨S, []⟩, stream, [], []⟩ with
      | some (true, s) => s.stream.isEmpty && s.openings.isEmpty
      | _ => false := by
  rw [runProof_eq_withHash, keccak256With_keccakF1600]
  rfl

/-- The run of the batching from `S`, with the count's and the children's cells read. -/
theorem runD_batchOfFrom (check : DeferredClaim → Prop) {bytecode : List K} {cs : List ChildClaims}
    (S : KeccakState) (rest : List E) :
    runD (nodeBatchingProgram check bytecode cs) ⟨⟨S, []⟩, cellsBeforeChallenge cs ++ rest, [], []⟩ =
      runD (batchingAfterChildren check bytecode cs) ⟨batchSpongeFrom S cs, rest, [], []⟩ := by
  rw [nodeBatchingProgram, runD_bind_of_runsTo (runsTo_readN' _ (cellsBeforeChallenge cs) rfl),
    ← List.nil_append rest, runD_bind_of_runsTo (runsTo_require rfl _)]
  rfl

/-- **An accepting run from `S` has `log₂ |bytecode|` rounds.** -/
theorem rounds_length_of_acceptsFrom {check : DeferredClaim → Prop} {bytecode : List K}
    {cs : List ChildClaims} {h : BatchingHints} {S : KeccakState}
    (hacc : Id.run (runProof (m := Id) keccakF1600 (nodeBatchingProgram check bytecode cs) S
      ⟨batchingStream cs h, []⟩) = true) :
    h.sumcheckMessages.length = Nat.log2 bytecode.length := by
  rw [runBatchFrom_eq] at hacc
  rw [batchStream_eq, runD_batchOfFrom check, batchingAfterChildren,
    ← List.nil_append (List.flatMap _ _ ++ _), runD_bind_of_runsTo (runsTo_sampleE _)] at hacc
  generalize hR : runD (sumcheckRoundsProgram _ _ >>= _) _ = R at hacc
  rcases R with _ | ⟨_ | _, s⟩
  · simp at hacc
  · simp at hacc
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at hacc
    obtain ⟨hle, x, sp', hx⟩ := runD_roundsProg_bind _ _ _ _ _ _ _ hR
    have h1 := runD_tail_accepts hx hacc.1
    simp only [List.length_drop, List.length_append, length_rounds_flat, List.length_singleton]
      at h1 hle
    omega

/-- **With the program's rounds, the batching from `S` accepts exactly at its final check**: the
sumcheck from the lambdas' batched claim ends at the final value times the batched weight, and the
deferred claim is the sumcheck's point with the final value. -/
theorem acceptsFrom_iff {bytecode : List K} {cs : List ChildClaims} {h : BatchingHints}
    {d : DeferredClaim} {S : KeccakState}
    (hr : h.sumcheckMessages.length = Nat.log2 bytecode.length) :
    Id.run (runProof (m := Id) keccakF1600 (nodeBatchingProgram (· = d) bytecode cs) S
      ⟨batchingStream cs h, []⟩) = true ↔
      let L := sqL cs.length (batchSpongeFrom S cs)
      let R := rsRun h.sumcheckMessages (batchedClaim cs L.1) L.2
      R.1.2 = h.finalBytecodeValue * batchedBytecodeWeight cs L.1 R.1.1 ∧
        d = ⟨R.1.1, h.finalBytecodeValue⟩ := by
  rw [runBatchFrom_eq]
  rw [batchStream_eq, runD_batchOfFrom _, batchingAfterChildren,
    ← List.nil_append (List.flatMap _ _ ++ _),
    runD_bind_of_runsTo (runsTo_sampleE _),
    runD_bind_of_runsTo (runsTo_roundsProg h.sumcheckMessages _ _ hr),
    ← List.append_nil [h.finalBytecodeValue],
    runD_bind_of_runsTo (runsTo_readE _ _), runD_require_true]
  simp only [sqL]
  split_ifs with hc
  · simp only [List.isEmpty_nil, Bool.and_self, true_iff]
    exact ⟨hc.1, hc.2.symm⟩
  · simp only [false_iff, not_and]
    intro h1 h2
    exact hc ⟨h1, h2.symm⟩

/-- **The batching from `S` is sound, challenge by challenge**: an accepted batching whose deferred
claim holds, of children whose claims have the bytecode's shapes, makes every child's claims true,
or one of its challenges is bad. -/
theorem batchFrom_sound {bytecode : List K} {cs : List ChildClaims} {h : BatchingHints}
    {d : DeferredClaim} {S : KeccakState}
    (hacc : Id.run (runProof (m := Id) keccakF1600 (nodeBatchingProgram (· = d) bytecode cs) S
      ⟨batchingStream cs h, []⟩) = true)
    (hd : d.HoldsWithShape bytecode)
    (hf : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = Nat.log2 bytecode.length)
    (hc : ∀ c ∈ cs, c.carriedClaim.HasBytecodeShape bytecode) :
    (∀ c ∈ cs, c.freshClaim.Holds bytecode ∧ c.carriedClaim.HoldsWithShape bytecode) ∨
      BatchBadFrom S bytecode cs h := by
  have hr := rounds_length_of_acceptsFrom hacc
  obtain ⟨hfin, rfl⟩ := (acceptsFrom_iff hr).mp hacc
  simp only [batchSpongeFrom] at hfin
  unfold BatchBadFrom
  dsimp only
  obtain ⟨hlog, hpow, hval⟩ := hd
  simp only [DeferredClaim.HasBytecodeShape, batchSpongeFrom] at hlog hpow hval
  rw [length_rsRun] at hlog hpow
  set n := h.sumcheckMessages.length
  have hlog' : Nat.log2 bytecode.length = n := by rw [← hpow, Nat.log2_two_pow]
  have hpB : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = n ∧
      c.carriedClaim.bytecodePoint.length = n :=
    fun c hc' ↦ ⟨(hf c hc').trans hlog', (hc c hc').trans hlog'⟩
  rcases gaps_cases (claimB_sub bytecode cs _ (length_sqL _ _)) with hz | hbad | hne
  · exact Or.inl (holds_of_gaps hz (by rw [hlog', hpow]) hc)
  · exact Or.inr (Or.inl hbad)
  · refine Or.inr (Or.inr (rounds_sound rfl ?_ ?_))
    · rw [roundChallenges, hfin, bytecodePoly, hval]
    · rw [bytecode_cubeSum hpow.symm hpB]; exact hne

/-- **The batched deferred claim under `seed` has the bytecode's shape**: the zero point's, or the
sumcheck's `log₂ |bytecode|` challenges. -/
theorem saltedBatched_shape {bytecode : List K} {seed : Digest} {s : NodeStatement}
    {w : NodeWitness} {counts : List ℕ} (hb : SaltedDeferredClaimBatched bytecode seed s w counts) :
    s.deferredClaim.HasBytecodeShape bytecode := by
  unfold SaltedDeferredClaimBatched at hb
  split at hb
  · unfold DeferredClaim.HasZeroPoint at hb
    rw [DeferredClaim.HasBytecodeShape, hb, List.length_replicate]
  · dsimp only at hb
    have hr := rounds_length_of_acceptsFrom hb
    obtain ⟨-, he⟩ := (acceptsFrom_iff hr).mp hb
    rw [DeferredClaim.HasBytecodeShape, he]
    simp only [length_rsRun]
    exact hr

end
end Recursion.Salted
