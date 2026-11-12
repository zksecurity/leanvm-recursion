/-
  Recursion.Rom.Batching

  The batching against two random oracles, for a list of batching proofs: leanVM's `batch_rom` at
  one budget over all of them.
-/

module

public import Recursion.Rom.List
public import LeanVM.Guest.Batch.Rom

/-!
# The batching against two random oracles, for a list

leanVM's `Guest.Batch.batch_rom` bounds, for one proof, the probability that the batching program
(`boundedBatchingProgram M bytecode`, from its seeding `batchSeedOf`) accepts while the proof's
stream begins with fewer than `M` children of the bytecode's shapes one of whose claims is false
(`SomeChildClaimFalse`): `romSound` at its certificate `batchCert`, whose doom is a nonzero gap,
escaped by bad lambdas or a bad round at most `2 max(M, 1) / |E|` per group (`batchε`).
`batching_rom` is the same for a list of proofs, the first `N` verified, through `romSound_list`:
`(QA + N · QB) · (batchε M + failBound batchSeeds (QA + N · QB))`, `QB` the program's query bound.
-/

namespace Recursion.Rom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Guest.Batch
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-- **The batching for a list of proofs, against two random oracles.** -/
theorem batching_rom {M : ℕ} {bytecode : List K}
    (hb : bytecode.length = 2 ^ Nat.log2 bytecode.length) (hM : M ≤ 2 ^ 64 - 1)
    (A : OracleComp KeccakCalls (List (Unit × Proof))) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (N : ℕ) :
    Pr{let w ← logExperiment A (fun zs ↦ verifyAll batchSeeds (boundedBatchingProgram M bytecode)
        (zs.take N))}[
      ∃ z ∈ w.1.1.take N, AcceptedWith batchSeeds (boundedBatchingProgram M bytecode)
        (fun z _ ↦ SomeChildClaimFalse bytecode M z.2) z w.2] ≤
      (QA + N * batchingQueryBound bytecode M : ℕ) *
        (batchε M + failBound batchSeeds (QA + N * batchingQueryBound bytecode M)) :=
  romSound_list (boundedBatchingProgram M bytecode) (batchCert hb hM) batchSeeds
    (fun _ ↦ rootOk_batch M bytecode) (batchε M) (batchCert_bound hb hM) A QA hA
    (batchingQueryBound bytecode M) (isTotalQueryBound_batchFam M bytecode) N _
    fun _ _ _ hv hf ↦ doomed_of_falseChildren hb hM hv hf

end
end Recursion.Rom
