/-
  Recursion.Prepare.Correct

  At Keccak-f[1600] the preparation computes the prepared root.
-/

module

public import Recursion.Prepare.Runs
public import Recursion.ErasureTree.Extracts

/-!
# The preparation computes the prepared root

**`preparedWith_keccakF`**: at Keccak-f[1600], the preparation's value on a raw output is the
prepared root (`preparedRoot`) of the root output it parses as: the key's state is the keyed
hash's (`keyState_eq_sponge`), and the root statement's digest is Keccak-256 of its preimage under
the seed, whose claim lists' digests are the accumulator's two entries, their keyed digests
(`keyedDigest_eq_sponge`).
-/

namespace Recursion.Prepare

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open Recursion.TreeProgram Recursion.ErasureTree Recursion.Salted

public section

theorem hashAcc_eq (f : KeccakState → KeccakState) (st : KeccakState) :
    ∀ (xs : List Bytes) (acc : List (Bytes × Digest)),
      hashAcc f st xs acc =
        (xs.map fun x ↦ (x, stateDigest (spongeWith f st (toBlocks x)))).reverse ++ acc
  | [], acc => rfl
  | x :: xs, acc => by
    rw [hashAcc, hashAcc_eq f st xs]
    simp

/-- **At Keccak-f[1600] the preparation's value is the prepared root** of the root output the raw
output parses as. -/
theorem preparedWith_keccakF (seed : Digest) (r : RawOutput) (o : RootOutput)
    (hs : normStatement r.statement = o.statement) (hp : normProof r.proof = o.proof) :
    preparedWith keccakF1600 seed r = preparedRoot seed o := by
  have hn : normOf r = (o.statement, o.proof) := by
    rw [normOf, hs, hp]
  have hst : spongeWith keccakF1600 (Vector.replicate 25 0) (keyBlocks seed) = keyState seed :=
    (keyState_eq_sponge seed).symm
  have hg : ∀ x, stateDigest (spongeWith keccakF1600 (keyState seed) (toBlocks x)) =
      keyedHash seed x := fun x ↦ by
    rw [← keyedDigest_eq_sponge, keyedDigest_eq]
  unfold preparedWith
  simp only [hn, hst]
  rw [hashAcc_eq, jobsOf, claimJobs]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_nil, List.cons_append, hg]
  simp only [preparedOf, preparedRoot, keyStateUnder_eq]
  congr 1
  rw [rootBlocksOf, rootBlocks, ← keccakBytes_eq_sponge, ← saltedDigestOf_eq, saltedDigestOf,
    saltedStatementBytes]
  simp only [headDigest, List.tail_cons, keyedDigest_eq]

end

end Recursion.Prepare
