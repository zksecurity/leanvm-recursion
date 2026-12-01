/-
  Recursion.ErasureTree.Top

  The salted tree extractor's program.
-/

module

public import Recursion.ErasureTree.Setup
public import RecursionStatement.Salted.TreeProgram

/-!
# The salted tree extractor's program

For a salted guest `G` and a node extractor `X`, `treeProgramOf G X` is, from index `0`:

* the entry (`entryBody`): on the input `treeExtractorInput seed nodes prepared`, the setup
  (`setupOf`) on the prepared output, the root's decoding at the root statement's digest that the
  prepared output holds, then the walk from the decoded root (`walkFrom`) of at most `nodes` nodes,
  `nodes` levels down, with a node's decoding a closure of `decodeBody` over the seed, the key's
  state and the index;
* the compiled functions (`treePartsC.costDeps`, indices `3` to `treePartsC.costIdx`);
* at `decodeIdx` a node's decoding (`decodeBody`): on a statement, a node count and a proof, the
  digest under the seed of the statement with the count (`saltedDigestOf`), then the decoding at a
  digest;
* at `decodeAtIdx` the decoding at a digest (`decodeAtBody`): on the seed, a statement digest, the
  index, a statement and a proof, the node extractor on the seed, the digest, the index and the
  proof, and on an execution `t` it returns, `some` of the guest decoder's output on `G`'s program
  (a literal) and `t`;
* from `nodeExtractorIdx` the node extractor's program, shifted there;
* after it the guest's decoder program, shifted there.
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Recursion.Salted

public section

/-- The index of a node's decoding. -/
@[expose] def decodeIdx : ℕ := treePartsC.costIdx + 1

/-- The index of the decoding at a digest. -/
@[expose] def decodeAtIdx : ℕ := decodeIdx + 1

/-- The index of the node extractor's function `0`. -/
@[expose] def nodeExtractorIdx : ℕ := decodeAtIdx + 1

/-- **The entry**: the input's seed, number of nodes and prepared output; the setup on the
prepared output; the decoding at the root statement's digest of the root; the walk from the decoded
root with the decoding's closure over the seed, the key's state and the index; then the pair of the
extracted tree and its opening inputs. -/
@[expose] def entryBody : Term :=
  .case (.position 0) [
    .letIn (.call setupOfC.costIdx [.position 2])
      (.case (.position 0) [
        .letIn
          (.call walkFromC.costIdx [.closure decodeIdx [.position 7, .position 3, .position 4],
            .call decodeAtIdx [.position 7, .position 5, .position 4, .position 0, .position 2],
            .position 8, .position 0, .position 1, .position 2])
          (.constructor 0 [.position 0,
            .call treeProofInputsFromC.costIdx [.position 4, .position 0]])])]

/-- **A node's decoding**, over the seed, the key's state and the index, on a statement, a node
count and a proof: the decoding at `kAt` at the digest under the seed of the statement with the
count. -/
@[expose] def decodeBody (kAt : ℕ) : Term :=
  .call kAt [.position 0,
    .call saltedDigestOfC.costIdx [.position 0, .position 1, .position 3, .position 4],
    .position 2, .position 3, .position 5]

/-- **The decoding at a digest**, on the seed, a statement digest, the index, a statement and a
proof: the node extractor at `kX` on the seed, the digest, the index and the proof, and on an
execution it returns the decoder at `kD` on the guest program `progEnc` and the execution. -/
@[expose] def decodeAtBody (kX kD : ℕ) (progEnc : MachineValue) : Term :=
  .letIn (.call kX [.constructor 0 [.position 0, .position 1, .position 2, .position 4]])
    (.case (.position 0) [.constructor 0 [],
      .constructor 1 [.call kD [.constructor 0 [.literal progEnc, .position 0]]]])

variable (G : SaltedGuest) (X : NodeExtractor)

/-- The index of the guest decoder's function `0`. -/
@[expose] def decoderIdx : ℕ := nodeExtractorIdx + Array.size X.program

/-- The bodies at their indices: the entry, a node's decoding, the decoding at a digest, the
compiled functions. -/
@[expose] def treeBodies : List (ℕ × Term) :=
  (0, entryBody) :: (decodeIdx, decodeBody decodeAtIdx) ::
    (decodeAtIdx, decodeAtBody nodeExtractorIdx (decoderIdx X) (encodeValue G.program)) ::
    treePartsC.costDeps

/-- **The salted tree extractor's program**: the bodies, then the node extractor's program and
the guest decoder's program, each shifted to its place. -/
@[expose] def treeProgramOf : MachineProgram :=
  MachineProgram.ofList (treeBodies G X) ++ X.program.shift nodeExtractorIdx ++
    G.decoder.shift (decoderIdx X)

end

end Recursion.ErasureTree
