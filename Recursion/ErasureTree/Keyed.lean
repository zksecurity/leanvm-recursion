/-
  Recursion.ErasureTree.Keyed

  The index of the list under the keyed hash, built once, compiled.
-/

module

public import Recursion.ErasureCost.Backward
public import RecursionStatement.Salted.Hash

/-!
# The index of the list under the keyed hash, compiled

The keyed hash under a seed is Keccak-256 of the seed's `32` bytes, `240` zero bytes and the
message (`keyedInput`): the key and the zeros are two whole blocks of `136` bytes. Their state
(`keyState seed`, two Keccak-f[1600] calls) is computed once, and every digest of a listed input
starts from it (`keyedDigest`), so a digest takes the blocks of the message alone.

`keyedIndexOf iv seed L`: leanVM's preimage index of the listed inputs of the lengths the
inversions read (`readLength`: `64`, `384` or `512` bytes), each with its answer under the seed: the
seed at the IV input `iv`, the keyed digest elsewhere (`keyedEvaluationsOf`). Its lookup at those
lengths is the list's index under the seed's answers, `listIndex (keyedAnswers prog seed) L`
(`keyedIndexOf_lookup`, `Recursion/ErasureTree/KeyedCost.lean`).
-/

namespace Recursion.ErasureTree

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open LeanVM.Extraction LeanVM.Extraction.Fast Recursion.TreeProgram Recursion.Salted

public section

attribute [local instance] lexOrd

/-- **The state after the keyed hash's two key blocks** under `seed`: the key's `32` bytes and
`104` zeros, then `136` zeros, each absorbed by Keccak-f[1600]. -/
@[expose] def keyState (seed : Digest) : KeccakState :=
  keccakF1600 (xorBlock (keccakF1600 (xorBlock (Vector.replicate 25 0)
    (digestBytes seed ++ List.replicate 104 0))) (List.replicate 136 0))

/-- **The keyed digest of `x`** from the key's state `st`: the blocks of `x` absorbed into `st`. -/
@[expose] def keyedDigest (st : KeccakState) (x : Bytes) : Digest :=
  let state := absorbBytes st x
  #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3]

/-- **The lengths the inversions read**: a node's `64` bytes, a leaf's `384` or `512`. -/
@[expose] def readLength (n : ℕ) : Bool := n == 64 || n == 384 || n == 512

/-- **The listed inputs of the lengths the inversions read with their answers under `seed`**: the
seed at the IV input `iv`, the keyed digest from the key's state `st` elsewhere. An input of more
than `512` bytes is passed over after reading `513` of them. -/
@[expose] def keyedEvaluationsOf (iv : Bytes) (seed : Digest) (st : KeccakState) :
    List Bytes → List (Bytes × Digest)
  | [] => []
  | x :: L => if lengthLe 512 x && readLength x.length then
      (x, if x = iv then seed else keyedDigest st x) :: keyedEvaluationsOf iv seed st L
    else keyedEvaluationsOf iv seed st L

/-- **The index of the list under `seed`**, the IV input being `iv`: the preimage index of its
inputs of the lengths the inversions read with their answers. -/
@[expose] def keyedIndexOf (iv : Bytes) (seed : Digest) (L : List Bytes) :
    SortedMap (List UInt64 × ℕ) Hits :=
  preimageIndex (keyedEvaluationsOf iv seed (keyState seed) L)

/-! ## The key's state -/

theorem length_digestBytes' (d : Digest) : (digestBytes d).length = 32 := by
  simp [digestBytes, wordBytes]

/-- A whole block absorbed. -/
theorem absorbBytes_block (st : KeccakState) (blk rest : Bytes) (hb : blk.length = 136) :
    absorbBytes st (blk ++ rest) = absorbBytes (keccakF1600 (xorBlock st blk)) rest := by
  rw [absorbBytes]
  have h : ¬ lengthLe 135 (blk ++ rest) = true := by
    rw [lengthLe_eq, decide_eq_true_eq, List.length_append]; omega
  rw [List.take_left' hb, List.drop_left' hb]
  simp only [h, Bool.false_eq_true, ↓reduceDIte]

/-- **The keyed input absorbed is the message absorbed into the key's state.** -/
theorem absorbBytes_keyedInput (seed : Digest) (x : Bytes) :
    absorbBytes (Vector.replicate 25 0) (keyedInput seed x) = absorbBytes (keyState seed) x := by
  have e1 : keyedInput seed x = (digestBytes seed ++ List.replicate 104 0) ++
      (List.replicate 136 0 ++ x) := by
    rw [keyedInput, show (240 : ℕ) = 104 + 136 from rfl, ← List.replicate_append_replicate]
    simp only [List.append_assoc]
  have l1 : (digestBytes seed ++ List.replicate 104 (0 : UInt8)).length = 136 := by
    rw [List.length_append, length_digestBytes', List.length_replicate]
  rw [e1, absorbBytes_block _ _ _ l1, absorbBytes_block _ _ _ List.length_replicate, keyState]

/-- **The keyed digest from the key's state is the keyed hash.** -/
theorem keyedDigest_eq (seed : Digest) (x : Bytes) :
    keyedDigest (keyState seed) x = keyedHash seed x := by
  rw [keyedHash, ← keccakBytes_eq, keccakBytes, absorbBytes_keyedInput]
  rfl

cost_compile readLengthC := readLength
cost_compile keyStateC := keyState
cost_compile keyedDigestC := keyedDigest
cost_compile keyedEvaluationsOfC measure fun _ _ _ l ↦ l.length := keyedEvaluationsOf
cost_compile keyedIndexOfC := keyedIndexOf

end

end Recursion.ErasureTree
