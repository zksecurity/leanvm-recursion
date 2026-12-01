/-
  Recursion.NodeExtractor.ProofIndexC

  Per-proof opening-input index and two-index lookup / backward pass, compiled strictly after
  `FrontC`.
-/

module

public import Recursion.NodeExtractor.FrontC
public import Recursion.ErasureTree.ProofInputsDef

/-!
# Per-proof opening index and two-index lookup, compiled

* `proofPairsFrom`, `proofIndex`: collect a proof's opening `(input, keyedDigest st input)` pairs
  and build a one-level sorted map of them.
* `preimageInTwo`: look up `(d, len)` in both the list index and the per-proof index, merging their
  hits (putting the per-proof index first so byte comparison bounds depend only on its `≤ 512`-byte
  entries).
* `markedLeavesTwo`, `leavesOfRootsTwo`, `backwardTopTwo`: marked Merkle inversion and backward pass
  through two indices.

All `cost_compile` declarations live strictly after `FrontC`, so none of the compiled indices in
`MovesC` through `FrontC` are affected.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Extraction.Fast
open Recursion.TreeProgram Recursion.ErasureCost Recursion.ErasureTree Recursion.Salted

public section

attribute [local instance] lexOrd

/-! ## Node-side shape check (separate constants to keep `cost_compile` chains disjoint) -/

/-- Whether a single opening fits the accepted shape. -/
@[expose] def openingOkFastN (o : Opening) : Bool :=
  lengthLe 64 o.leaf && lengthLe 32 o.path && decide (o.leafIndex < 1 <<< 32)

/-- Whether all openings in a phase fit the accepted shape. -/
@[expose] def openingsOkFastN : List Opening → Bool
  | [] => true
  | o :: os => openingOkFastN o && openingsOkFastN os

/-- Whether a phase has at most `256` shaped openings. -/
@[expose] def phaseOkFastN (ph : List Opening) : Bool :=
  lengthLe 256 ph && openingsOkFastN ph

/-- Whether all phases fit the accepted shape. -/
@[expose] def phasesOkFastN : List (List Opening) → Bool
  | [] => true
  | ph :: phs => phaseOkFastN ph && phasesOkFastN phs

/-- Whether a proof has at most `8` shaped opening phases. -/
@[expose] def openingShapedFastN (π : Proof) : Bool :=
  lengthLe 8 π.openings && phasesOkFastN π.openings

theorem openingShapedFastN_eq (π : Proof) : openingShapedFastN π = openingShaped π := by
  have h1 : ∀ o, openingOkFastN o = openingOkFast o := fun _ ↦ rfl
  have h2 : ∀ os, openingsOkFastN os = openingsOkFast os := by
    intro os; induction os with
    | nil => rfl
    | cons o os ih => simp only [openingsOkFastN, openingsOkFast, h1, ih]
  have h3 : ∀ ph, phaseOkFastN ph = phaseOkFast ph := fun ph ↦ by
    simp only [phaseOkFastN, phaseOkFast, h2]
  have h4 : ∀ phs, phasesOkFastN phs = phasesOkFast phs := by
    intro phs; induction phs with
    | nil => rfl
    | cons ph phs ih => simp only [phasesOkFastN, phasesOkFast, h3, ih]
  rw [← openingShapedFast_eq]
  simp only [openingShapedFastN, openingShapedFast, h4]

/-! ## Per-proof `(input, digest)` pairs and index -/

/-- Merkle climb `(input, digest)` pairs accumulated onto `acc`. -/
@[expose] def climbPairsAcc (st : KeccakState) (node : Digest) (q : ℕ) :
    List Digest → List (Bytes × Digest) → List (Bytes × Digest)
  | [], acc => acc
  | s :: ss, acc =>
    let inp := if q % 2 = 0 then digestBytes node ++ digestBytes s
      else digestBytes s ++ digestBytes node
    let d := keyedDigest st inp
    (inp, d) :: climbPairsAcc st d (q / 2) ss acc

/-- Single opening's `(input, digest)` pairs accumulated onto `acc`. -/
@[expose] def openingPairsAcc (st : KeccakState) (o : Opening)
    (acc : List (Bytes × Digest)) : List (Bytes × Digest) :=
  let leafBytes := o.leaf.flatMap K.toBytes
  let d := keyedDigest st leafBytes
  (leafBytes, d) :: climbPairsAcc st d o.leafIndex o.path acc

/-- Phase's `(input, digest)` pairs accumulated onto `acc`. -/
@[expose] def phasePairsAcc (st : KeccakState) :
    List Opening → List (Bytes × Digest) → List (Bytes × Digest)
  | [], acc => acc
  | o :: os, acc => openingPairsAcc st o (phasePairsAcc st os acc)

/-- All phases' `(input, digest)` pairs accumulated onto `acc`. -/
@[expose] def phasesPairsAcc (st : KeccakState) :
    List (List Opening) → List (Bytes × Digest) → List (Bytes × Digest)
  | [], acc => acc
  | ph :: phs, acc => phasePairsAcc st ph (phasesPairsAcc st phs acc)

/-- Proof's `(input, digest)` pairs from `st = keyState seed`. -/
@[expose] def proofPairsFrom (st : KeccakState) (π : Proof) : List (Bytes × Digest) :=
  if openingShapedFastN π then phasesPairsAcc st π.openings [] else []

/-- **Per-proof index**: one-level sorted map of a proof's opening `(input, digest)` pairs. -/
@[expose] def proofIndex (st : KeccakState) (π : Proof) : SortedMap (List UInt64 × ℕ) Hits :=
  buildIndex (proofPairsFrom st π)

theorem climbPairsAcc_eq (st : KeccakState) :
    ∀ (node : Digest) (q : ℕ) (path : List Digest) (acc : List (Bytes × Digest)),
      climbPairsAcc st node q path acc =
        (climbInputsAcc st node q path []).map (fun x ↦ (x, keyedDigest st x)) ++ acc
  | _, _, [], _ => rfl
  | node, q, s :: ss, acc => by
    simp only [climbPairsAcc, climbInputsAcc, List.map_cons, List.cons_append,
      climbPairsAcc_eq st _ (q / 2) ss acc]

theorem openingPairsAcc_eq (st : KeccakState) (o : Opening) (acc : List (Bytes × Digest)) :
    openingPairsAcc st o acc =
      (openingInputsAcc st o []).map (fun x ↦ (x, keyedDigest st x)) ++ acc := by
  simp only [openingPairsAcc, openingInputsAcc, List.map_cons, List.cons_append, climbPairsAcc_eq]

theorem phasePairsAcc_eq (st : KeccakState) : ∀ (os : List Opening) (acc : List (Bytes × Digest)),
    phasePairsAcc st os acc =
      (phaseInputsAcc st os []).map (fun x ↦ (x, keyedDigest st x)) ++ acc
  | [], _ => rfl
  | o :: os, acc => by
    have h1 : phaseInputsAcc st (o :: os) [] =
        openingInputsAcc st o [] ++ phaseInputsAcc st os [] :=
      openingInputsAcc_append st o _
    rw [phasePairsAcc, openingPairsAcc_eq, phasePairsAcc_eq st os acc, h1, List.map_append,
      List.append_assoc]

theorem phasesPairsAcc_eq (st : KeccakState) :
    ∀ (phs : List (List Opening)) (acc : List (Bytes × Digest)),
      phasesPairsAcc st phs acc =
        (phasesInputsAcc st phs []).map (fun x ↦ (x, keyedDigest st x)) ++ acc
  | [], _ => rfl
  | ph :: phs, acc => by
    have h1 : phasesInputsAcc st (ph :: phs) [] =
        phaseInputsAcc st ph [] ++ phasesInputsAcc st phs [] := by
      simp only [phasesInputsAcc]
      induction ph with
      | nil => rfl
      | cons o os ih =>
        simp only [phaseInputsAcc]
        rw [ih, openingInputsAcc_append st o (phaseInputsAcc st os [] ++ phasesInputsAcc st phs []),
          openingInputsAcc_append st o (phaseInputsAcc st os []), List.append_assoc]
    rw [phasesPairsAcc, phasePairsAcc_eq, phasesPairsAcc_eq st phs acc, h1, List.map_append,
      List.append_assoc]

theorem proofPairsFrom_eq_map (seed : Digest) (π : Proof) :
    proofPairsFrom (keyState seed) π =
      (proofInputs seed π).map fun x ↦ (x, keyedHash seed x) := by
  simp only [proofPairsFrom, proofInputs, openingShapedFastN_eq]
  split
  · rw [phasesPairsAcc_eq, phasesInputsAcc_eq, List.append_nil, List.append_nil]
    exact List.map_congr_left fun x _ ↦ by rw [keyedDigest_eq]
  · rfl

/-! ## Two-index lookup and backward pass -/

/-- **Preimage lookup merging two indices**: `idx₂` (the per-proof index) comes first in
`Hits.merge` so any byte comparison traverses `idx₂`'s `≤ 512`-byte entry. -/
@[expose] def preimageInTwo (idx₁ idx₂ : SortedMap (List UInt64 × ℕ) Hits) (d : Digest)
    (len : ℕ) : Option Bytes :=
  let key := (d.toList, len)
  match (idx₂.getD key .none).merge (idx₁.getD key .none) with
  | .one x => some x
  | _ => none

/-- **Marked Merkle inversion through two indices.** -/
@[expose] def markedLeavesTwo (idx₁ idx₂ : SortedMap (List UInt64 × ℕ) Hits) (w h : ℕ)
    (d : Digest) : Array (List K) :=
  markedLeaves (preimageInTwo idx₁ idx₂) w h d

/-- **Committed words' inversions through two indices.** -/
@[expose] def leavesOfRootsTwo (idx₁ idx₂ : SortedMap (List UInt64 × ℕ) Hits)
    (roots : List (Digest × ℕ × ℕ)) : List (ℕ × ℕ × Array (List K)) :=
  roots.map fun r ↦ (r.2.1, r.2.2, markedLeavesTwo idx₁ idx₂ r.2.2 r.2.1 r.1)

/-- **The backward pass from the roots through two indices.** -/
@[expose] def backwardTopTwo (μ : ℕ) (idx₁ idx₂ : SortedMap (List UInt64 × ℕ) Hits)
    (roots : List (Digest × ℕ × ℕ)) (levels : List Whir.Level) (lfs : List (List E))
    (res : List E) : Option (Array (Array E)) :=
  backwardM μ 0 0 levels lfs (leavesOfRootsTwo idx₁ idx₂ roots) res

/-! ## Compiled -/

cost_compile openingOkFastNC := openingOkFastN
cost_compile openingsOkFastNC measure fun os ↦ os.length := openingsOkFastN
cost_compile phaseOkFastNC := phaseOkFastN
cost_compile phasesOkFastNC measure fun phs ↦ phs.length := phasesOkFastN
cost_compile openingShapedFastNC := openingShapedFastN

cost_compile climbPairsAccC measure fun _ _ _ path _ ↦ path.length := climbPairsAcc
cost_compile openingPairsAccC := openingPairsAcc
cost_compile phasePairsAccC measure fun _ os _ ↦ os.length := phasePairsAcc
cost_compile phasesPairsAccC measure fun _ phs _ ↦ phs.length := phasesPairsAcc
cost_compile proofPairsFromC := proofPairsFrom
cost_compile proofIndexC := proofIndex

cost_compile preimageInTwoC := preimageInTwo
cost_compile markedLeavesTwoC := markedLeavesTwo
cost_compile leavesOfRootsTwoC := leavesOfRootsTwo
cost_compile backwardTopTwoC := backwardTopTwo

end
end Recursion.NodeExtractor
