/-
  Recursion.ErasureCost.Backward

  The extractor's backward pass, without the verifier, compiled.
-/

module

public import Recursion.ErasureCost.Index

/-!
# The backward pass, compiled

The backward pass of the erasure-decoding extractor (`backward`, `RecursionStatement/Extractor.lean`)
written for the machine, on the levels of the opening, their fold challenges and the residual, with
each committed word given by the leaves its root commits to (`markedLeavesIn` through the index).
At a level with `κ` message variables, the rate exponent `R` and `ℓ` lane bits, `n = 2^(κ+R)`:

* the lanes of every column, once (`laneTable`: `lanesOf` of the column's leaf, as an array);
* the encoding of the message on the `n` columns, limb by limb by leanVM's `novelFwd`;
* the agreeing columns (`agreeingM`): the listed columns at which the fold of the lanes with the
  level's challenges (`foldLanesM`, each fold `a + c·(a + b)`, which is `(1 − c)·a + c·b` in
  characteristic two) is the encoding;
* the lanes decoded from the first `2^κ` of them (`levelDecodeM`);
* the message of the level before, the lanes joined (`joinM`).

`backwardM` runs the levels from the last to the first; `backwardTop` inverts the committed words
through the index first. Their equality with the extractor's functions is
`Recursion/ErasureCost/BackwardEq.lean`.
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound

public section

attribute [local instance] lexOrd

/-- **One fold of the lanes** with the challenge `c`: lane `j` is `a_{2j} + c·(a_{2j} + a_{2j+1})`,
`0` past the array. -/
@[expose] def halveLanes (c : E) (a : Array E) : Array E :=
  Array.ofFn fun j : Fin ((a.size + 1) / 2) ↦
    let x := a.getD (2 * j.val) 0
    let d := x + a.getD (2 * j.val + 1) 0
    let p := c * d
    x + p

/-- **The folds of a column's lanes** with a level's challenges, first challenge first. -/
@[expose] def foldLanesM (lf : List E) (a : Array E) : E :=
  (lf.foldl (fun a c ↦ halveLanes c a) a).getD 0 0

/-- **The lanes of the `n` columns** of a committed word of height `h` with the leaves `lv`. -/
@[expose] def laneTable (i h n : ℕ) (lv : Array (List K)) : Array (Array E) :=
  Array.ofFn fun v : Fin n ↦ (lanesOf i (lv.getD (v.val % 2 ^ h) [])).toArray

/-- **The agreeing columns** of a level: the columns `v < 2^(κ+R)` whose leaf has the
commitment's width and at which the fold of the lanes is the encoding of the message `G`. -/
@[expose] def agreeingM (κ R : ℕ) (c : ℕ × ℕ × Array (List K)) (lanes : Array (Array E))
    (lf : List E) (G : Array E) : List ℕ :=
  let e0 := novelFwd κ R (G.map (·.limb 0))
  let e1 := novelFwd κ R (G.map (·.limb 1))
  let e2 := novelFwd κ R (G.map (·.limb 2))
  let H := 2 ^ c.1
  (List.range (2 ^ (κ + R))).filterMap fun v ↦
    if (c.2.2.getD (v % H) []).length = c.2.1 then
      let f := foldLanesM lf (lanes.getD v #[])
      if f = E.ofLimbs (e0.getD v 0) (e1.getD v 0) (e2.getD v 0) then some v else none
    else none

/-- **A level's lanes**: the agreeing columns, and if there are at least `2^κ` of them, the `2^ℓ`
lanes decoded from the first `2^κ`. -/
@[expose] def levelM (i κ R ℓ : ℕ) (c : ℕ × ℕ × Array (List K)) (lf : List E) (G : Array E) :
    Option (Array (Array E)) :=
  let lanes := laneTable i c.1 (2 ^ (κ + R)) c.2.2
  let S := agreeingM κ R c lanes lf G
  if 2 ^ κ ≤ S.length then
    some (levelDecodeM κ R ℓ (S.take (2 ^ κ)) fun u v ↦ (lanes.getD v #[]).getD u 0)
  else none

/-- **The lanes joined into a message of `2^κ` coefficients**, the `ℓ` lane bits low. -/
@[expose] def joinM (κ ℓ : ℕ) (LA : Array (Array E)) : Array E :=
  Array.ofFn fun p : Fin (2 ^ κ) ↦ (LA.getD (p.val % 2 ^ ℓ) #[]).getD (p.val / 2 ^ ℓ) 0

/-- **The backward pass** from level `i`, after `pre` fold variables, with the commitments `cs`
from level `i` on (height, width, leaves) and the residual `res`. -/
@[expose] def backwardM (μ : ℕ) : ℕ → ℕ → List Whir.Level → List (List E) →
    List (ℕ × ℕ × Array (List K)) → List E → Option (Array (Array E))
  | i, pre, [level], [lf], cs, res =>
    levelM i (μ - (pre + level.fold)) level.logInvRate level.fold (cs.headD (0, 0, #[])) lf
      res.toArray
  | i, pre, level :: next :: rest, lf :: lfs, cs, res =>
    (backwardM μ (i + 1) (pre + level.fold) (next :: rest) lfs cs.tail res).bind fun LA ↦
      levelM i (μ - (pre + level.fold)) level.logInvRate level.fold (cs.headD (0, 0, #[])) lf
        (joinM (μ - (pre + level.fold)) next.fold LA)
  | _, _, _, _, _, _ => none

/-- **The committed words' leaves** under their roots `(root, height, width)`, through the index. -/
@[expose] def leavesOfRoots (idx : SortedMap (List UInt64 × ℕ) Hits)
    (roots : List (Digest × ℕ × ℕ)) : List (ℕ × ℕ × Array (List K)) :=
  roots.map fun r ↦ (r.2.1, r.2.2, markedLeavesIn idx r.2.2 r.2.1 r.1)

/-- **The backward pass from the roots**: the committed words inverted through the index, then the
levels from the last to the first. -/
@[expose] def backwardTop (μ : ℕ) (idx : SortedMap (List UInt64 × ℕ) Hits)
    (roots : List (Digest × ℕ × ℕ)) (levels : List Whir.Level) (lfs : List (List E))
    (res : List E) : Option (Array (Array E)) :=
  backwardM μ 0 0 levels lfs (leavesOfRoots idx roots) res

cost_compile extRowC measure fun l ↦ l.length := LeanVM.Protocol.Verifier.extRow
cost_compile lanesOfC := lanesOf
cost_compile halveLanesC := halveLanes
cost_compile foldLanesMC := foldLanesM
cost_compile laneTableC := laneTable
cost_compile agreeingMC := agreeingM
cost_compile levelMC := levelM
cost_compile joinMC := joinM
cost_compile backwardMC measure fun _ _ _ levels _ _ _ ↦ levels.length := backwardM
cost_compile leavesOfRootsC := leavesOfRoots
cost_compile backwardTopC := backwardTop

end

end Recursion.ErasureCost
