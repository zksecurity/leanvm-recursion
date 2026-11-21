/-
  Recursion.NodeExtractor.Arith

  The verifier's arithmetic in forms the cost compiler takes: squares as products, inverses of
  elements of the base field in the base field.
-/

module

public import RecursionStatement.Extractor

/-!
# The verifier's arithmetic, compilable

The cost compiler takes products in `E` and inverses in `K`, not powers or inverses in `E`. Each
definition here is a verifier function with its squares written as products and its inverses of
elements of `K` taken in `K`:

* `invE`: the inverse of an element of `K` in `E`, `ofK` of the inverse of its limb `0`
  (`invE_ofK`);
* `subspaceRootsD`, `inducedWeightD`: `subspaceRoots` and `inducedWeight`, whose roots are
  elements of `K` (`subspaceRoots_ofK`) (`subspaceRootsD_eq`, `inducedWeightD_eq`);
* `ringWeightD`: `ringWeight` (`ringWeightD_eq`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- **The inverse of an element of `K` in `E`**: `ofK` of the inverse of its limb `0`, `0` at
`0`. -/
def invE (v : E) : E := if v = 0 then 0 else ofK (v.limb 0)⁻¹

theorem limb_zero_ofK (a : K) : (ofK a).limb 0 = a := by
  rw [ofK_eq_ofLimbs, limb_ofLimbs]
  rfl

theorem ofK_inv' (a : K) : ofK a⁻¹ = (ofK a)⁻¹ := map_inv₀ (algebraMap K E) a

theorem invE_ofK (a : K) : invE (ofK a) = if ofK a = 0 then 0 else (ofK a)⁻¹ := by
  unfold invE
  split
  · rfl
  · rw [limb_zero_ofK, ofK_inv']

/-- `subspaceRootsAux`, squares as products. -/
def subspaceRootsAuxD : ℕ → E → List E → List E
  | 0, _, _ => []
  | n + 1, last, layer =>
    match layer.map fun value ↦ value * value + last * value with
    | [] => []
    | root :: rest => root :: subspaceRootsAuxD n root rest

/-- `subspaceRoots`, squares as products. -/
def subspaceRootsD (logN : ℕ) : List E :=
  1 :: subspaceRootsAuxD logN 1 ((List.range logN).map fun i ↦ eOfNat (2 ^ (i + 1)))

theorem subspaceRootsAuxD_eq : ∀ (n : ℕ) (last : E) (layer : List E),
    subspaceRootsAuxD n last layer = subspaceRootsAux n last layer
  | 0, _, _ => rfl
  | n + 1, last, layer => by
    simp only [subspaceRootsAuxD, subspaceRootsAux, sq]
    cases layer.map fun value ↦ value * value + last * value with
    | nil => rfl
    | cons root rest => simp only [subspaceRootsAuxD_eq n root rest]

theorem subspaceRootsD_eq (logN : ℕ) : subspaceRootsD logN = subspaceRoots logN := by
  rw [subspaceRootsD, subspaceRoots, subspaceRootsAuxD_eq]

theorem ofK_one'' : ofK 1 = 1 := map_one (algebraMap K E)

theorem mem_range_ofK_aux : ∀ (n : ℕ) (last : E) (layer : List E),
    (∃ a, last = ofK a) → (∀ v ∈ layer, ∃ a, v = ofK a) →
    ∀ v ∈ subspaceRootsAux n last layer, ∃ a, v = ofK a
  | 0, _, _, _, _ => by simp [subspaceRootsAux]
  | n + 1, last, layer, ⟨b, hb⟩, hl => by
    have hm : ∀ v ∈ layer.map (fun value ↦ value ^ 2 + last * value), ∃ a, v = ofK a := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      obtain ⟨a, rfl⟩ := hl w hw
      exact ⟨a ^ 2 + b * a, by
        rw [hb, ofK_add, ofK_mul, show ofK (a ^ 2) = ofK a ^ 2 from map_pow (algebraMap K E) a 2]⟩
    unfold subspaceRootsAux
    revert hm
    cases layer.map fun value ↦ value ^ 2 + last * value with
    | nil => simp
    | cons root rest =>
      intro hm v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hm v List.mem_cons_self
      · exact mem_range_ofK_aux n root rest (hm root List.mem_cons_self)
          (fun w hw ↦ hm w (List.mem_cons_of_mem _ hw)) v hv

/-- **The subspace roots are elements of `K`.** -/
theorem subspaceRoots_ofK (logN : ℕ) : ∀ v ∈ subspaceRoots logN, ∃ a, v = ofK a := by
  intro v hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact ⟨1, ofK_one''.symm⟩
  · refine mem_range_ofK_aux logN 1 _ ⟨1, ofK_one''.symm⟩ ?_ v hv
    intro w hw
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨_, rfl⟩

/-- One coordinate of a query's product in `inducedWeight`: the running product and the running
subspace polynomial value. -/
def inducedStep (roots inverses : List E) (acc : E × E) (cc : E × ℕ) : E × E :=
  match acc, cc with
  | (a, b), (challenge, coordinate) =>
    let inv := inverses.getD coordinate 0
    let root := roots.getD coordinate 0
    let t1 := b * inv
    let t2 := 1 + t1
    let t3 := challenge * t2
    let t4 := 1 + t3
    (a * t4, b * b + root * b)

/-- A query's weighted product in `inducedWeight`. -/
def inducedProduct (roots inverses point : List E) (weight : E) (query : ℕ) : E :=
  (point.zipIdx.foldl (inducedStep roots inverses) (weight, eOfNat query)).1

/-- The sum over the queries in `inducedWeight`. -/
def inducedSum (roots inverses point : List E) (total : E) (wq : E × ℕ) : E :=
  match wq with
  | (weight, query) =>
    let product := inducedProduct roots inverses point weight query
    total + product

/-- **`inducedWeight`**, squares as products, the roots' inverses in `K`. -/
def inducedWeightD (messageLog : ℕ) (queries : List ℕ) (queryWeights point : List E) : E :=
  let roots := subspaceRootsD messageLog
  (List.zip queryWeights queries).foldl (inducedSum roots (roots.map invE) point) 0

theorem inducedWeightD_eq (messageLog : ℕ) (queries : List ℕ) (queryWeights point : List E) :
    inducedWeightD messageLog queries queryWeights point =
      inducedWeight messageLog queries queryWeights point := by
  have hinv : (subspaceRootsD messageLog).map invE =
      (subspaceRoots messageLog).map fun value ↦ if value = 0 then 0 else value⁻¹ := by
    rw [subspaceRootsD_eq]
    refine List.map_congr_left fun v hv ↦ ?_
    obtain ⟨a, rfl⟩ := subspaceRoots_ofK messageLog v hv
    exact invE_ofK a
  unfold inducedWeightD inducedSum inducedProduct inducedStep inducedWeight
  simp only [hinv]
  simp only [subspaceRootsD_eq, sq]

/-- **`ringWeight`**, squares as products. -/
def ringWeightD (r rPrime coefficients : List E) : E :=
  (coefficients.foldl (fun (acc : E × List E) c ↦
    let product := (List.zip acc.2 rPrime).foldl
      (fun product (value, challenge) ↦ product * (1 + value + challenge)) c
    (acc.1 + product, acc.2.map fun v ↦ v * v)) (0, r)).1

theorem ringWeightD_eq (r rPrime coefficients : List E) :
    ringWeightD r rPrime coefficients = ringWeight r rPrime coefficients := by
  unfold ringWeightD ringWeight
  simp only [sq]

end
end Recursion.NodeExtractor
