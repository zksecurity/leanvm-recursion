/-
  Recursion.Seg.BusAlgebra

  leanVM's facts about a candidate's leaves, riders and forms in the bus phase, for the columns
  read by a column reader.
-/

module

public import RecursionStatement.Doom.Segments

/-!
# The bus phase's algebra on a column reader

leanVM proves, of the leaves, riders and forms of the bus phase (`LeanVM.Protocol.Bus`), facts
that read the stack only through `M3Instance.column`. These are the same facts with the columns
read by a column reader `col` (`RecursionStatement/Doom/Segments`), the proofs leanVM's:

* the products of the sides (`prod_sideLeaves_eq`, `prod_pushLeaves`, `prod_pullLeaves`), the
  padding tuples (`padTuple_ne_zero`, `length_side`) and the count side (`countsNonzero_of_prod`);
* the riders (`virtualTable_zero_iff`);
* the leaves at a point (`leaf_decomposition`) and the forms owing the leaf claims
  (`sum_forms_eq_total_iff`).
-/

namespace Recursion.Seg

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Bus
open CompPoly CPoly CMlPolynomialEval

@[expose] public section

variable {I : M3Instance} (col : (c : I.ColumnId) → Column (I.κ c))

/-! ## The leaves at a point -/

/-- `Bus.coordEval`: the extension at a point of a boundary coordinate. -/
def coordEval {κ : ℕ} : Coord I.toShape κ → Vector E κ → E
  | .const c, _ => ofK c
  | .known c, z => eval₂Mle c.values (algebraMap K E) z
  | .committed c h, z => eval₂Mle (col c).values (algebraMap K E) (Vector.cast h.symm z)

/-- `Bus.Source.leafEval`: the extension of a block's leaves at a point. -/
def leafEval (α : Fin 4 → E) (β : E) : (src : Source I) → Vector E src.κ → E
  | .boundary b, z =>
    let w := fingerprintWeights α
    β - ∑ i : Fin 16, w[i.val] * coordEval col b.coords[i] z
  | .flush j f, z =>
    let w := fingerprintWeights α
    β - ∑ i : Fin 16, w[i.val] * evalMle (virtualTable I col j (flushPolys j f)[i]) z +
      (Source.flush j f).padTerm α β z
  | .count j c, z => eval₂Mle (col ⟨j, c⟩).values (algebraMap K E) z +
    (Source.count j c).padTerm α β z

theorem evalMle_add_padInd {m : ℕ} (a : Fin (2 ^ m) → E) (n : ℕ) (c : E) (z : Vector E m) :
    evalMle (Vector.ofFn fun x ↦ a x + (if n ≤ x.val then (1 : E) else 0) * c) z =
      evalMle (Vector.ofFn a) z + c * padWeight n z := by
  simp only [padWeight, evalMle_eq_sum, Fin.getElem_fin, Vector.getElem_ofFn, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ by ring)

theorem evalMle_affine {n : ℕ} (β : E) (w : Fin 16 → E) (g : Fin 16 → Fin (2 ^ n) → E)
    (z : Vector E n) :
    evalMle (Vector.ofFn fun x ↦ β - ∑ i, w i * g i x) z =
      β - ∑ i, w i * evalMle (Vector.ofFn (g i)) z := by
  simp only [evalMle_eq_sum, Fin.getElem_fin, Vector.getElem_ofFn, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun x i ↦ w i * (g i x * (lagrangeBasis z)[x.val]))]
  congr 1
  rw [← Finset.mul_sum]
  have h1 := sumCube_lagrangeBasis z
  simp only [sumCube, Fin.getElem_fin] at h1
  rw [h1, mul_one]

theorem evalMle_coordCell {κ : ℕ} (co : Coord I.toShape κ) (z : Vector E κ) :
    evalMle (Vector.ofFn fun x ↦ ofK (coordCell I col co x)) z = coordEval col co z := by
  cases co with
  | const c =>
    rw [show (Vector.ofFn fun x : Fin (2 ^ κ) ↦ ofK (coordCell I col (.const c) x)) =
      Vector.replicate (2 ^ κ) (ofK c) from Vector.ext fun i hi ↦ by simp [coordCell]]
    exact evalMle_replicate _ z
  | known c =>
    refine congrArg (evalMle · z) (Vector.ext fun i hi ↦ ?_)
    simp [coordCell, CMlPolynomialEval.map, Extension.Ext.algebraMap_eq_ofBase,
      Vector.get_eq_getElem]
  | committed c h =>
    have ht : (Vector.ofFn fun x ↦ ofK (coordCell I col (.committed c h) x)) =
        Vector.cast (congrArg (2 ^ ·) h)
          (CMlPolynomialEval.map (algebraMap K E) (col c).values) :=
      Vector.ext fun i hi ↦ by
        simp [coordCell, CMlPolynomialEval.map, Extension.Ext.algebraMap_eq_ofBase,
          Vector.get_eq_getElem]
    rw [ht, coordEval, eval₂Mle, ← evalMle_cast h _ (Vector.cast h.symm z), Vector.cast_cast,
      Vector.cast_rfl]

theorem evalMle_leaf_boundary (α : Fin 4 → E) (β : E) (b : BoundaryBlock I.toShape)
    (z : Vector E b.κ) :
    evalMle (n := b.κ) (Vector.ofFn (sourceLeaf I col α β (.boundary b))) z =
      β - ∑ i : Fin 16, (fingerprintWeights α)[i.val] * coordEval col b.coords[i] z := by
  show evalMle (Vector.ofFn fun x : Fin (2 ^ b.κ) ↦
    β - fingerprint α (b.coords.map fun co ↦ coordCell I col co x)) z = _
  have ht : (Vector.ofFn fun x : Fin (2 ^ b.κ) ↦
      β - fingerprint α (b.coords.map fun co ↦ coordCell I col co x)) =
      Vector.ofFn fun x ↦
        β - ∑ i : Fin 16, (fingerprintWeights α)[i.val] * ofK (coordCell I col b.coords[i] x) :=
    congrArg Vector.ofFn (funext fun x ↦ congrArg (β - ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.getElem_fin, Vector.getElem_map]; rfl))
  rw [ht, evalMle_affine]
  exact congrArg (β - ·) (Finset.sum_congr rfl fun i _ ↦ by rw [evalMle_coordCell])

theorem evalMle_leaf_flush (α : Fin 4 → E) (β : E) (j : Fin I.ntab)
    (f : Fin (I.flushes j).length) (z : Vector E (I.τ j)) :
    evalMle (n := I.τ j) (Vector.ofFn (sourceLeaf I col α β (.flush j f))) z =
      β - ∑ i : Fin 16,
        (fingerprintWeights α)[i.val] * evalMle (virtualTable I col j (flushPolys j f)[i]) z +
        (Source.flush j f).padTerm α β z := by
  show evalMle (Vector.ofFn fun x : Fin (2 ^ I.τ j) ↦
    β - fingerprint α ((flushPolys j f).map fun P ↦ P.eval (row I col j x)) +
      (if I.rows j ≤ x.val then (1 : E) else 0) * (1 - (β - fingerprint α (padTuple j f)))) z = _
  refine (evalMle_add_padInd _ _ _ z).trans (congrArg (· + _) ?_)
  have ht : (Vector.ofFn fun x : Fin (2 ^ I.τ j) ↦
      β - fingerprint α ((flushPolys j f).map fun P ↦ P.eval (row I col j x))) =
      Vector.ofFn fun x ↦ β - ∑ i : Fin 16,
        (fingerprintWeights α)[i.val] * ofK ((flushPolys j f)[i].eval (row I col j x)) :=
    congrArg Vector.ofFn (funext fun x ↦ congrArg (β - ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.getElem_fin, Vector.getElem_map]; rfl))
  rw [ht, evalMle_affine]
  rfl

theorem evalMle_leaf_count (α : Fin 4 → E) (β : E) (j : Fin I.ntab) (c : Fin (I.width j))
    (z : Vector E (I.τ j)) :
    evalMle (n := I.τ j) (Vector.ofFn (sourceLeaf I col α β (.count j c))) z =
      eval₂Mle (col ⟨j, c⟩).values (algebraMap K E) z + (Source.count j c).padTerm α β z := by
  show evalMle (Vector.ofFn fun x : Fin (2 ^ I.τ j) ↦
    ofK ((col ⟨j, c⟩).values.get x) +
      (if I.rows j ≤ x.val then (1 : E) else 0) * (1 - ofK (I.padRow j c))) z = _
  refine (evalMle_add_padInd _ _ _ z).trans (congrArg (· + _) ?_)
  refine congrArg (evalMle · z) (Vector.ext fun i hi ↦ ?_)
  simp [CMlPolynomialEval.map, Extension.Ext.algebraMap_eq_ofBase, Vector.get_eq_getElem]

/-- A block's leaves have the extension `leafEval`. -/
theorem evalMle_leaf (α : Fin 4 → E) (β : E) (src : Source I) (z : Vector E src.κ) :
    evalMle (Vector.ofFn (sourceLeaf I col α β src)) z = leafEval col α β src z := by
  cases src with
  | boundary b => exact evalMle_leaf_boundary col α β b z
  | flush j f => exact evalMle_leaf_flush col α β j f z
  | count j c => exact evalMle_leaf_count col α β j c z

/-- **The leaves at a point** (`leaf_decomposition`). -/
theorem leaf_decomposition (h : Conditions I) (k : Fin 3) (α : Fin 4 → E) (β : E)
    (ζ : Vector E I.μBus) :
    evalMle (sideLeaves I col k α β) ζ =
      (∑ b, (blocks I k).selectorWeight (h.fits k) b ζ *
        leafEval col α β (src I k b) ((blocks I k).lowPoint (h.fits k) b ζ)) +
      (1 + ∑ b, (blocks I k).selectorWeight (h.fits k) b ζ) := by
  rw [sideLeaves, Blocks.stack_eval_ambient_one]
  refine congrArg (· + _) (Finset.sum_congr rfl fun b _ ↦ ?_)
  exact congrArg _ (evalMle_leaf col α β (src I k b) _)

/-! ## The products of the sides -/

/-- `Bus.flushTuple`. -/
def flushTuple (j : Fin I.ntab) (f : Fin (I.flushes j).length) (x : Fin (2 ^ I.τ j)) :
    Vector K 16 :=
  (flushPolys j f).map fun P ↦ P.eval (row I col j x)

/-- `Bus.Source.busTuples`. -/
def busTuples : Source I → List (Vector K 16)
  | .boundary b => (List.finRange (2 ^ b.κ)).map fun x ↦ b.coords.map fun co ↦ coordCell I col co x
  | .flush j f => (I.executed j).map (flushTuple col j f)
  | .count _ _ => []

/-- `Bus.padDiff`. -/
def padDiff (j : Fin I.ntab) (f : Fin (I.flushes j).length) (x : Fin (2 ^ I.τ j)) :
    Vector K 16 :=
  Vector.ofFn fun i ↦ 1 - (flushTuple col j f x)[i] + (padTuple j f)[i]

/-- `Bus.Source.padTuples`. -/
def padTuples : Source I → List (Vector K 16)
  | .flush j f => (padRows j).map (padDiff col j f)
  | _ => []

variable (I) in
/-- `Bus.sideTuples`. -/
def sideTuples (s : Side) : List (Vector K 16) := (sideSources I s).flatMap (busTuples col)

variable (I) in
/-- `Bus.sidePadTuples`. -/
def sidePadTuples (s : Side) : List (Vector K 16) := (sideSources I s).flatMap (padTuples col)

theorem prod_flatMap {M α β : Type} [CommMonoid M] (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).prod = (l.map fun a ↦ ((f a).map g).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]

theorem prod_map_filter {M α : Type} [CommMonoid M] (l : List α) (p : α → Bool) (g : α → M) :
    (l.map g).prod = ((l.filter p).map g).prod * ((l.filter fun a ↦ !p a).map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih] <;> ac_rfl

omit col in
theorem padRows_eq (j : Fin I.ntab) :
    padRows j = (List.finRange (2 ^ I.τ j)).filter fun x ↦ !decide (x.val < I.rows j) :=
  List.filter_congr fun x _ ↦ by
    by_cases h : x.val < I.rows j
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]

omit col in
theorem prod_rows {M : Type} [CommMonoid M] (j : Fin I.ntab) (g : Fin (2 ^ I.τ j) → M) :
    ∏ x, g x = ((I.executed j).map g).prod * ((padRows j).map g).prod := by
  rw [Fin.prod_univ_def, prod_map_filter _ fun x ↦ decide (x.val < I.rows j), padRows_eq]
  rfl

omit col in
theorem length_rows (j : Fin I.ntab) : (I.executed j).length + (padRows j).length = 2 ^ I.τ j := by
  have h := List.length_eq_length_filter_add (l := List.finRange (2 ^ I.τ j))
    (fun x ↦ decide (x.val < I.rows j))
  rw [List.length_finRange] at h
  rw [padRows_eq]
  exact h.symm

theorem sideTuples_eq (s : Side) :
    sideTuples I col s = boundaryTuples I col s ++ flushTuples I col s := by
  rw [sideTuples, sideSources, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  congr 1
  refine congrArg (List.flatMap · (List.finRange I.ntab)) (funext fun j ↦ ?_)
  conv_rhs => rw [← List.map_getElem_finRange (I.flushes j)]
  rw [List.flatMap_map, List.filter_map, List.flatMap_map]
  rfl

theorem sideTuples_perm (s : Side) : (sideTuples I col s).Perm (tuples I col s) := by
  rw [sideTuples_eq, tuples]
  exact List.perm_append_comm

theorem prod_sideLeaves (k : Fin 3) (α : Fin 4 → E) (β : E)
    (hfit : (blocks I k).total ≤ 2 ^ I.μBus) :
    ∏ x : Fin (2 ^ I.μBus), (sideLeaves I col k α β)[x] =
      ((sources I k).map fun src ↦ ∏ y, sourceLeaf I col α β src y).prod := by
  rw [sideLeaves, Blocks.prod_stackAt _ _ hfit, one_pow, mul_one,
    ← ((List.mergeSort_perm (sources I k) _).map _).prod_eq,
    ← Fin.prod_univ_fun_getElem]
  exact Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun y _ ↦ Vector.getElem_ofFn ..

theorem prod_leaf_boundary (α : Fin 4 → E) (β : E) (b : BoundaryBlock I.toShape) :
    ∏ y : Fin (2 ^ b.κ), (β - fingerprint α (b.coords.map fun co ↦ coordCell I col co y)) =
      (((List.finRange (2 ^ b.κ)).map fun x ↦ b.coords.map fun co ↦ coordCell I col co x).map
        fun t ↦ β - fingerprint α t).prod *
        (([] : List (Vector K 16)).map (fingerprint α)).prod := by
  rw [Fin.prod_univ_def, List.map_map, List.map_nil, List.prod_nil, mul_one]
  rfl

theorem prod_leaf_flush (α : Fin 4 → E) (β : E) (j : Fin I.ntab) (f : Fin (I.flushes j).length) :
    ∏ y : Fin (2 ^ I.τ j), (β - fingerprint α (flushTuple col j f y) +
        padInd j y * (1 - (β - fingerprint α (padTuple j f)))) =
      (((I.executed j).map (flushTuple col j f)).map fun t ↦ β - fingerprint α t).prod *
        (((padRows j).map (padDiff col j f)).map (fingerprint α)).prod := by
  rw [prod_rows, List.map_map, List.map_map]
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun x hx ↦ ?_)
    have hx : x.val < I.rows j := of_decide_eq_true (List.mem_filter.mp hx).2
    simp [padInd, Nat.not_le.mpr hx]
  · refine congrArg List.prod (List.map_congr_left fun x hx ↦ ?_)
    have hx : I.rows j ≤ x.val := of_decide_eq_true (List.mem_filter.mp hx).2
    simp only [Function.comp_apply, padDiff, fingerprint_one_sub_add, padInd, hx, ite_true,
      one_mul]
    ring

theorem prod_leaf_of_mem_sideSources {s : Side} {src : Source I} (hs : src ∈ sideSources I s)
    (α : Fin 4 → E) (β : E) :
    ∏ y, sourceLeaf I col α β src y = ((busTuples col src).map fun t ↦ β - fingerprint α t).prod *
      ((padTuples col src).map (fingerprint α)).prod := by
  cases src with
  | boundary b => exact prod_leaf_boundary col α β b
  | flush j f => exact prod_leaf_flush col α β j f
  | count j c => simp [sideSources] at hs

/-- The product of a push or pull side's leaves (`prod_sideLeaves_eq`). -/
theorem prod_sideLeaves_eq {k : Fin 3} {s : Side} (hk : sources I k = sideSources I s)
    (α : Fin 4 → E) (β : E) (hfit : (blocks I k).total ≤ 2 ^ I.μBus) :
    ∏ x : Fin (2 ^ I.μBus), (sideLeaves I col k α β)[x] =
      sideProduct α β (tuples I col s) * padProduct α (sidePadTuples I col s) := by
  rw [prod_sideLeaves col k α β hfit, hk, sideProduct,
    ← Multiset.coe_eq_coe.mpr (sideTuples_perm col s),
    Multiset.map_coe, Multiset.prod_coe, sideTuples, prod_flatMap, padProduct, sidePadTuples,
    Multiset.map_coe, Multiset.prod_coe, prod_flatMap, ← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left fun src hs ↦
    prod_leaf_of_mem_sideSources col hs α β)

theorem prod_pushLeaves (α : Fin 4 → E) (β : E) :
    ∏ x : Fin (2 ^ I.μBus), (sideLeaves I col 0 α β)[x] =
      sideProduct α β (tuples I col .push) * padProduct α (sidePadTuples I col .push) :=
  prod_sideLeaves_eq col rfl α β (push_fits I)

theorem prod_pullLeaves (h : Conditions I) (α : Fin 4 → E) (β : E) :
    ∏ x : Fin (2 ^ I.μBus), (sideLeaves I col 1 α β)[x] =
      sideProduct α β (tuples I col .pull) * padProduct α (sidePadTuples I col .pull) :=
  prod_sideLeaves_eq col rfl α β (h.fits 1)

/-- A padding tuple is nonzero (`padTuple_ne_zero`). -/
theorem padTuple_ne_zero (h : Conditions I) {s : Side} {u : Vector K 16}
    (hu : u ∈ sidePadTuples I col s) : ∃ i : Fin 16, u[i] ≠ 0 := by
  obtain ⟨src, -, hu⟩ := List.mem_flatMap.mp hu
  cases src with
  | flush j f =>
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hu
    refine ⟨0, ?_⟩
    simp only [padDiff, Fin.getElem_fin, Vector.getElem_ofFn, flushTuple, padTuple,
      Vector.getElem_map]
    rw [show ((flushPolys j f)[(0 : Fin 16).val]).eval (row I col j x) =
      ((flushPolys j f)[(0 : Fin 16).val]).eval (I.padRow j) from h.separator j f _ _]
    simp
  | boundary b => cases hu
  | count j c => cases hu

/-- A push or pull side has as many tuples and padding tuples as leaves (`length_side`). -/
theorem length_side {k : Fin 3} {s : Side} (hk : sources I k = sideSources I s) :
    (sidePadTuples I col s).length + (tuples I col s).length = leafCount I k := by
  rw [← (sideTuples_perm col s).length_eq, sidePadTuples, sideTuples, List.length_flatMap,
    List.length_flatMap, ← List.sum_map_add, leafCount, hk]
  refine congrArg List.sum (List.map_congr_left fun src hs ↦ ?_)
  cases src with
  | boundary b =>
    simp only [padTuples, busTuples, List.length_map, List.length_nil, zero_add,
      List.length_finRange]
    rfl
  | flush j f =>
    simp only [padTuples, busTuples, List.length_map]
    rw [add_comm]
    exact length_rows j
  | count j c => simp [sideSources] at hs

/-- A nonzero count product makes every executed count cell nonzero (`countsNonzero_of_prod`). -/
theorem countsNonzero_of_prod (h : Conditions I) (α : Fin 4 → E) (β : E)
    (hnz : ∏ x : Fin (2 ^ I.μBus), (sideLeaves I col 2 α β)[x] ≠ 0) : CountsNonzero I col := by
  rw [prod_sideLeaves col 2 α β (h.fits 2)] at hnz
  intro j c hc x hx h0
  refine hnz (List.prod_eq_zero (List.mem_map.mpr ⟨.count j c, ?_,
    Finset.prod_eq_zero (i := x) (Finset.mem_univ _) ?_⟩))
  · change _ ∈ countSources I
    simp only [countSources, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    exact ⟨j, c, hc, rfl⟩
  · change ofK ((col ⟨j, c⟩).values.get x) + padInd j x * (1 - ofK (I.padRow j c)) = 0
    have hi : padInd j x = 0 := by simp [padInd, Nat.not_le.mpr hx]
    rw [h0, hi, zero_mul, add_zero]
    exact _root_.map_zero (algebraMap K E)

/-! ## Riders -/

/-- A constraint's virtual table is zero exactly when the constraint vanishes on every row. -/
theorem virtualTable_zero_iff (j : Fin I.ntab) (C : CMvPolynomial (I.width j) K) :
    (∀ x : Fin (2 ^ I.τ j), (virtualTable I col j C)[x] = 0) ↔
      ∀ x, C.eval (row I col j x) = 0 := by
  refine forall_congr' fun x ↦ ?_
  simp only [virtualTable, Fin.getElem_fin, Vector.getElem_ofFn]
  exact map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective

/-! ## The forms -/

theorem eval_column_congr {c c' : I.ColumnId} (e : c = c') (z : Vector E (I.κ c)) :
    eval₂Mle (col c).values (algebraMap K E) z =
      eval₂Mle (col c').values (algebraMap K E) (Vector.cast (congrArg I.κ e) z) := by
  subst e
  rfl

theorem coordValue_eq (h : Conditions I) (ζ : Vector E I.μBus) (vals : Vector E I.busClaims)
    (hvals : ∀ i : Fin I.busClaims, vals[i] =
      eval₂Mle (col I.boundaryColumns[i]).values (algebraMap K E) (columnPoint h ζ i))
    {κ : ℕ} (hκ : κ < I.μBus + 1) (co : Coord I.toShape κ)
    (hco : ∀ c, co.committed? = some c → c ∈ I.boundaryColumns) :
    coordValue vals co (Gkr.lowPoint ζ ⟨κ, hκ⟩) = coordEval col co (Gkr.lowPoint ζ ⟨κ, hκ⟩) := by
  cases co with
  | const c => rfl
  | known c => rfl
  | committed c hc =>
    have hmem := hco c rfl
    obtain ⟨i, hi⟩ : ∃ i, I.boundaryColumns.finIdxOf? c = some i := by
      cases hf : I.boundaryColumns.finIdxOf? c with
      | none => exact absurd hmem (List.finIdxOf?_eq_none_iff.mp hf)
      | some i => exact ⟨i, rfl⟩
    have hci : I.boundaryColumns[i] = c := (List.finIdxOf?_eq_some_iff.mp hi).1
    simp only [coordValue, valueOf, hi, coordEval]
    rw [hvals i, columnPoint, eval_column_congr col hci]
    congr 1
    apply Vector.ext
    intro n hn
    simp only [Vector.getElem_cast, Gkr.lowPoint]
    erw [Vector.getElem_ofFn, Vector.getElem_ofFn]

omit col in
theorem mem_boundary_of_mem {k : Fin 3} {b : BoundaryBlock I.toShape}
    (hs : Source.boundary b ∈ sources I k) :
    b ∈ I.boundary ∧ (b.side = .push ∨ b.side = .pull) := by
  fin_cases k <;>
    simp [sources, sideSources, countSources, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_flatMap] at hs ⊢ <;> tauto

omit col in
theorem mem_boundaryColumns_of_mem {k : Fin 3} {b : BoundaryBlock I.toShape}
    (hs : Source.boundary b ∈ sources I k) (i : Fin 16) (c : I.ColumnId)
    (hc : (b.coords[i]).committed? = some c) : c ∈ I.boundaryColumns := by
  obtain ⟨hb, hside⟩ := mem_boundary_of_mem hs
  simp only [M3Instance.boundaryColumns, List.mem_eraseDups, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_filter, decide_eq_true_eq, List.mem_filterMap]
  exact ⟨b.side, by tauto, b, ⟨hb, rfl⟩, b.coords[i],
    Vector.mem_toList_iff.mpr (Vector.getElem_mem _), hc⟩

omit col in
theorem mem_counts_of_mem {k : Fin 3} {j : Fin I.ntab} {c : Fin (I.width j)}
    (hs : Source.count j c ∈ sources I k) : c ∈ I.counts j := by
  fin_cases k <;>
    simp [sources, sideSources, countSources, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_flatMap] at hs
  obtain ⟨j', c', hc', rfl, he⟩ := hs
  cases he
  exact hc'

theorem sum_map_flatMap {M α β : Type} [AddCommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem eval_flatMap {j : Fin I.ntab} {n : ℕ} (g : Fin n → I.Form j) (z : Vector E (I.τ j)) :
    formEval I col ((List.finRange n).flatMap g) z = ∑ b, formEval I col (g b) z := by
  rw [formEval, sum_map_flatMap, Fin.sum_univ_def]
  rfl

theorem eval_flushForm (j : Fin I.ntab) (f : Fin (I.flushes j).length) (w : E) (α : Fin 4 → E)
    (β : E) (z : Vector E (I.τ j)) :
    formEval I col (flushForm j f w α β) z = w * (β - ∑ i : Fin 16,
      (fingerprintWeights α)[i.val] * evalMle (virtualTable I col j (flushPolys j f)[i]) z) := by
  have hone : evalMle (virtualTable I col j 1) z = 1 := by
    have h1 : virtualTable I col j 1 = Vector.replicate _ 1 := Vector.ext fun x hx ↦ by
      simp only [virtualTable, Vector.getElem_ofFn, Vector.getElem_replicate]
      have h1 := (CMvPolynomial.eval₂Hom (RingHom.id K) (row I col j ⟨x, hx⟩)).map_one
      rw [CMvPolynomial.eval₂Hom_apply] at h1
      rw [show (1 : CMvPolynomial (I.width j) K).eval (row I col j ⟨x, hx⟩) = 1 from h1]
      exact _root_.map_one (algebraMap K E)
    rw [h1, evalMle_replicate]
  simp only [formEval, flushForm, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def, oneRow, hone]
  rw [← Fin.sum_univ_def, mul_one, mul_sub, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  exact congrArg (w * β + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

theorem eval_countForm (hd : 1 ≤ I.d) (j : Fin I.ntab) (c : Fin (I.width j)) (w : E)
    (z : Vector E (I.τ j)) :
    formEval I col (countForm hd j c w) z =
      w * eval₂Mle (col ⟨j, c⟩).values (algebraMap K E) z := by
  simp only [formEval, countForm, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  congr 1
  refine congrArg (evalMle · z) (Vector.ext fun x hx ↦ ?_)
  have hX : (CMvPolynomial.X c : CMvPolynomial (I.width j) K).eval (row I col j ⟨x, hx⟩) =
      row I col j ⟨x, hx⟩ c := by
    show CMvPolynomial.eval₂ (RingHom.id K) _ _ = _
    rw [CMvPolynomial.eval₂_X]
  rw [virtualTable, Vector.getElem_ofFn, hX, CMlPolynomialEval.map, Vector.getElem_map]
  show ofK ((col ⟨j, c⟩).values.get ⟨x, hx⟩) = ofK ((col ⟨j, c⟩).values[x])
  rw [Vector.get_eq_getElem]

theorem source_split (h : Conditions I) (k : Fin 3) (α : Fin 4 → E) (β : E)
    (ζ : Vector E I.μBus) (vals : Vector E I.busClaims)
    (hvals : ∀ i : Fin I.busClaims, vals[i] =
      eval₂Mle (col I.boundaryColumns[i]).values (algebraMap K E) (columnPoint h ζ i))
    (src : Source I) (hs : src ∈ sources I k) (hκ : src.κ < I.μBus + 1) (w : E) :
    w * leafEval col α β src (Gkr.lowPoint ζ ⟨src.κ, hκ⟩) =
      w * src.publicValue α β vals (Gkr.lowPoint ζ ⟨src.κ, hκ⟩) +
        ∑ j : I.SumcheckTables, formEval I col (src.form h.one_le_d w α β j.1)
          (I.lowPoint (point h ζ) j) := by
  cases src with
  | boundary b =>
    simp only [Source.form, formEval, List.map_nil, List.sum_nil,
      Finset.sum_const_zero, add_zero, leafEval, Source.publicValue]
    exact congrArg (fun t ↦ w * (β - t)) (Finset.sum_congr rfl fun i _ ↦
      congrArg ((fingerprintWeights α)[i.val] * ·)
        (coordValue_eq col h ζ vals hvals hκ _ (mem_boundaryColumns_of_mem hs i)).symm)
  | flush j f =>
    have hst : I.SumcheckTable j :=
      Or.inr (Or.inl (List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) f.isLt)))
    rw [Finset.sum_eq_single ⟨j, hst⟩]
    · rw [show (Source.flush j f).form h.one_le_d w α β j = flushForm j f w α β from
        dite_eq_left rfl,
        lowPoint_point, eval_flushForm]
      exact (mul_add _ _ _).trans (add_comm _ _)
    · intro j' _ hj'
      have hne : j ≠ j'.1 := fun he ↦ hj' (Subtype.ext he.symm)
      simp [Source.form, hne, formEval]
    · simp
  | count j c =>
    have hst : I.SumcheckTable j :=
      Or.inr (Or.inr (List.ne_nil_of_mem (mem_counts_of_mem hs)))
    rw [Finset.sum_eq_single ⟨j, hst⟩]
    · rw [show (Source.count j c).form h.one_le_d w α β j = countForm h.one_le_d j c w from
        dite_eq_left rfl, lowPoint_point, eval_countForm]
      exact (mul_add _ _ _).trans (add_comm _ _)
    · intro j' _ hj'
      have hne : j ≠ j'.1 := fun he ↦ hj' (Subtype.ext he.symm)
      simp [Source.form, hne, formEval]
    · simp

omit col in
theorem src_mem (k : Fin 3) (b : Fin (blocks I k).n) : src I k b ∈ sources I k :=
  (List.mergeSort_perm _ _).mem_iff.mp (List.getElem_mem _)

omit col in
theorem lowAt_eq (h : Conditions I) (k : Fin 3) (b : Fin (blocks I k).n) (ζ : Vector E I.μBus) :
    lowAt h k b ζ = Gkr.lowPoint ζ
      ⟨(src I k b).κ, Nat.lt_succ_of_le ((blocks I k).size_le (h.fits k) b)⟩ := by
  apply Vector.ext
  intro i hi
  simp only [lowAt, Blocks.lowPoint, lowVec, Gkr.lowPoint, Vector.getElem_cast,
    Vector.getElem_ofFn]
  erw [Vector.getElem_ofFn]

/-- **The leaf claims are owed by the forms** (`sum_forms_eq_total_iff`). -/
theorem sum_forms_eq_total_iff (h : Conditions I) (k : Fin 3) (α : Fin 4 → E) (β : E)
    (ζ : Vector E I.μBus) (v : E) (vals : Vector E I.busClaims)
    (hvals : ∀ i : Fin I.busClaims, vals[i] =
      eval₂Mle (col I.boundaryColumns[i]).values (algebraMap K E) (columnPoint h ζ i)) :
    (∑ j, formEval I col (forms h k α β ζ j) (I.lowPoint (point h ζ) j) =
        total h k α β ζ v vals) ↔
      evalMle (sideLeaves I col k α β) ζ = v := by
  have hsplit : ∑ b, weight h k b ζ * leafEval col α β (src I k b) (lowAt h k b ζ) =
      ∑ b, weight h k b ζ * (src I k b).publicValue α β vals (lowAt h k b ζ) +
        ∑ j, formEval I col (forms h k α β ζ j) (I.lowPoint (point h ζ) j) := by
    simp only [forms, eval_flatMap]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [lowAt_eq]
    exact source_split col h k α β ζ vals hvals (src I k b) (src_mem k b) _ _
  rw [leaf_decomposition col h k α β ζ, total, eq_sub_iff_add_eq]
  change _ ↔ ∑ b, weight h k b ζ * leafEval col α β (src I k b) (lowAt h k b ζ) +
    (1 + ∑ b, weight h k b ζ) = v
  rw [hsplit]
  constructor <;> intro H <;> rw [← H] <;> ring

end
end Recursion.Seg
