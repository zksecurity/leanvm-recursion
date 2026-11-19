/-
  Recursion.Count.Rel.Bus

  The counted bus relations decide leanVM's bus relations on a stack read by a counted reader.
-/

module

public import RecursionStatement.Count.Rel.Bus
public import Recursion.Count.Rel.M3
public import RecursionStatement.Doom.Bus

/-!
# The bus phase's relations, counted: values

On a reader of the stack `q` (`ReadsAs I cell q`), the counted leaf stacks are `sideLeaves`
(`sideLeavesC_val`), the counted riders are `Bus.riders` (`ridersC_val`), and the counted
relations decide `afterChallenge`, `Gkr.relIn` and `Gkr.relOut` at an oracle whose stack is `q`
(`afterChallengeC_val`, `relInC_val`, `relOutC_val`). For counted leaves and riders that are the
GKR walk's, the counted layer relations decide the layers' relations at `trackOf`
(`famRelC_val`, `childRelC_val`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol CPoly CompPoly Recursion.Counted
open Recursion.Doom

@[expose] public section

@[simp] theorem fnC_val {α : Type} (n : ℕ) (f : Fin n → Counted α) :
    (fnC n f).val = fun i ↦ (f i).val := rfl

@[simp] theorem depFnC_val {n : ℕ} {β : Fin n → Type} (f : (b : Fin n) → Counted (β b)) :
    (depFnC f).val = fun b ↦ (f b).val := rfl

theorem bool_eq_decide {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) : b = decide P :=
  Bool.eq_iff_iff.mpr (h.trans decide_eq_true_iff.symm)

theorem offsetNatC_val (B : Blocks) (k : ℕ) : (offsetNatC B k).val = B.offsetNat k := by
  simp only [offsetNatC, sumRange_val, Blocks.offsetNat]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split
  · simp only [pow_val]
  · rfl

theorem stackAtC_val {R : Type} [CommRing R] (B : Blocks) (t : B.Tables R) (μ : ℕ) (pad : R) :
    (stackAtC B t μ pad).val = B.stackAt t μ pad := by
  simp only [stackAtC, bind_val, ofFn_val, fnC_val, offsetNatC_val, pow_val, Blocks.stackAt]
  refine congrArg Vector.ofFn (funext fun x ↦ ?_)
  rw [ite_val]
  by_cases h : B.offsetNat B.n ≤ x.val
  · have h' : B.total ≤ x.val := h
    simp only [h, h', ↓reduceIte, step_val]
  · have h' : ¬ B.total ≤ x.val := h
    simp only [h, h', ↓reduceIte, sumFin_val, priced_val]
    rfl

variable {I : M3Instance} {cell : CellReader I} {q : Column I.μ}

theorem ofFn_cell_val (hc : ReadsAs I cell q) (c : I.ColumnId) :
    (ofFn (2 ^ I.κ c) (cell c)).val = (I.column q c).values := by
  apply Vector.ext
  intro i hi
  simp only [ofFn_val, Vector.getElem_ofFn]
  rw [hc.eq]
  rfl

theorem evalFnC_val {m : ℕ} (P : CMvPolynomial m K) (r : Fin m → K) :
    (evalFnC P r).val = P.eval r :=
  eval₂C_val _ _ _

theorem tupleBoundaryC_val (hc : ReadsAs I cell q) (b : BoundaryBlock I.toShape)
    (x : Fin (2 ^ b.κ)) : (tupleBoundaryC I cell b x).val = b.coords.map fun co ↦ I.coordCell q co x := by
  simp only [tupleBoundaryC, ofFn_val, coordCellC_val hc]
  exact ofFn_get_eq_map b.coords (fun co ↦ I.coordCell q co x)

theorem tupleFlushC_val (hc : ReadsAs I cell q) (j : Fin I.ntab) (f : Fin (I.flushes j).length)
    (x : Fin (2 ^ I.τ j)) :
    (tupleFlushC I cell j f x).val = (Bus.flushPolys j f).map fun P ↦ P.eval (I.row q j x) := by
  have hr : (fun i ↦ (rowC I cell j x).val.get i) = I.row q j x := funext (rowC_val hc j x)
  simp only [tupleFlushC, bind_val, ofFn_val, evalAtC_val, hr]
  rw [← ofFn_get_eq_map]

theorem tupleCount_val (hc : ReadsAs I cell q) (j : Fin I.ntab) (c : Fin (I.width j))
    (x : Fin (2 ^ I.τ j)) :
    (cell ⟨j, c⟩ x >>= fun v ↦ priced 17 (Vector.ofFn fun i : Fin 16 ↦ if i.val = 0 then v else 0)).val =
      Vector.ofFn fun i : Fin 16 ↦ if i.val = 0 then (I.column q ⟨j, c⟩).values.get x else 0 := by
  rw [bind_val, priced_val, hc.eq]

theorem tupleC_val (hc : ReadsAs I cell q) :
    ∀ (src : Bus.Source I) (x : Fin (2 ^ src.κ)), (tupleC I cell src x).val = src.tuple q x
  | .boundary b, x => tupleBoundaryC_val hc b x
  | .flush j f, x => tupleFlushC_val hc j f x
  | .count j c, x => tupleCount_val hc j c x

theorem padTupleC_val (j : Fin I.ntab) (f : Fin (I.flushes j).length) :
    (padTupleC I j f).val = Bus.padTuple j f := by
  simp only [padTupleC, ofFn_val, evalFnC_val, Bus.padTuple]
  rw [← ofFn_get_eq_map]

theorem leafBoundaryC_val (hc : ReadsAs I cell q) (α : Fin 4 → E) (β : E)
    (b : BoundaryBlock I.toShape) (x : Fin (2 ^ b.κ)) : (leafBoundaryC I cell α β b x).val =
      β - fingerprint α (b.coords.map fun co ↦ I.coordCell q co x) := by
  simp only [leafBoundaryC, bind_val, step_val, fingerprintC, priced_val, tupleBoundaryC_val hc]

theorem leafFlushC_val (hc : ReadsAs I cell q) (α : Fin 4 → E) (β : E) (j : Fin I.ntab)
    (f : Fin (I.flushes j).length) (x : Fin (2 ^ I.τ j)) : (leafFlushC I cell α β j f x).val =
      β - fingerprint α ((Bus.flushPolys j f).map fun P ↦ P.eval (I.row q j x)) +
        Bus.padInd j x * (1 - (β - fingerprint α (Bus.padTuple j f))) := by
  simp only [leafFlushC, bind_val, priced_val, fingerprintC, tupleFlushC_val hc, padTupleC_val]

theorem leafCountC_val (hc : ReadsAs I cell q) (j : Fin I.ntab) (c : Fin (I.width j))
    (x : Fin (2 ^ I.τ j)) : (leafCountC I cell j c x).val =
      ofK ((I.column q ⟨j, c⟩).values.get x) + Bus.padInd j x * (1 - ofK (I.padRow j c)) := by
  rw [leafCountC, bind_val, priced_val, hc.eq]

theorem leafC_val (hc : ReadsAs I cell q) (α : Fin 4 → E) (β : E) :
    ∀ (src : Bus.Source I) (x : Fin (2 ^ src.κ)), (leafC I cell α β src x).val = src.leaf α β q x
  | .boundary b, x => leafBoundaryC_val hc α β b x
  | .flush j f, x => leafFlushC_val hc α β j f x
  | .count j c, x => leafCountC_val hc j c x

theorem sideLeavesC_val (hc : ReadsAs I cell q) (k : Fin 3) (α : Fin 4 → E) (β : E) :
    (sideLeavesC I cell k α β).val = Bus.sideLeaves I k α β q := by
  simp only [sideLeavesC, bind_val, depFnC_val, ofFn_val, stackAtC_val, Bus.sideLeaves]
  refine congrArg (fun t ↦ (Bus.blocks I k).stackAt t I.μBus 1) (funext fun b ↦ ?_)
  exact congrArg Vector.ofFn (funext fun x ↦ leafC_val hc α β _ x)

theorem leavesC_val (hc : ReadsAs I cell q) (x : Bus.Data I) {o : ∀ i, TheOracle I i}
    (ho : theStack o = q) : (leavesC I cell x).val = Bus.leaves I x o := by
  subst ho
  funext k
  exact sideLeavesC_val hc k x.2.1 x.2.2

theorem leafProdC_val (hc : ReadsAs I cell q) (k : Fin 3) (α : Fin 4 → E) (β : E) :
    (leafProdC I cell k α β).val = ∏ x : Fin (2 ^ I.μBus), (Bus.sideLeaves I k α β q)[x] := by
  simp only [leafProdC, bind_val, prodFin_val, step_val, sideLeavesC_val hc]

theorem virtualTableC_val (hc : ReadsAs I cell q) (j : Fin I.ntab)
    (P : CMvPolynomial (I.width j) K) : (virtualTableC I cell j P).val = I.virtualTable q j P := by
  simp only [virtualTableC, ofFn_val, bind_val, step_val, evalAtC_val, M3Instance.virtualTable]
  refine congrArg Vector.ofFn (funext fun x ↦ ?_)
  rw [show (fun i ↦ (rowC I cell j x).val.get i) = I.row q j x from funext (rowC_val hc j x)]

theorem constraintRidersC_val (hc : ReadsAs I cell q) :
    (constraintRidersC I cell).val = Bus.constraintRiders I q := by
  simp only [constraintRidersC, flatMap_val, Bus.constraintRiders]
  congr 1
  funext j
  split
  · simp only [map_val, bind_val, step_val, virtualTableC_val hc]
  · rfl

theorem linesRiderC_val (hc : ReadsAs I cell q) (input : I.Stmt) :
    (linesRiderC I cell input).val = Bus.linesRider I input q := by
  simp only [linesRiderC, bind_val, step_val, publicLinesHoldC_val hc, auxC_val hc,
    Bus.linesRider, decide_eq_true_eq]

theorem ridersC_val (hc : ReadsAs I cell q) (x : Bus.Data I) {o : ∀ i, TheOracle I i}
    (ho : theStack o = q) : (ridersC I cell x.1).val = Bus.riders I x o := by
  subst ho
  simp only [ridersC, bind_val, append_val, constraintRidersC_val hc, linesRiderC_val hc,
    Bus.riders]

theorem ridersZeroC_iff {μ : ℕ} (rs : List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)) :
    (ridersZeroC rs).val = true ↔ ∀ r ∈ rs, ∀ i : Fin (2 ^ (r.1 : ℕ)), r.2[i] = 0 := by
  simp only [ridersZeroC, all_val, List.all_eq_true, forallFin_val, step_val, decide_eq_true_eq]

theorem restrictedZeroC_iff {n : ℕ} (t : CMlPolynomialEval E n) (σ : Partial E) :
    (restrictedZeroC t σ).val = true ↔ RestrictedZero t σ := by
  simp only [restrictedZeroC, forallFin_val, bind_val, priced_val, step_val, evalMleValuesC_val,
    decide_eq_true_eq, RestrictedZero]
  rfl

theorem ridersZeroOnC_iff {μ : ℕ} (rs : List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))
    (σ : Partial E) : (ridersZeroOnC rs σ).val = true ↔ ∀ r ∈ rs, RestrictedZero r.2 σ := by
  simp only [ridersZeroOnC, all_val, List.all_eq_true, restrictedZeroC_iff]

theorem afterChallengeC_val (hc : ReadsAs I cell q) (x : Bus.Data I) {o : ∀ i, TheOracle I i}
    (ho : theStack o = q) : (afterChallengeC I cell x).val = memB (Bus.afterChallenge I) x o := by
  subst ho
  refine bool_eq_decide ?_
  simp only [afterChallengeC, bind_val, andC_val, step_val, leafProdC_val hc,
    constraintsVanishC_val hc, publicLinesHoldC_val hc, auxC_val hc, Bool.and_eq_true,
    decide_eq_true_eq]
  rfl

theorem relInC_val (hc : ReadsAs I cell q) (x : Bus.Data I × (Fin 3 → E))
    {o : ∀ i, TheOracle I i} (ho : theStack o = q) :
    (relInC I cell x).val = memB (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)) x o := by
  refine bool_eq_decide ?_
  simp only [relInC, bind_val, andC_val, ridersC_val hc x.1 ho, Bool.and_eq_true,
    ridersZeroC_iff, forallFin_val, step_val, leafProdC_val hc, decide_eq_true_eq]
  subst ho
  rfl

theorem relOutC_val (hc : ReadsAs I cell q) (s : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus)
    {o : ∀ i, TheOracle I i} (ho : theStack o = q) :
    (relOutC I cell s).val = memB (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)) s o := by
  refine bool_eq_decide ?_
  simp only [relOutC, bind_val, andC_val, ridersC_val hc s.1 ho, Bool.and_eq_true,
    forallFin_val, step_val, sideLeavesC_val hc, evalMleValuesC_val, all_val, List.all_eq_true,
    lowPointC, priced_val, decide_eq_true_eq]
  subst ho
  rfl

end

/-! ## The layers -/

@[expose] public section

section Gkr

variable {I : M3Instance} {X : Type} {μ : ℕ} {lvC : X → Counted (Fin 3 → CMlPolynomialEval E μ)}
  {rdC : X → Counted (List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ))}
  {leaves : X → (∀ i, TheOracle I i) → Fin 3 → CMlPolynomialEval E μ}
  {riders : X → (∀ i, TheOracle I i) → List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)}
  {o : ∀ i, TheOracle I i} (hl : ∀ x, (lvC x).val = leaves x o) (hr : ∀ x, (rdC x).val = riders x o)

theorem partialSumC_val {m : ℕ} {g : Vector E m → Counted E} {g' : Vector E m → E}
    (hg : ∀ y, (g y).val = g' y) (r : Vector E m) (j : ℕ) (c : Vector E j) :
    (partialSumC g r j c).val = partialSum g' r j c := by
  unfold partialSumC partialSum
  split
  · simp only [bind_val, ofFn_val, priced_val, hg, evalMleValuesC_val, restrictTable]
    rfl
  · rfl

theorem summandC_val (ρ m : ℕ) (bl : Fin 3 → CMlPolynomialEval E (m + ρ)) (l : E)
    (y : Vector E m) : (summandC ρ m bl l y).val =
      ∑ s : Fin 3, l ^ s.val * ∏ c : Fin (2 ^ ρ), CMlPolynomialEval.evalMle (bl s) (childPoint ρ c y) := by
  simp only [summandC, sumFin_val, bind_val, pow_val, prodFin_val, childPointC, priced_val,
    evalMleValuesC_val]
  rfl

include hl in
theorem belowC_val (ρ m : ℕ) (x : X) :
    (belowC lvC ρ m x).val = fun s ↦ layerTable (leaves x o s) (m + ρ) := by
  simp only [belowC, bind_val, fnC_val, layerTableC, priced_val, hl]

theorem trackInvC_iff (n m : ℕ) (h : m + n = μ) (x : X) {j : ℕ} (χ : Vector E j) :
    (trackInvC n (riders x o) χ).val = true ↔
      (EndToEnd.Front.trackOf riders n m h).inv x o j χ := by
  unfold trackInvC EndToEnd.Front.trackOf
  split
  · rw [ridersZeroOnC_iff]
    rfl
  · rw [ridersZeroC_iff]
    rfl

theorem trackInvUC_iff (n m : ℕ) (h : m + n = μ) (x : X) (χ : Vector E m) {i : ℕ}
    (u : Vector E i) : (trackInvUC n (riders x o) χ u).val = true ↔
      (EndToEnd.Front.trackOf riders n m h).invU x o χ i u := by
  unfold trackInvUC EndToEnd.Front.trackOf
  split
  · rw [ridersZeroOnC_iff]
    rfl
  · rw [ridersZeroC_iff]
    rfl

include hl hr in
theorem famRelC_val (n m : ℕ) (h : m + n = μ) (j : ℕ)
    (s : SumcheckRound.Stmt (Gkr.LayerX X E 3 m) E j) :
    (famRelC lvC rdC n m j s).val = memB (SumcheckRound.rel (Gkr.familyT 3 μ leaves riders
      (EndToEnd.Front.ρOf n) m (EndToEnd.Front.trackOf riders n m h)) j) s o := by
  refine bool_eq_decide ?_
  simp only [famRelC, bind_val, andC_val, hr, Bool.and_eq_true, trackInvC_iff n m h,
    belowC_val hl, step_val, decide_eq_true_eq]
  rw [partialSumC_val (g' := Gkr.summand 3 μ leaves (EndToEnd.Front.ρOf n) m ((s.1, o), ()))
    (fun y ↦ by rw [summandC_val]; rfl)]
  rfl

include hl hr in
theorem childRelC_val (n m : ℕ) (h : m + n = μ) (i : ℕ)
    (p : Gkr.InterpStmt X E 3 m (EndToEnd.Front.ρOf n) i) :
    (childRelC lvC rdC n m i p).val = memB (Gkr.childRelT 3 μ leaves riders
      (EndToEnd.Front.ρOf n) m (EndToEnd.Front.trackOf riders n m h) i) p o := by
  refine bool_eq_decide ?_
  simp only [childRelC, bind_val, andC_val, hr, Bool.and_eq_true, trackInvUC_iff n m h,
    belowC_val hl, forallFin_val, ofFn_val, priced_val, restrictedZeroC_iff]
  refine and_congr Iff.rfl (forall_congr' fun t ↦ ?_)
  have : (Vector.ofFn fun b : Fin (2 ^ EndToEnd.Front.ρOf n) ↦ (p.1.2.2 t)[b] -
      (Vector.ofFn fun b ↦ (evalMleValuesC (layerTable (leaves p.1.1 o t)
        (m + EndToEnd.Front.ρOf n)) (childPointC (EndToEnd.Front.ρOf n) b p.1.2.1).val).val).get b) =
      diffTable (p.1.2.2 t) (Gkr.children 3 μ leaves (EndToEnd.Front.ρOf n) m p.1.1 o p.1.2.1 t) := by
    apply Vector.ext
    intro b hb
    simp only [Vector.getElem_ofFn, diffTable, Gkr.children, Vector.get, childPointC,
      priced_val, evalMleValuesC_val]
    rfl
  exact Iff.of_eq (congrArg (RestrictedZero · (Gkr.combPartial p.2)) this)

end Gkr

end
end Recursion.Steps
