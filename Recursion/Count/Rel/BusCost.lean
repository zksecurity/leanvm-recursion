/-
  Recursion.Count.Rel.BusCost

  The counted bus relations within their prices.
-/

module

public import Recursion.Count.Rel.Bus
public import Recursion.Count.Rel.M3Cost
public import Recursion.Count.Rel.LeanIsaCost
public import Mathlib.Tactic.GCongr

/-!
# The bus phase's relations, counted: steps

For a reader of at most `Rc` steps a cell and an instance within the sizes of
`RecursionStatement/Count/Rel/Bus.lean`'s prices, each counted relation is within its price:
the leaf stacks (`sideLeavesC_steps_le`), the riders (`ridersC_steps_le`), the relations after
the challenges and at the GKR walk's ends (`afterChallengeC_steps_le`, `relInC_steps_le`,
`relOutC_steps_le`), and along its layers (`famRelC_steps_le`, `childRelC_steps_le`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol CPoly CompPoly Recursion.Counted

@[expose] public section

theorem list_map_sum_le {α : Type} {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb ↦ h b (by simp [hb]))

theorem fnC_steps_le {α : Type} {n B : ℕ} {f : Fin n → Counted α} (h : ∀ i, (f i).steps ≤ B) :
    (fnC n f).steps ≤ n * (B + 1) + 1 := fin_sum_le h

theorem depFnC_steps_le {n B : ℕ} {β : Fin n → Type} {f : (b : Fin n) → Counted (β b)}
    (h : ∀ i, (f i).steps ≤ B) : (depFnC f).steps ≤ n * (B + 1) + 1 := fin_sum_le h

theorem mlePrice_mono {a b : ℕ} (h : a ≤ b) : mlePrice a ≤ mlePrice b := by
  unfold mlePrice
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  omega

theorem mlePrice_le_of_pow_le {κ T : ℕ} (h : 2 ^ κ ≤ T) : mlePrice κ ≤ 8 * T + 1 := by
  unfold mlePrice
  have := Nat.lt_two_pow_self (n := κ)
  omega

theorem lt_of_pow_le {κ T : ℕ} (h : 2 ^ κ ≤ T) : κ < T :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self h

theorem pow_le_pow_two {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

/-! ## Blocks and stacks -/

section Stack

variable {MB S : ℕ}

theorem offsetNatC_steps_le (B : Blocks) (hs : ∀ b, B.size b ≤ MB) {k : ℕ} (hk : k ≤ S) :
    (offsetNatC B k).steps ≤ offsetPrice MB S := by
  refine (sumRange_steps_le (B := 2 * MB + 3) fun c _ ↦ ?_).trans ?_
  · split
    · rename_i h
      exact (pow_steps_le _ _).trans ((powPrice_le_two_mul _).trans (by have := hs ⟨c, h⟩; omega))
    · simp only [step_steps]; omega
  · unfold offsetPrice
    have : k * (2 * MB + 3 + 1) ≤ S * (2 * MB + 4) := Nat.mul_le_mul hk (le_refl _)
    omega

theorem stackAtC_steps_le {R : Type} [CommRing R] (B : Blocks) (hn : B.n ≤ S)
    (hs : ∀ b, B.size b ≤ MB) (t : B.Tables R) {μ : ℕ} (hμ : μ ≤ MB) (pad : R) :
    (stackAtC B t μ pad).steps ≤ stackPrice MB S := by
  have h1 := offsetNatC_steps_le B hs hn
  have h2 : (fnC B.n fun b ↦ offsetNatC B b.val).steps ≤ S * (offsetPrice MB S + 1) + 1 :=
    (fnC_steps_le fun b ↦ offsetNatC_steps_le B hs (b.isLt.le.trans hn)).trans
      (by gcongr)
  have h3 : (fnC B.n fun b ↦ Counted.pow 2 (B.size b)).steps ≤ offsetPrice MB S :=
    (fnC_steps_le (B := 2 * MB + 3) fun b ↦ (pow_steps_le _ _).trans
      ((powPrice_le_two_mul _).trans (by have := hs b; omega))).trans (by
        unfold offsetPrice; gcongr)
  have h4 : ∀ (tot : ℕ) (offs hs' : Fin B.n → ℕ),
      (ofFn (2 ^ μ) fun x ↦
        if tot ≤ x.val then step pad
        else sumFin B.n fun b ↦
          priced 4 (if offs b ≤ x.val ∧ x.val < offs b + hs' b then ((t b)[x.val - offs b]?).getD 0
            else 0)).steps ≤ 2 ^ MB * (5 * S + 2) + 1 := fun tot offs hs' ↦ by
    refine (ofFn_steps_le (B := 5 * S + 1) fun x ↦ ?_).trans ?_
    · split
      · simp only [step_steps]; omega
      · refine (sumFin_steps_le (B := 4) fun _ ↦ le_refl _).trans ?_
        have : B.n * (4 + 1) ≤ S * 5 := Nat.mul_le_mul hn (le_refl _)
        omega
    · have := pow_le_pow_two hμ
      gcongr
  simp only [stackAtC, bind_steps]
  have := h4 (offsetNatC B B.n).val (fnC B.n fun b ↦ offsetNatC B b.val).val
    (fnC B.n fun b ↦ Counted.pow 2 (B.size b)).val
  unfold stackPrice
  omega

end Stack

/-! ## Leaves -/

section Leaves

variable {I : M3Instance} {cell : CellReader I} {Rc T W : ℕ}
  (hR : ∀ c x, (cell c x).steps ≤ Rc) (hW : ∀ j, I.width j ≤ W)

include hR in
theorem coordCellC_steps_le {κ : ℕ} (co : Coord I.toShape κ) (x : Fin (2 ^ κ)) :
    (coordCellC I cell co x).steps ≤ Rc + 1 := by
  cases co
  · simp only [coordCellC, step_steps]; omega
  · simp only [coordCellC, step_steps]; omega
  · have := hR _ (Fin.cast (congrArg (2 ^ ·) (by assumption : _ = κ).symm) x)
    simp only [coordCellC]
    omega

include hR in
theorem tupleBoundaryC_steps_le (b : BoundaryBlock I.toShape) (x : Fin (2 ^ b.κ)) :
    (tupleBoundaryC I cell b x).steps ≤ 16 * (Rc + 2) + 1 :=
  (ofFn_steps_le fun k ↦ coordCellC_steps_le hR _ x).trans (by omega)

variable {Pf : ℕ} (hPf : ∀ j (f : Fin (I.flushes j).length) k,
  polyPrice ((Bus.flushPolys j f).get k) ≤ Pf)

include hR hW hPf in
theorem tupleFlushC_steps_le (j : Fin I.ntab) (f : Fin (I.flushes j).length)
    (x : Fin (2 ^ I.τ j)) :
    (tupleFlushC I cell j f x).steps ≤ rowPrice Rc W + (16 * (Pf + 1) + 1) := by
  have h1 := rowC_steps_le hR hW j x
  have h2 : (ofFn 16 fun k ↦ evalAtC ((Bus.flushPolys j f).get k) (rowC I cell j x).val).steps ≤
      16 * (Pf + 1) + 1 :=
    ofFn_steps_le fun k ↦ (eval₂C_steps_le _ _ _).trans (hPf j f k)
  simp only [tupleFlushC, bind_steps]
  omega

include hPf in
theorem padTupleC_steps_le (j : Fin I.ntab) (f : Fin (I.flushes j).length) :
    (padTupleC I j f).steps ≤ 16 * (Pf + 1) + 1 :=
  ofFn_steps_le fun k ↦ (eval₂C_steps_le _ _ _).trans (hPf j f k)

include hR hW hPf in
theorem leafC_steps_le (α : Fin 4 → E) (β : E) :
    ∀ (src : Bus.Source I) (x : Fin (2 ^ src.κ)),
      (leafC I cell α β src x).steps ≤ leafPrice Rc W Pf
  | .boundary b, x => by
    have := tupleBoundaryC_steps_le hR b x
    show (leafBoundaryC I cell α β b x).steps ≤ _
    simp only [leafBoundaryC, bind_steps, fingerprintC, priced_steps, step_steps]
    unfold leafPrice
    omega
  | .flush j f, x => by
    have := tupleFlushC_steps_le hR hW hPf j f x
    have := padTupleC_steps_le hPf j f
    show (leafFlushC I cell α β j f x).steps ≤ _
    simp only [leafFlushC, bind_steps, fingerprintC, priced_steps]
    unfold leafPrice
    omega
  | .count j c, x => by
    have := hR ⟨j, c⟩ x
    show (leafCountC I cell j c x).steps ≤ _
    simp only [leafCountC, bind_steps, priced_steps]
    unfold leafPrice
    omega

theorem length_sources_le (k : Fin 3) : (Bus.sources I k).length ≤ srcCount I := by
  have hb := List.length_filter_le (fun b : BoundaryBlock I.toShape ↦ decide (b.side = .push))
    I.boundary
  have hb' := List.length_filter_le (fun b : BoundaryBlock I.toShape ↦ decide (b.side = .pull))
    I.boundary
  have hside : ∀ s : Side, (Bus.sideSources I s).length ≤ srcCount I := fun s ↦ by
    unfold Bus.sideSources srcCount
    rw [List.length_append, List.length_map, List.length_flatMap]
    refine Nat.add_le_add (List.length_filter_le _ _) (list_map_sum_le fun j _ ↦ ?_)
    rw [List.length_map]
    have := List.length_filter_le (fun f : Fin (I.flushes j).length ↦
      decide ((I.flushes j)[f].1 = s)) (List.finRange (I.flushes j).length)
    rw [List.length_finRange] at this
    omega
  fin_cases k
  · exact hside .push
  · exact hside .pull
  · show (Bus.countSources I).length ≤ _
    unfold Bus.countSources srcCount
    rw [List.length_flatMap]
    refine le_trans (list_map_sum_le fun j _ ↦ ?_) (Nat.le_add_left _ _)
    rw [List.length_map]
    omega

theorem blocks_n_le (k : Fin 3) : (Bus.blocks I k).n ≤ srcCount I := by
  show (Bus.sorted I k).length ≤ _
  rw [Bus.sorted, List.length_mergeSort]
  exact length_sources_le k

theorem blocks_size_le (hI : Bus.Conditions I) (k : Fin 3) (b : Fin (Bus.blocks I k).n) :
    (Bus.blocks I k).size b ≤ I.μBus :=
  hI.κ_le (List.mem_mergeSort.mp (List.getElem_mem b.isLt))

variable {MB S : ℕ} (hI : Bus.Conditions I) (hMB : I.μBus ≤ MB) (hS : srcCount I ≤ S)

include hR hW hPf hI hMB hS in
theorem sideLeavesC_steps_le (k : Fin 3) (α : Fin 4 → E) (β : E) :
    (sideLeavesC I cell k α β).steps ≤ sideLeavesPrice Rc W MB S Pf := by
  have hn := (blocks_n_le (I := I) k).trans hS
  have hsz : ∀ b, (Bus.blocks I k).size b ≤ MB := fun b ↦ (blocks_size_le hI k b).trans hMB
  have h1 : sortPrice I ≤ (S + 1) ^ 2 := Nat.pow_le_pow_left (by unfold srcCount at hS ⊢; omega) 2
  have h2 : (depFnC fun b : Fin (Bus.blocks I k).n ↦
      ofFn (2 ^ (Bus.blocks I k).size b) fun x ↦ leafC I cell α β ((Bus.sorted I k)[b]) x).steps ≤
      S * (2 ^ MB * (leafPrice Rc W Pf + 1) + 2) + 1 := by
    refine (depFnC_steps_le (B := 2 ^ MB * (leafPrice Rc W Pf + 1) + 1) fun b ↦
      (ofFn_steps_le fun x ↦ leafC_steps_le hR hW hPf α β _ x).trans ?_).trans ?_
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (pow_le_pow_two (hsz b))) _
    · gcongr
  have h3 := stackAtC_steps_le (Bus.blocks I k) hn hsz
    (depFnC fun b : Fin (Bus.blocks I k).n ↦
      ofFn (2 ^ (Bus.blocks I k).size b) fun x ↦ leafC I cell α β ((Bus.sorted I k)[b]) x).val
    hMB (1 : E)
  simp only [sideLeavesC, bind_steps, tick_steps]
  unfold sideLeavesPrice
  omega

include hR hW hPf hI hMB hS in
theorem leafProdC_steps_le (k : Fin 3) (α : Fin 4 → E) (β : E) :
    (leafProdC I cell k α β).steps ≤ leafProdPrice Rc W MB S Pf := by
  have h1 := sideLeavesC_steps_le hR hW hPf hI hMB hS k α β
  have h2 : (prodFin (2 ^ I.μBus) fun x ↦ step (sideLeavesC I cell k α β).val[x]).steps ≤
      2 ^ MB * 2 + 1 := (prodFin_steps_le (B := 1) fun _ ↦ le_refl _).trans (by
        have := pow_le_pow_two hMB; omega)
  simp only [leafProdC, bind_steps]
  unfold leafProdPrice
  omega

include hR hW hPf hI hMB hS in
theorem leavesC_steps_le (x : Bus.Data I) :
    (leavesC I cell x).steps ≤ leavesPrice Rc W MB S Pf :=
  (fnC_steps_le fun k ↦ sideLeavesC_steps_le hR hW hPf hI hMB hS k _ _).trans (le_refl _)

end Leaves

/-! ## Riders -/

section Riders

variable {I : M3Instance} {cell : CellReader I} {Rc T W : ℕ}
  (hR : ∀ c x, (cell c x).steps ≤ Rc) (hT : ∀ j, 2 ^ I.τ j ≤ T) (hW : ∀ j, I.width j ≤ W)

include hR hT hW in
theorem virtualTableC_steps_le (j : Fin I.ntab) {P : CMvPolynomial (I.width j) K} {Pv : ℕ}
    (hP : polyPrice P ≤ Pv) : (virtualTableC I cell j P).steps ≤ vtPrice Rc T W Pv := by
  refine (ofFn_steps_le (B := rowPrice Rc W + Pv + 1) fun x ↦ ?_).trans ?_
  · have h1 := rowC_steps_le hR hW j x
    have h2 := (eval₂C_steps_le (RingHom.id K) (fun i ↦ (rowC I cell j x).val.get i) P).trans hP
    simp only [bind_steps, step_steps, evalAtC]
    omega
  · unfold vtPrice
    have := hT j
    gcongr

variable {Nc Pc : ℕ} (hNc : ∀ j, (I.constraints j).length ≤ Nc)
  (hPc : ∀ j, ∀ C ∈ I.constraints j, polyPrice C ≤ Pc)

include hNc in
theorem constraintRidersC_length_le : (constraintRidersC I cell).val.length ≤ I.ntab * Nc := by
  refine (flatMap_length_le fun j _ ↦ ?_).trans (by rw [List.length_finRange])
  split
  · rw [map_val, List.length_map]; exact hNc j
  · simp

include hR hT hW hNc hPc in
theorem constraintRidersC_steps_le :
    (constraintRidersC I cell).steps ≤
      I.ntab * (Nc * (vtPrice Rc T W Pc + 2) + 1 + Nc + 1) + 1 := by
  refine (flatMap_steps_le (B := Nc * (vtPrice Rc T W Pc + 2) + 1) (L := Nc) fun j _ ↦ ?_).trans
    (by rw [List.length_finRange])
  split
  · refine ⟨(map_steps_le _ (vtPrice Rc T W Pc + 1) _ fun C hC ↦ ?_).trans ?_, ?_⟩
    · have := virtualTableC_steps_le hR hT hW j (hPc j C hC)
      simp only [bind_steps, step_steps]
      omega
    · have := hNc j
      gcongr
    · rw [map_val, List.length_map]; exact hNc j
  · simp only [step_steps, step_val, List.length_nil]; omega

include hNc in
theorem ridersC_length_le (input : I.Stmt) :
    (ridersC I cell input).val.length ≤ ridersLen I.ntab Nc := by
  simp only [ridersC, bind_val, append_val, List.length_append, List.length_singleton, ridersLen]
  have := constraintRidersC_length_le (cell := cell) hNc
  omega

include hR hT hW hNc hPc in
theorem ridersC_steps_le (hK : ∀ r ∈ I.keccak, 2 ^ r.logSteps ≤ T) (input : I.Stmt) :
    (ridersC I cell input).steps ≤ ridersPrice Rc T W I.ntab Nc Pc I.nLines := by
  have h1 := constraintRidersC_steps_le hR hT hW hNc hPc
  have h2 := publicLinesHoldC_steps_le hR (cell := cell) input
  have h3 := auxC_steps_le hR hK (cell := cell)
  have h4 := constraintRidersC_length_le (cell := cell) hNc
  simp only [ridersC, linesRiderC, bind_steps, step_steps, append_steps]
  unfold ridersPrice
  omega

variable {MB : ℕ}

theorem ridersZeroC_steps_le {μ : ℕ} (hμ : μ ≤ MB) {L : ℕ}
    (rs : List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)) (hl : rs.length ≤ L) :
    (ridersZeroC rs).steps ≤ L * (2 ^ MB * 2 + 2) + 1 := by
  refine (all_steps_le _ (2 ^ MB * 2 + 1) rs fun r _ ↦ ?_).trans ?_
  · refine (forallFin_steps_le (B := 1) fun _ ↦ le_refl _).trans ?_
    have := pow_le_pow_two (show (r.1 : ℕ) ≤ MB by have := r.1.isLt; omega)
    omega
  · gcongr

theorem restrictedZeroC_steps_le {n : ℕ} (hn : n ≤ MB) (t : CMlPolynomialEval E n) (σ : Partial E) :
    (restrictedZeroC t σ).steps ≤ restrictedPrice MB := by
  refine (forallFin_steps_le (B := 2 * n + 1 + mlePrice n + 1) fun b ↦ ?_).trans ?_
  · have := evalMleValuesC_steps_le t (σ.point b)
    simp only [bind_steps, priced_steps, priced_val, step_steps]
    omega
  · unfold restrictedPrice
    have := pow_le_pow_two hn
    have := mlePrice_mono hn
    have : 2 * n + 1 + mlePrice n + 1 + 1 ≤ 2 * MB + mlePrice MB + 3 := by omega
    gcongr

theorem ridersZeroOnC_steps_le {μ : ℕ} (hμ : μ ≤ MB) {L : ℕ}
    (rs : List (Σ τ : Fin (μ + 1), CMlPolynomialEval E τ)) (hl : rs.length ≤ L) (σ : Partial E) :
    (ridersZeroOnC rs σ).steps ≤ L * (restrictedPrice MB + 1) + 1 :=
  (all_steps_le _ _ rs fun r _ ↦ restrictedZeroC_steps_le
    (show (r.1 : ℕ) ≤ MB by have := r.1.isLt; omega) r.2 σ).trans (by gcongr)

end Riders

/-! ## The phase's relations -/

section Rels

variable {I : M3Instance} {cell : CellReader I} {Rc T W : ℕ}
  (hR : ∀ c x, (cell c x).steps ≤ Rc) (hT : ∀ j, 2 ^ I.τ j ≤ T) (hW : ∀ j, I.width j ≤ W)
  {Nc Pc : ℕ} (hNc : ∀ j, (I.constraints j).length ≤ Nc)
  (hPc : ∀ j, ∀ C ∈ I.constraints j, polyPrice C ≤ Pc)
  {Pf : ℕ} (hPf : ∀ j (f : Fin (I.flushes j).length) k,
    polyPrice ((Bus.flushPolys j f).get k) ≤ Pf)
  {MB S : ℕ} (hI : Bus.Conditions I) (hMB : I.μBus ≤ MB) (hS : srcCount I ≤ S)
  (hK : ∀ r ∈ I.keccak, 2 ^ r.logSteps ≤ T)

include hR hT hW hNc hPc hPf hI hMB hS hK

theorem afterChallengeC_steps_le (x : Bus.Data I) :
    (afterChallengeC I cell x).steps ≤ afterPrice Rc T W MB S I.ntab Nc Pc Pf I.nLines := by
  have h0 := leafProdC_steps_le hR hW hPf hI hMB hS 0 x.2.1 x.2.2
  have h1 := leafProdC_steps_le hR hW hPf hI hMB hS 1 x.2.1 x.2.2
  have h2 := leafProdC_steps_le hR hW hPf hI hMB hS 2 x.2.1 x.2.2
  have h3 := constraintsVanishC_steps_le hR hT hW hNc hPc (cell := cell)
  have h4 := publicLinesHoldC_steps_le hR (cell := cell) x.1
  have h5 := auxC_steps_le hR hK (cell := cell)
  have := andC_steps_le (publicLinesHoldC I cell x.1) (auxC I cell)
  have := andC_steps_le (constraintsVanishC I cell)
    (andC (publicLinesHoldC I cell x.1) (auxC I cell))
  have := andC_steps_le (step (decide ((leafProdC I cell 2 x.2.1 x.2.2).val ≠ 0)))
    (andC (constraintsVanishC I cell) (andC (publicLinesHoldC I cell x.1) (auxC I cell)))
  have := andC_steps_le (step (decide ((leafProdC I cell 0 x.2.1 x.2.2).val =
    (leafProdC I cell 1 x.2.1 x.2.2).val)))
    (andC (step (decide ((leafProdC I cell 2 x.2.1 x.2.2).val ≠ 0)))
      (andC (constraintsVanishC I cell) (andC (publicLinesHoldC I cell x.1) (auxC I cell))))
  simp only [step_steps] at *
  simp only [afterChallengeC, bind_steps]
  unfold afterPrice
  omega

theorem relInC_steps_le (x : Bus.Data I × (Fin 3 → E)) :
    (relInC I cell x).steps ≤ relInPrice Rc T W MB S I.ntab Nc Pc Pf I.nLines := by
  have h1 := ridersC_steps_le hR hT hW hNc hPc hK (cell := cell) x.1.1
  have h2 := ridersZeroC_steps_le hMB _ (ridersC_length_le (cell := cell) hNc x.1.1)
  have h3 : (forallFin 3 fun s ↦ (do
      let p ← leafProdC I cell s x.1.2.1 x.1.2.2
      step (decide (x.2 s = p)) : Counted Bool)).steps ≤
      3 * (leafProdPrice Rc W MB S Pf + 2) + 1 :=
    forallFin_steps_le fun s ↦ by
      have := leafProdC_steps_le hR hW hPf hI hMB hS s x.1.2.1 x.1.2.2
      simp only [bind_steps, step_steps]
      omega
  simp only [relInC, bind_steps]
  have := andC_steps_le (ridersZeroC (ridersC I cell x.1.1).val) (forallFin 3 fun s ↦ (do
      let p ← leafProdC I cell s x.1.2.1 x.1.2.2
      step (decide (x.2 s = p)) : Counted Bool))
  unfold relInPrice ridersZeroPrice
  omega

theorem relOutC_steps_le (s : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus) :
    (relOutC I cell s).steps ≤ relOutPrice Rc T W MB S I.ntab Nc Pc Pf I.nLines := by
  have h1 : (forallFin 3 fun t ↦ (do
      let L ← sideLeavesC I cell t s.1.2.1 s.1.2.2
      let e ← evalMleValuesC L s.2.1
      step (decide (e = s.2.2 t)) : Counted Bool)).steps ≤
      3 * (sideLeavesPrice Rc W MB S Pf + mlePrice MB + 2) + 1 :=
    forallFin_steps_le fun t ↦ by
      have := sideLeavesC_steps_le hR hW hPf hI hMB hS t s.1.2.1 s.1.2.2
      have := evalMleValuesC_steps_le (sideLeavesC I cell t s.1.2.1 s.1.2.2).val s.2.1
      have := mlePrice_mono hMB
      simp only [bind_steps, step_steps]
      omega
  have h2 := ridersC_steps_le hR hT hW hNc hPc hK (cell := cell) s.1.1
  have h3 : (Counted.all (ridersC I cell s.1.1).val fun r ↦ (do
      let z ← lowPointC s.2.1 r.1
      let e ← evalMleValuesC r.2 z
      step (decide (e = 0)) : Counted Bool)).steps ≤
      ridersLen I.ntab Nc * (MB + mlePrice MB + 3) + 1 := by
    refine (all_steps_le _ (MB + mlePrice MB + 2) _ fun r _ ↦ ?_).trans ?_
    · have hr : (r.1 : ℕ) ≤ MB := by have := r.1.isLt; omega
      have := evalMleValuesC_steps_le r.2 (lowPointC s.2.1 r.1).val
      have := mlePrice_mono hr
      have : (lowPointC s.2.1 r.1).steps ≤ MB + 1 := by
        simp only [lowPointC, priced_steps]; omega
      simp only [bind_steps, step_steps]
      omega
    · have := ridersC_length_le (cell := cell) hNc s.1.1
      gcongr
  have := andC_steps_le (forallFin 3 fun t ↦ (do
      let L ← sideLeavesC I cell t s.1.2.1 s.1.2.2
      let e ← evalMleValuesC L s.2.1
      step (decide (e = s.2.2 t)) : Counted Bool)) (do
    let rs ← ridersC I cell s.1.1
    Counted.all rs fun r ↦ do
      let z ← lowPointC s.2.1 r.1
      let e ← evalMleValuesC r.2 z
      step (decide (e = 0)))
  simp only [bind_steps] at this
  simp only [relOutC]
  unfold relOutPrice
  omega

end Rels

/-! ## The layers -/

section Layers

variable {I : M3Instance} {cell : CellReader I} {Rc T W : ℕ}
  (hR : ∀ c x, (cell c x).steps ≤ Rc) (hT : ∀ j, 2 ^ I.τ j ≤ T) (hW : ∀ j, I.width j ≤ W)
  {Nc Pc : ℕ} (hNc : ∀ j, (I.constraints j).length ≤ Nc)
  (hPc : ∀ j, ∀ C ∈ I.constraints j, polyPrice C ≤ Pc)
  {Pf : ℕ} (hPf : ∀ j (f : Fin (I.flushes j).length) k,
    polyPrice ((Bus.flushPolys j f).get k) ≤ Pf)
  {MB S : ℕ} (hI : Bus.Conditions I) (hMB : I.μBus ≤ MB) (hS : srcCount I ≤ S)
  (hK : ∀ r ∈ I.keccak, 2 ^ r.logSteps ≤ T)

theorem summandC_steps_le {ρ m : ℕ} (hρ : ρ ≤ 2) (hm : m + ρ ≤ MB)
    (bl : Fin 3 → CMlPolynomialEval E (m + ρ)) (l : E) (y : Vector E m) :
    (summandC ρ m bl l y).steps ≤ summandPrice MB := by
  refine (sumFin_steps_le (B := 7 + (4 * (childEvalPrice MB + 1) + 1) + 1) fun s ↦ ?_).trans
    (by unfold summandPrice; omega)
  have h1 := (pow_steps_le l s.val).trans ((powPrice_le_two_mul _).trans
    (show 2 * s.val + 3 ≤ 7 by have := s.isLt; omega))
  have h2 : (prodFin (2 ^ ρ) fun c ↦ (do
      let p ← childPointC ρ c y
      evalMleValuesC (bl s) p : Counted E)).steps ≤ 4 * (childEvalPrice MB + 1) + 1 := by
    refine (prodFin_steps_le (B := childEvalPrice MB) fun c ↦ ?_).trans ?_
    · have := evalMleValuesC_steps_le (bl s) (childPointC ρ c y).val
      have := mlePrice_mono hm
      have : (childPointC ρ c y).steps ≤ MB + 1 := by
        simp only [childPointC, priced_steps]; omega
      simp only [bind_steps]
      unfold childEvalPrice
      omega
    · have : 2 ^ ρ ≤ 4 := (pow_le_pow_two hρ).trans (by norm_num)
      gcongr
  simp only [bind_steps, priced_steps]
  omega

theorem partialSumC_steps_le {m : ℕ} (hm : m ≤ MB) {g : Vector E m → Counted E} {G : ℕ}
    (hg : ∀ y, (g y).steps ≤ G) (r : Vector E m) (j : ℕ) (c : Vector E j) :
    (partialSumC g r j c).steps ≤ 2 ^ MB * (MB + 1 + G + 1) + 1 + (MB + 1) + mlePrice MB := by
  unfold partialSumC
  split
  · rename_i hj
    have h1 : (ofFn (2 ^ (m - j)) fun x ↦ (do
        let p ← priced (m + 1) (fixLow hj c (boolVec x))
        g p : Counted E)).steps ≤ 2 ^ MB * (MB + 1 + G + 1) + 1 := by
      refine (ofFn_steps_le (B := MB + 1 + G) fun x ↦ ?_).trans ?_
      · have := hg (fixLow hj c (boolVec x))
        simp only [bind_steps, priced_steps, priced_val]
        omega
      · have := pow_le_pow_two (show m - j ≤ MB by omega)
        gcongr
    have h2 := evalMleValuesC_steps_le (ofFn (2 ^ (m - j)) fun x ↦ (do
        let p ← priced (m + 1) (fixLow hj c (boolVec x))
        g p : Counted E)).val (priced (m + 1) (r.drop j)).val
    have := mlePrice_mono (show m - j ≤ MB by omega)
    simp only [bind_steps, priced_steps]
    omega
  · simp only [step_steps]; omega

theorem layerTableC_steps_le {μ m : ℕ} (hμ : μ ≤ MB) (hm : m ≤ MB) (t : CMlPolynomialEval E μ) :
    (layerTableC t m).steps ≤ layerPrice MB := by
  have := pow_le_pow_two hμ
  have := pow_le_pow_two hm
  simp only [layerTableC, priced_steps]
  unfold layerPrice
  omega

include hNc hMB in
theorem trackInvC_steps_le (n : ℕ) (x : Bus.Data I) {j : ℕ} (χ : Vector E j) :
    (trackInvC n (ridersC I cell x.1).val χ).steps ≤
      ridersZeroPrice MB I.ntab Nc + ridersZeroOnPrice MB I.ntab Nc := by
  have hl := ridersC_length_le (cell := cell) hNc x.1
  unfold trackInvC
  split
  · have := ridersZeroOnC_steps_le hMB _ hl (Gkr.roundsPartial (EndToEnd.Front.ρOf n) χ)
    unfold ridersZeroOnPrice
    omega
  · have := ridersZeroC_steps_le hMB _ hl
    unfold ridersZeroPrice
    omega

include hNc hMB in
theorem trackInvUC_steps_le (n : ℕ) (x : Bus.Data I) {m : ℕ} (χ : Vector E m) {i : ℕ}
    (u : Vector E i) :
    (trackInvUC n (ridersC I cell x.1).val χ u).steps ≤
      ridersZeroPrice MB I.ntab Nc + ridersZeroOnPrice MB I.ntab Nc := by
  have hl := ridersC_length_le (cell := cell) hNc x.1
  unfold trackInvUC
  split
  · have := ridersZeroOnC_steps_le hMB _ hl (Gkr.interpPartial (EndToEnd.Front.ρOf n) χ u)
    unfold ridersZeroOnPrice
    omega
  · have := ridersZeroC_steps_le hMB _ hl
    unfold ridersZeroPrice
    omega

include hR hW hPf hI hMB hS in
theorem belowC_steps_le {ρ m : ℕ} (hm : m + ρ ≤ MB) (x : Bus.Data I) :
    (belowC (leavesC I cell) ρ m x).steps ≤ belowPrice Rc W MB S Pf := by
  have h1 := leavesC_steps_le hR hW hPf hI hMB hS (cell := cell) x
  have h2 : (fnC 3 fun s ↦ layerTableC ((leavesC I cell x).val s) (m + ρ)).steps ≤
      3 * (layerPrice MB + 1) + 1 :=
    fnC_steps_le fun s ↦ layerTableC_steps_le hMB hm _
  simp only [belowC, bind_steps]
  unfold belowPrice
  omega

include hR hT hW hNc hPc hPf hI hMB hS hK in
theorem famRelC_steps_le (n m : ℕ) (hm : m + EndToEnd.Front.ρOf n ≤ MB) (j : ℕ)
    (s : SumcheckRound.Stmt (Gkr.LayerX (Bus.Data I) E 3 m) E j) :
    (famRelC (leavesC I cell) (fun x ↦ ridersC I cell x.1) n m j s).steps ≤
      famPrice Rc T W MB S I.ntab Nc Pc Pf I.nLines := by
  have hρ := EndToEnd.Front.ρOf_le_two n
  have h1 := ridersC_steps_le hR hT hW hNc hPc hK (cell := cell) s.1.1.1.1
  have h2 := trackInvC_steps_le hNc hMB (cell := cell) n s.1.1.1 s.2.1
  have h3 := belowC_steps_le hR hW hPf hI hMB hS (cell := cell) (ρ := EndToEnd.Front.ρOf n) hm
    s.1.1.1
  have h4 := partialSumC_steps_le (show m ≤ MB by omega)
    (summandC_steps_le hρ hm ((belowC (leavesC I cell) (EndToEnd.Front.ρOf n) m s.1.1.1).val)
      s.1.2) s.1.1.2.1 j s.2.1
  have := andC_steps_le (trackInvC n (ridersC I cell s.1.1.1.1).val s.2.1) (do
    let bl ← belowC (leavesC I cell) (EndToEnd.Front.ρOf n) m s.1.1.1
    let ps ← partialSumC (summandC (EndToEnd.Front.ρOf n) m bl s.1.2) s.1.1.2.1 j s.2.1
    step (decide (s.2.2 = ps)))
  simp only [bind_steps, step_steps] at this
  simp only [famRelC, bind_steps]
  unfold famPrice partialSumPrice
  omega

include hR hT hW hNc hPc hPf hI hMB hS hK in
theorem childRelC_steps_le (n m : ℕ) (hm : m + EndToEnd.Front.ρOf n ≤ MB) (i : ℕ)
    (p : Gkr.InterpStmt (Bus.Data I) E 3 m (EndToEnd.Front.ρOf n) i) :
    (childRelC (leavesC I cell) (fun x ↦ ridersC I cell x.1) n m i p).steps ≤
      childPrice Rc T W MB S I.ntab Nc Pc Pf I.nLines := by
  have hρ := EndToEnd.Front.ρOf_le_two n
  have h4 : 2 ^ EndToEnd.Front.ρOf n ≤ 4 := (pow_le_pow_two hρ).trans (by norm_num)
  have h1 := ridersC_steps_le hR hT hW hNc hPc hK (cell := cell) p.1.1.1
  have h2 := trackInvUC_steps_le hNc hMB (cell := cell) n p.1.1 p.1.2.1 p.2
  have h3 := belowC_steps_le hR hW hPf hI hMB hS (cell := cell) (ρ := EndToEnd.Front.ρOf n) hm
    p.1.1
  have h5 : ∀ bl : Fin 3 → CMlPolynomialEval E (m + EndToEnd.Front.ρOf n),
      (forallFin 3 fun t ↦ (do
        let ch ← ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ do
          let q ← childPointC (EndToEnd.Front.ρOf n) b p.1.2.1
          evalMleValuesC (bl t) q
        let d ← ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ priced 1 ((p.1.2.2 t)[b] - ch.get b)
        restrictedZeroC d (Gkr.combPartial p.2) : Counted Bool)).steps ≤
      3 * ((4 * (childEvalPrice MB + 1) + 1) + (4 * 2 + 1) + restrictedPrice MB + 1) + 1 := by
    intro bl
    refine forallFin_steps_le fun t ↦ ?_
    have hch : (ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ (do
        let q ← childPointC (EndToEnd.Front.ρOf n) b p.1.2.1
        evalMleValuesC (bl t) q : Counted E)).steps ≤ 4 * (childEvalPrice MB + 1) + 1 := by
      refine (ofFn_steps_le (B := childEvalPrice MB) fun b ↦ ?_).trans (by gcongr)
      have := evalMleValuesC_steps_le (bl t) (childPointC (EndToEnd.Front.ρOf n) b p.1.2.1).val
      have := mlePrice_mono hm
      have : (childPointC (EndToEnd.Front.ρOf n) b p.1.2.1).steps ≤ MB + 1 := by
        simp only [childPointC, priced_steps]; omega
      simp only [bind_steps]
      unfold childEvalPrice
      omega
    have hd : ∀ ch : Vector E (2 ^ EndToEnd.Front.ρOf n),
        (ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ priced 1 ((p.1.2.2 t)[b] - ch.get b)).steps ≤
          4 * 2 + 1 := fun ch ↦
      (ofFn_steps_le (B := 1) fun _ ↦ le_refl _).trans (by gcongr)
    have hrz := fun d ↦ restrictedZeroC_steps_le (MB := MB)
      (show EndToEnd.Front.ρOf n ≤ MB by omega) d (Gkr.combPartial p.2)
    simp only [bind_steps]
    have := hd (ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ (do
        let q ← childPointC (EndToEnd.Front.ρOf n) b p.1.2.1
        evalMleValuesC (bl t) q : Counted E)).val
    have := hrz (ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ priced 1 ((p.1.2.2 t)[b] -
      (ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ (do
        let q ← childPointC (EndToEnd.Front.ρOf n) b p.1.2.1
        evalMleValuesC (bl t) q : Counted E)).val.get b)).val
    omega
  have := h5 (belowC (leavesC I cell) (EndToEnd.Front.ρOf n) m p.1.1).val
  have := andC_steps_le (trackInvUC n (ridersC I cell p.1.1.1).val p.1.2.1 p.2) (do
    let bl ← belowC (leavesC I cell) (EndToEnd.Front.ρOf n) m p.1.1
    forallFin 3 fun t ↦ do
      let ch ← ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ do
        let q ← childPointC (EndToEnd.Front.ρOf n) b p.1.2.1
        evalMleValuesC (bl t) q
      let d ← ofFn (2 ^ EndToEnd.Front.ρOf n) fun b ↦ priced 1 ((p.1.2.2 t)[b] - ch.get b)
      restrictedZeroC d (Gkr.combPartial p.2))
  simp only [bind_steps] at this
  simp only [childRelC, bind_steps]
  unfold childPrice
  omega

end Layers

end
end Recursion.Steps
