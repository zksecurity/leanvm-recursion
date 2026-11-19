/-
  Recursion.Count.Rel.TableCost

  The counted bus seam and table sumcheck relations within their prices.
-/

module

public import Recursion.Count.Rel.Table
public import Recursion.Count.Rel.BusCost
public import Recursion.Count.Rel.KeccakZero

/-!
# The bus seam and the table sumcheck, counted: steps

For a reader of at most `Rc` steps a cell, the sizes of `RecursionStatement/Count/Rel/Table.lean`'s
prices, and a statement whose forms have at most `F` terms of price at most `Pf'`: `seamBusC`
within `seamPrice` (`seamBusC_steps_le`), `tableRelC` at a stage of at most `A` challenges within
`tableRelPrice` (`tableRelC_steps_le`). The bus phase's forms have at most `17` terms a block
(`busOut_forms_length_le`), each a flush coordinate, the constant `1` or a variable
(`busOut_forms_price_le`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.TableSumcheck
open CPoly CompPoly Recursion.Counted

@[expose] public section

/-! ## The Keccak predicate on any number of bound coordinates -/

theorem zeroOnHiC_steps_le' {δ : ℕ → Counted E} {D : ℕ} (hδ : ∀ x, (δ x).steps ≤ D)
    {acc : List E} {n A : ℕ} (ha : acc.length ≤ A) (hn : n ≤ A) :
    (zeroOnHiC δ acc n).steps ≤ 2 ^ A + 1 + (2 ^ A * (5 * A + D + 9) + 1) := by
  have hF : ∀ v, (foldHiC δ n acc v).steps ≤ 2 ^ acc.length * (5 * acc.length + D + 6) + 1 :=
    fun v ↦ (sumRange_steps_le (B := 5 * acc.length + D + 5) fun w _ ↦ by
      have := hδ (v + 2 ^ (n - acc.length) * w)
      simp only [bind_steps, eqAtC, priced_steps]
      omega).trans (le_of_eq (by
        rw [show 5 * acc.length + D + 5 + 1 = 5 * acc.length + D + 6 from by omega]))
  have hall := all_steps_le (fun v ↦ (do
      let f ← foldHiC δ n acc v
      step (decide (f = 0)) : Counted Bool)) (2 ^ acc.length * (5 * acc.length + D + 6) + 2)
    (List.range (2 ^ (n - acc.length))) fun v _ ↦ by
      have := hF v
      simp only [bind_steps, step_steps]
      omega
  rw [List.length_range] at hall
  have hP : 2 ^ (n - acc.length) ≤ 2 ^ A := pow_le_pow_two (by omega)
  have hPQ : 2 ^ (n - acc.length) * 2 ^ acc.length ≤ 2 ^ A := by
    rw [← Nat.pow_add]; exact pow_le_pow_two (by omega)
  have hX : 5 * acc.length + D + 6 ≤ 5 * A + D + 6 := by omega
  have h1 : 2 ^ (n - acc.length) * (2 ^ acc.length * (5 * acc.length + D + 6) + 2 + 1) ≤
      2 ^ A * (5 * A + D + 6) + 3 * 2 ^ A := by
    rw [show 2 ^ acc.length * (5 * acc.length + D + 6) + 2 + 1 =
      2 ^ acc.length * (5 * acc.length + D + 6) + 3 from rfl, Nat.mul_add, ← Nat.mul_assoc]
    have := Nat.mul_le_mul hPQ hX
    have := Nat.mul_le_mul_right 3 hP
    omega
  simp only [zeroOnHiC, bind_steps, range_steps, range_val]
  have : 2 ^ A * (5 * A + D + 6) + 3 * 2 ^ A = 2 ^ A * (5 * A + D + 9) := by ring
  omega

theorem length_eraseDups_le {α : Type} [BEq α] : ∀ l : List α, l.eraseDups.length ≤ l.length
  | [] => le_refl _
  | a :: as => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have := length_eraseDups_le (as.filter fun b ↦ !b == a)
    have := List.length_filter_le (fun b ↦ !b == a) as
    omega
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_filter_le (fun b ↦ !b == a) as
  omega

section Holds

variable {I : M3Instance} {cell : CellReader I} {Rc : ℕ} (hR : ∀ c x, (cell c x).steps ≤ Rc)

include hR in
theorem holdsOnC_steps_le' (r : KeccakRegion I.toShape) {acc : List E} {A : ℕ}
    (ha : acc.length ≤ A) (hn : r.logSteps ≤ A) :
    (holdsOnC I cell r acc).steps ≤ holdsOnPrice Rc A A := by
  refine (forallFin_steps_le fun l ↦ zeroOnHiC_steps_le' (deltaC_steps_le hR r l) ha hn).trans ?_
  unfold holdsOnPrice
  have : 2 ^ A * (5 * A + (statePrice Rc + segmentPrice + Rc + 5) + 9) ≤
      2 ^ A * (5 * A + statePrice Rc + segmentPrice + Rc + 15) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

include hR in
theorem auxStageC_steps_le {A : ℕ} (hK : ∀ r ∈ I.keccak, r.logSteps ≤ A) {ch : List E}
    (hch : ch.length ≤ A) : (auxStageC I cell ch).steps ≤ auxStagePrice Rc A := by
  unfold auxStageC auxStagePrice
  split
  · simp only [step_steps]; omega
  · rename_i r h
    have hr := hK r (by simp [h])
    have ha : ((ch.drop (I.τmax - r.logSteps)).reverse).length ≤ A := by
      rw [List.length_reverse, List.length_drop]; omega
    have := holdsOnC_steps_le' hR r ha hr
    simp only [bind_steps, priced_steps, priced_val]
    omega

end Holds

/-! ## Sizes of the instance and of the bus phase's output -/

section Sizes

variable {I : M3Instance}

theorem B_le {Nc : ℕ} (hNc : ∀ j, (I.constraints j).length ≤ Nc) : I.B ≤ I.ntab * Nc := by
  unfold M3Instance.B
  calc ∑ j : I.SumcheckTables, (I.constraints j.1).length
      ≤ ∑ _j : I.SumcheckTables, Nc := Finset.sum_le_sum fun j _ ↦ hNc j.1
    _ = Fintype.card I.SumcheckTables * Nc := by simp
    _ ≤ I.ntab * Nc := Nat.mul_le_mul_right _ (by
        simpa using Fintype.card_subtype_le (fun j : Fin I.ntab ↦ I.SumcheckTable j))

theorem tableColumns_le {W : ℕ} (hW : ∀ j, I.width j ≤ W) : I.tableColumns ≤ I.ntab * W := by
  unfold M3Instance.tableColumns
  calc ∑ j : I.SumcheckTables, I.width j.1
      ≤ ∑ _j : I.SumcheckTables, W := Finset.sum_le_sum fun j _ ↦ hW j.1
    _ = Fintype.card I.SumcheckTables * W := by simp
    _ ≤ I.ntab * W := Nat.mul_le_mul_right _ (by
        simpa using Fintype.card_subtype_le (fun j : Fin I.ntab ↦ I.SumcheckTable j))

theorem busClaims_le : I.busClaims ≤ 16 * (2 * I.boundary.length) := by
  unfold M3Instance.busClaims M3Instance.boundaryColumns
  refine (length_eraseDups_le _).trans ?_
  rw [List.length_flatMap]
  have hs : ∀ s : Side, ((I.boundary.filter fun b ↦ decide (b.side = s)).flatMap fun b ↦
      b.coords.toList.filterMap Coord.committed?).length ≤ 16 * I.boundary.length := fun s ↦ by
    rw [List.length_flatMap]
    refine (list_sum_le (B := 16) fun b _ ↦ ?_).trans ?_
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · have := List.length_filter_le (fun b : BoundaryBlock I.toShape ↦ decide (b.side = s))
        I.boundary
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ this
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := hs .push
  have := hs .pull
  omega

theorem form_length_le (hd : 1 ≤ I.d) (w : E) (α : Fin 4 → E) (β : E) (j : Fin I.ntab) :
    ∀ src : Bus.Source I, (src.form hd w α β j).length ≤ 17
  | .boundary _ => by simp [Bus.Source.form]
  | .flush j' f => by
    dsimp only [Bus.Source.form]
    split
    · rename_i h
      subst h
      simp [Bus.flushForm]
    · simp
  | .count j' c => by
    dsimp only [Bus.Source.form]
    split
    · rename_i h
      subst h
      simp [Bus.countForm]
    · simp

theorem form_price_le (hd : 1 ≤ I.d) (w : E) (α : Fin 4 → E) (β : E) (j : Fin I.ntab) {Pf' : ℕ}
    (hPf : ∀ j (f : Fin (I.flushes j).length) k, polyPrice ((Bus.flushPolys j f).get k) ≤ Pf')
    (h1 : ∀ j, polyPrice (1 : CMvPolynomial (I.width j) K) ≤ Pf')
    (hX : ∀ j (c : Fin (I.width j)), polyPrice (CMvPolynomial.X c : CMvPolynomial (I.width j) K)
      ≤ Pf') :
    ∀ src : Bus.Source I, ∀ t ∈ src.form hd w α β j, polyPrice t.2.1 ≤ Pf'
  | .boundary _ => by simp [Bus.Source.form]
  | .flush j' f => by
    dsimp only [Bus.Source.form]
    split
    · rename_i h
      subst h
      intro t ht
      simp only [Bus.flushForm, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with rfl | ⟨i, rfl⟩
      · exact h1 j'
      · exact hPf j' f i
    · simp
  | .count j' c => by
    dsimp only [Bus.Source.form]
    split
    · rename_i h
      subst h
      intro t ht
      simp only [Bus.countForm, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      exact hX j' c
    · simp

theorem busOut_forms_length_le (hI : Bus.Conditions I) {S : ℕ} (hS : srcCount I ≤ S)
    (ℓ : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus) (vals : Vector E I.busClaims) (k : Fin 3)
    (j : I.SumcheckTables) : ((Bus.busOut hI ℓ vals).forms k j).length ≤ 17 * S := by
  show (Bus.forms hI k ℓ.1.2.1 ℓ.1.2.2 ℓ.2.1 j).length ≤ _
  unfold Bus.forms
  rw [List.length_flatMap]
  refine (list_sum_le (B := 17) fun b _ ↦ form_length_le _ _ _ _ _ _).trans ?_
  rw [List.length_finRange, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ ((blocks_n_le k).trans hS)

theorem busOut_forms_price_le (hI : Bus.Conditions I) {Pf' : ℕ}
    (hPf : ∀ j (f : Fin (I.flushes j).length) k, polyPrice ((Bus.flushPolys j f).get k) ≤ Pf')
    (h1 : ∀ j, polyPrice (1 : CMvPolynomial (I.width j) K) ≤ Pf')
    (hX : ∀ j (c : Fin (I.width j)), polyPrice (CMvPolynomial.X c : CMvPolynomial (I.width j) K)
      ≤ Pf')
    (ℓ : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus) (vals : Vector E I.busClaims) (k : Fin 3)
    (j : I.SumcheckTables) : ∀ t ∈ (Bus.busOut hI ℓ vals).forms k j, polyPrice t.2.1 ≤ Pf' := by
  intro t ht
  change t ∈ Bus.forms hI k ℓ.1.2.1 ℓ.1.2.2 ℓ.2.1 j at ht
  unfold Bus.forms at ht
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ht
  exact form_price_le _ _ _ _ _ hPf h1 hX _ t hb

end Sizes

/-! ## The relations -/

section Rels

variable {I : M3Instance} {cell : CellReader I} {Rc T W : ℕ}
  (hR : ∀ c x, (cell c x).steps ≤ Rc) (hT : ∀ j, 2 ^ I.τ j ≤ T) (hW : ∀ j, I.width j ≤ W)

include hR hT in
theorem claimHoldsC_steps_le (c : ColumnClaim I) :
    (claimHoldsC I cell c).steps ≤ claimPrice Rc T := by
  have hTc : 2 ^ I.κ c.col ≤ T := hT c.col.1
  have h1 : (ofFn (2 ^ I.κ c.col) (cell c.col)).steps ≤ T * (Rc + 1) + 1 :=
    (ofFn_steps_le fun x ↦ hR c.col x).trans (by gcongr)
  have h2 := eval₂MleC_steps_le (ofFn (2 ^ I.κ c.col) (cell c.col)).val (algebraMap K E) c.point
  have h3 := mlePrice_le_of_pow_le hTc
  simp only [claimHoldsC, bind_steps, step_steps]
  unfold claimPrice
  omega

include hR hT hW in
theorem formEvalC_steps_le {j : Fin I.ntab} (f : I.Form j) (z : Vector E (I.τ j)) {F Pf' : ℕ}
    (hF : f.length ≤ F) (hP : ∀ t ∈ f, polyPrice t.2.1 ≤ Pf') :
    (formEvalC I cell f z).steps ≤ formEvalPrice Rc T W F Pf' := by
  have h1 : (Counted.map (fun t ↦ (do
      let vt ← virtualTableC I cell j t.2.1
      let e ← evalMleValuesC vt z
      priced 1 (t.1 * e) : Counted E)) f).steps ≤
      F * (vtPrice Rc T W Pf' + (8 * T + 1) + 2) + 1 := by
    refine (map_steps_le _ (vtPrice Rc T W Pf' + (8 * T + 1) + 1) f fun t ht ↦ ?_).trans
      (by gcongr)
    have := virtualTableC_steps_le hR hT hW j (hP t ht)
    have := evalMleValuesC_steps_le (virtualTableC I cell j t.2.1).val z
    have := mlePrice_le_of_pow_le (hT j)
    simp only [bind_steps, priced_steps]
    omega
  simp only [formEvalC, bind_steps, priced_steps, map_val, List.length_map]
  unfold formEvalPrice
  omega

variable {Nc Pc : ℕ} (hNc : ∀ j, (I.constraints j).length ≤ Nc)
  (hPc : ∀ j, ∀ C ∈ I.constraints j, polyPrice C ≤ Pc)
  (hK : ∀ r ∈ I.keccak, 2 ^ r.logSteps ≤ T)

include hR hT hW hNc hPc hK in
theorem seamBusC_steps_le (s : I.Stmt × BusOut I) {F Pf' C : ℕ}
    (hF : ∀ k j, (s.2.forms k j).length ≤ F) (hP : ∀ k j, ∀ t ∈ s.2.forms k j, polyPrice t.2.1 ≤ Pf')
    (hC : I.busClaims ≤ C) :
    (seamBusC I cell s).steps ≤ seamPrice Rc T W I.ntab Nc Pc F Pf' C I.nLines := by
  have hlp : ∀ (j : I.SumcheckTables), (mLowPointC I s.2.point j).steps ≤ T + 1 := fun j ↦ by
    have := lt_of_pow_le (hT j.1)
    simp only [mLowPointC, priced_steps]
    omega
  have p1 : (forallFin I.ntab fun j ↦ if hj : I.SumcheckTable j then
      Counted.all (I.constraints j) fun C ↦ (do
        let t ← virtualTableC I cell j C
        let z ← mLowPointC I s.2.point ⟨j, hj⟩
        let e ← evalMleValuesC t z
        step (decide (e = 0)) : Counted Bool)
    else step true).steps ≤
      I.ntab * (Nc * (vtPrice Rc T W Pc + (T + 1) + (8 * T + 1) + 1 + 1) + 1 + 1) + 1 := by
    refine forallFin_steps_le fun j ↦ ?_
    split
    · rename_i hj
      refine (all_steps_le _ (vtPrice Rc T W Pc + (T + 1) + (8 * T + 1) + 1) _ fun C hC ↦ ?_).trans
        ?_
      · have := virtualTableC_steps_le hR hT hW j (hPc j C hC)
        have := hlp ⟨j, hj⟩
        have := evalMleValuesC_steps_le (virtualTableC I cell j C).val
          (mLowPointC I s.2.point ⟨j, hj⟩).val
        have := mlePrice_le_of_pow_le (hT j)
        simp only [bind_steps, step_steps]
        omega
      · have := hNc j
        gcongr
    · simp only [step_steps]; omega
  have p2 : (forallFin 3 fun side ↦ (do
      let sm ← sumFin I.ntab fun j ↦ if hj : I.SumcheckTable j then do
          let z ← mLowPointC I s.2.point ⟨j, hj⟩
          formEvalC I cell (s.2.forms side ⟨j, hj⟩) z
        else step 0
      step (decide (sm = s.2.totals side)) : Counted Bool)).steps ≤
      3 * ((I.ntab * ((T + 1) + formEvalPrice Rc T W F Pf' + 1) + 1) + 1 + 1) + 1 := by
    refine forallFin_steps_le
      (B := (I.ntab * ((T + 1) + formEvalPrice Rc T W F Pf' + 1) + 1) + 1) fun side ↦ ?_
    simp only [bind_steps, step_steps]
    refine Nat.add_le_add_right (sumFin_steps_le fun j ↦ ?_) 1
    split
    · rename_i hj
      have := hlp ⟨j, hj⟩
      have := formEvalC_steps_le hR hT hW (s.2.forms side ⟨j, hj⟩)
        (mLowPointC I s.2.point ⟨j, hj⟩).val (hF side ⟨j, hj⟩) (hP side ⟨j, hj⟩)
      simp only [bind_steps]
      omega
    · simp only [step_steps]; omega
  have p3 : (Counted.all s.2.columns.toList (claimHoldsC I cell)).steps ≤
      C * (claimPrice Rc T + 1) + 1 :=
    (all_steps_le _ _ _ fun c _ ↦ claimHoldsC_steps_le hR hT c).trans (by
      rw [Vector.length_toList]; gcongr)
  have p4 := publicLinesHoldC_steps_le hR (cell := cell) s.1
  have p5 := auxC_steps_le hR hK (cell := cell)
  unfold seamBusC
  refine ((andC_steps_le _ _).trans (Nat.add_le_add_right (Nat.add_le_add p1
    ((andC_steps_le _ _).trans (Nat.add_le_add_right (Nat.add_le_add p2
      ((andC_steps_le _ _).trans (Nat.add_le_add_right (Nat.add_le_add p3
        ((andC_steps_le _ _).trans (Nat.add_le_add_right (Nat.add_le_add p4 p5) _))) _))) _))) _)).trans
    ?_
  unfold seamPrice
  omega

/-! ## The table sumcheck -/

variable {MB : ℕ} (hτ : I.τmax ≤ MB)

include hR hT hτ in
theorem tableColC_steps_le (k : Fin I.tableColumns) :
    (tableColC I cell k).steps ≤ tableColPrice Rc T MB I.ntab := by
  have hk := ((columnPos I).symm k)
  have h1 : (ofFn (2 ^ I.κ ⟨((columnPos I).symm k).1.1, ((columnPos I).symm k).2⟩)
      (cell ⟨((columnPos I).symm k).1.1, ((columnPos I).symm k).2⟩)).steps ≤ T * (Rc + 1) + 1 :=
    (ofFn_steps_le fun x ↦ hR _ x).trans (by have := hT ((columnPos I).symm k).1.1; gcongr)
  have h2 := pow_le_pow_two hτ
  simp only [tableColC, bind_steps, priced_steps, priced_val]
  unfold tableColPrice
  omega

theorem formAtC_steps_le {j : Fin I.ntab} (f : I.Form j) (e : Fin (I.width j) → E) {F Pf' : ℕ}
    (hF : f.length ≤ F) (hP : ∀ t ∈ f, polyPrice t.2.1 ≤ Pf') :
    (formAtC I f e).steps ≤ formAtPrice F Pf' := by
  have h1 : (Counted.map (fun p ↦ (do
      let v ← eval₂C (algebraMap K E) e p.2.1
      priced 1 (p.1 * v) : Counted E)) f).steps ≤ F * (Pf' + 2) + 1 :=
    (map_steps_le _ (Pf' + 1) f fun t ht ↦ by
      have := (eval₂C_steps_le (algebraMap K E) e t.2.1).trans (hP t ht)
      simp only [bind_steps, priced_steps]
      omega).trans (by gcongr)
  simp only [formAtC, bind_steps, priced_steps, map_val, List.length_map]
  unfold formAtPrice
  omega

include hNc hPc in
theorem rowValueC_steps_le (x : TableSumcheck.Data I) (t : I.SumcheckTables)
    (e : Fin (I.width t.1) → E) {F Pf' : ℕ} (hF : ∀ k, (x.1.2.forms k t).length ≤ F)
    (hP : ∀ k, ∀ p ∈ x.1.2.forms k t, polyPrice p.2.1 ≤ Pf') :
    (rowValueC I x t e).steps ≤ rowValuePrice I.ntab Nc Pc F Pf' := by
  have hB := B_le hNc
  have h1 : (sumFin (I.constraints t.1).length fun i ↦ (do
      let pos ← priced (I.ntab + 2) (constraintPos I ⟨t, i⟩ : ℕ)
      let pw ← Counted.pow x.2 pos
      let ev ← eval₂C (algebraMap K E) e (I.constraints t.1)[i]
      priced 1 (pw * ev) : Counted E)).steps ≤
      Nc * ((I.ntab + 2) + (2 * (I.ntab * Nc) + 3) + Pc + 1 + 1) + 1 := by
    refine (sumFin_steps_le fun i ↦ ?_).trans (by have := hNc t.1; gcongr)
    have hpos : (constraintPos I ⟨t, i⟩ : ℕ) < I.B := (constraintPos I ⟨t, i⟩).isLt
    have := (pow_steps_le x.2 (constraintPos I ⟨t, i⟩ : ℕ)).trans (powPrice_le_two_mul _)
    have := (eval₂C_steps_le (algebraMap K E) e (I.constraints t.1)[i]).trans
      (hPc t.1 _ (List.getElem_mem _))
    simp only [bind_steps, priced_steps, priced_val]
    omega
  have h2 : (sumFin 3 fun s ↦ (do
      let pw ← Counted.pow x.2 (I.B + s.val)
      let fa ← formAtC I (x.1.2.forms s t) e
      priced 1 (pw * fa) : Counted E)).steps ≤
      3 * ((2 * (I.ntab * Nc + 2) + 3) + formAtPrice F Pf' + 1 + 1) + 1 := by
    refine sumFin_steps_le fun s ↦ ?_
    have := (pow_steps_le x.2 (I.B + s.val)).trans (powPrice_le_two_mul _)
    have := formAtC_steps_le (x.1.2.forms s t) e (hF s) (hP s)
    have := s.isLt
    simp only [bind_steps, priced_steps]
    omega
  simp only [rowValueC, bind_steps, priced_steps, priced_val]
  unfold rowValuePrice
  omega

include hW hNc hPc hτ in
theorem formulaC_steps_le (x : TableSumcheck.Data I) (z : Vector E I.τmax)
    (v : Vector E I.tableColumns) {F Pf' : ℕ} (hF : ∀ k t, (x.1.2.forms k t).length ≤ F)
    (hP : ∀ k t, ∀ p ∈ x.1.2.forms k t, polyPrice p.2.1 ≤ Pf') :
    (formulaC I x z v).steps ≤ formulaPrice W MB I.ntab Nc Pc F Pf' := by
  refine sumFin_steps_le fun j ↦ ?_
  split
  · rename_i hj
    have h1 : (ofFn (I.width j) fun i ↦ (do
        let pos ← priced (I.ntab + 2) (columnPos I ⟨⟨j, hj⟩, i⟩)
        step v[pos] : Counted E)).steps ≤ W * ((I.ntab + 2) + 1 + 1) + 1 :=
      (ofFn_steps_le (B := (I.ntab + 2) + 1) fun i ↦ by
        simp only [bind_steps, priced_steps, step_steps]; omega).trans (by
          have := hW j; gcongr)
    have key : ∀ (E' : Counted (Vector E (I.width j))), E'.steps ≤ W * ((I.ntab + 2) + 1 + 1) + 1 →
        (do
          let pw ← priced (8 * I.τmax + 1) (prodWeight (tableWeights I x.1.2.point ⟨j, hj⟩) z)
          let e ← E'
          let rv ← rowValueC I x ⟨j, hj⟩ fun i ↦ e.get i
          priced 1 (pw * rv) : Counted E).steps ≤
        (8 * MB + 1) + (W * ((I.ntab + 2) + 1 + 1) + 1) + rowValuePrice I.ntab Nc Pc F Pf' + 1 :=
      fun E' hE' ↦ by
        simp only [bind_steps, priced_steps]
        refine le_trans (Nat.add_le_add (show 8 * I.τmax + 1 ≤ 8 * MB + 1 by omega)
          (Nat.add_le_add hE' (Nat.add_le_add_right
            (rowValueC_steps_le hNc hPc x _ _ (hF · _) (hP · _)) 1))) ?_
        omega
    exact key _ h1
  · simp only [step_steps]; omega

theorem weightedCubeSumC_steps_le {k : ℕ} (hk : k ≤ MB) (w : Fin k → E × E)
    {g : Vector E k → Counted E} {G : ℕ} (hg : ∀ y, (g y).steps ≤ G) :
    (weightedCubeSumC w g).steps ≤ 2 ^ MB * ((2 * MB + 1) + (MB + 1) + G + 1 + 1) + 1 := by
  refine (sumFin_steps_le (B := (2 * MB + 1) + (MB + 1) + G + 1) fun x ↦ ?_).trans ?_
  · have := hg (boolVec x)
    simp only [bind_steps, priced_steps, priced_val]
    omega
  · have := pow_le_pow_two hk
    gcongr

include hR hT hW hNc hPc hτ in
theorem tableClaimC_steps_le (x : TableSumcheck.Data I) (j : ℕ) (c : Vector E j) {F Pf' TC : ℕ}
    (hF : ∀ k t, (x.1.2.forms k t).length ≤ F)
    (hP : ∀ k t, ∀ p ∈ x.1.2.forms k t, polyPrice p.2.1 ≤ Pf') (hTC : I.tableColumns ≤ TC) :
    (tableClaimC I cell x j c).steps ≤ tableClaimPrice Rc T W MB I.ntab Nc Pc F Pf' TC := by
  unfold tableClaimC
  split
  · rename_i hj
    have h1 : (fnC I.tableColumns (tableColC I cell)).steps ≤
        TC * (tableColPrice Rc T MB I.ntab + 1) + 1 :=
      (fnC_steps_le fun k ↦ tableColC_steps_le hR hT hτ k).trans (by gcongr)
    have h2 := weightedCubeSumC_steps_le (show I.τmax - j ≤ MB by omega)
      (fun _ ↦ ((1 : E), (1 : E)))
      (G := (MB + 1) + (TC * (mlePrice MB + 1) + 1) + formulaPrice W MB I.ntab Nc Pc F Pf')
      (g := fun z ↦ do
        let p ← priced (I.τmax + 1) (Sumcheck.point hj c z)
        let vs ← ofFn I.tableColumns fun k ↦
          evalMleValuesC ((fnC I.tableColumns (tableColC I cell)).val k) p
        formulaC I x p vs) fun z ↦ by
        have h3 : (ofFn I.tableColumns fun k ↦ evalMleValuesC
            ((fnC I.tableColumns (tableColC I cell)).val k)
            (priced (I.τmax + 1) (Sumcheck.point hj c z)).val).steps ≤
            TC * (mlePrice MB + 1) + 1 :=
          (ofFn_steps_le fun k ↦ (evalMleValuesC_steps_le _ _).trans (mlePrice_mono hτ)).trans
            (by gcongr)
        have h4 := formulaC_steps_le hW hNc hPc hτ x (priced (I.τmax + 1) (Sumcheck.point hj c z)).val
          (ofFn I.tableColumns fun k ↦ evalMleValuesC
            ((fnC I.tableColumns (tableColC I cell)).val k)
            (priced (I.τmax + 1) (Sumcheck.point hj c z)).val).val hF hP
        simp only [bind_steps, priced_steps]
        omega
    simp only [bind_steps]
    unfold tableClaimPrice
    omega
  · simp only [step_steps]; unfold tableClaimPrice; omega

include hR hT hW hNc hPc hτ in
theorem tableRelC_steps_le (j : ℕ) (x : SumcheckRound.Stmt (TableSumcheck.Data I) E j)
    {F Pf' C TC A : ℕ} (hF : ∀ k t, (x.1.1.2.forms k t).length ≤ F)
    (hP : ∀ k t, ∀ p ∈ x.1.1.2.forms k t, polyPrice p.2.1 ≤ Pf') (hC : I.busClaims ≤ C)
    (hTC : I.tableColumns ≤ TC) (hA : ∀ r ∈ I.keccak, r.logSteps ≤ A) (hj : j ≤ A) :
    (tableRelC I cell j x).steps ≤ tableRelPrice Rc T W MB I.ntab Nc Pc F Pf' C TC I.nLines A := by
  have p1 : (Counted.all x.1.1.2.columns.toList (claimHoldsC I cell)).steps ≤
      C * (claimPrice Rc T + 1) + 1 :=
    (all_steps_le _ _ _ fun c _ ↦ claimHoldsC_steps_le hR hT c).trans (by
      rw [Vector.length_toList]; gcongr)
  have p2 := publicLinesHoldC_steps_le hR (cell := cell) x.1.1.1
  have p3 := auxStageC_steps_le hR hA (ch := x.2.1.toList) (by rw [Vector.length_toList]; exact hj)
  have p4 := tableClaimC_steps_le hR hT hW hNc hPc hτ x.1 j x.2.1 hF hP hTC
  have p5 : (do
      let cl ← tableClaimC I cell x.1 j x.2.1
      step (decide (x.2.2 = cl)) : Counted Bool).steps ≤
      tableClaimPrice Rc T W MB I.ntab Nc Pc F Pf' TC + 1 := by
    simp only [bind_steps, step_steps]; omega
  unfold tableRelC
  refine ((andC_steps_le _ _).trans (Nat.add_le_add_right (Nat.add_le_add
    ((andC_steps_le _ _).trans (Nat.add_le_add_right (Nat.add_le_add
      ((andC_steps_le _ _).trans (Nat.add_le_add_right (Nat.add_le_add p1 p2) _)) p3) _)) p5) _)).trans
    ?_
  unfold tableRelPrice
  omega

end Rels

end
end Recursion.Steps
