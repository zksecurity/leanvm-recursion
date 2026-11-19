/-
  Recursion.Count.Rel.M3Cost

  The counted `M3Holds` within its price.
-/

module

public import Recursion.Count.Rel.M3
public import Mathlib.Tactic.GCongr

/-!
# `M3Holds`, counted: steps

For a reader of at most `Rc` steps a cell and an instance within the sizes of
`RecursionStatement/Count/Rel/M3.lean`'s prices, each counted clause is within its price
(`rowC_steps_le`, …, `auxC_steps_le`), and `m3HoldsC` within `m3Price` (`m3HoldsC_steps_le`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol CPoly CompPoly Recursion.Counted

@[expose] public section

theorem isPermC_steps_le {α : Type} [BEq α] (w L : ℕ) :
    ∀ (l₁ l₂ : List α), l₂.length ≤ L →
      (isPermC w l₁ l₂).steps ≤ l₁.length * (2 * (w * L + 1) + 1) + 1
  | [], _, _ => by simp [isPermC]
  | a :: l₁, l₂, h => by
    have hw : w * l₂.length ≤ w * L := Nat.mul_le_mul_left _ h
    simp only [isPermC, bind_steps, priced_steps, priced_val, List.length_cons]
    cases hc : l₂.contains a
    · simp only [Bool.false_eq_true, ↓reduceIte, step_steps]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have ih := isPermC_steps_le w L l₁ (l₂.erase a) (List.length_erase_le.trans h)
      simp only [↓reduceIte, bind_steps, priced_steps, priced_val]
      rw [Nat.add_mul, Nat.one_mul]
      omega

variable {I : M3Instance} {cell : CellReader I} {Rc T W : ℕ}
  (hR : ∀ c x, (cell c x).steps ≤ Rc) (hT : ∀ j, 2 ^ I.τ j ≤ T) (hW : ∀ j, I.width j ≤ W)

include hR hW in
theorem rowC_steps_le (j : Fin I.ntab) (x : Fin (2 ^ I.τ j)) :
    (rowC I cell j x).steps ≤ rowPrice Rc W :=
  (ofFn_steps_le fun _ ↦ hR _ _).trans (by unfold rowPrice; gcongr; exact hW j)

include hR hT hW in
theorem constraintsVanishC_steps_le {Nc Pc : ℕ} (hNc : ∀ j, (I.constraints j).length ≤ Nc)
    (hPc : ∀ j, ∀ C ∈ I.constraints j, polyPrice C ≤ Pc) :
    (constraintsVanishC I cell).steps ≤ constraintsPrice Rc T W I.ntab Nc Pc := by
  refine (forallFin_steps_le (B := Nc * (T * (rowPrice Rc W + Pc + 2) + 2) + 1)
    fun j ↦ ?_).trans (le_refl _)
  refine (all_steps_le _ (T * (rowPrice Rc W + Pc + 2) + 1) _ fun C hC ↦ ?_).trans ?_
  · refine (forallFin_steps_le (B := rowPrice Rc W + Pc + 1) fun x ↦ ?_).trans ?_
    · have h1 := rowC_steps_le hR hW j x
      have h2 := eval₂C_steps_le (RingHom.id K) (fun i ↦ (rowC I cell j x).val.get i) C
      have h3 := hPc j C hC
      simp only [bind_steps, step_steps, evalAtC]
      omega
    · have := hT j
      gcongr
  · have := hNc j
    gcongr

include hT in
theorem executedC_steps_le (j : Fin I.ntab) : (executedC I j).steps ≤ 3 * T + 2 := by
  have h1 := filter_steps_le (fun x : Fin (2 ^ I.τ j) ↦ step (decide (x.val < I.rows j))) 1
    (List.finRange (2 ^ I.τ j)) fun _ _ ↦ le_refl _
  rw [List.length_finRange] at h1
  have := hT j
  simp only [executedC, bind_steps, priced_steps, priced_val]
  omega

include hT in
theorem executedC_length_le (j : Fin I.ntab) : (executedC I j).val.length ≤ T := by
  have := length_filter_val_le (fun x : Fin (2 ^ I.τ j) ↦ step (decide (x.val < I.rows j)))
    (List.finRange (2 ^ I.τ j))
  rw [List.length_finRange] at this
  exact this.trans (hT j)

include hR hT hW in
theorem flushTuplesC_steps_le {Nf Pf : ℕ} (hNf : ∀ j, (I.flushes j).length ≤ Nf)
    (hPf : ∀ j, ∀ f ∈ I.flushes j, ∀ k, polyPrice (f.2.get k) ≤ Pf) (s : Side) :
    (flushTuplesC I cell s).steps ≤ flushTuplesPrice Rc T W I.ntab Nf Pf ∧
      (flushTuplesC I cell s).val.length ≤ I.ntab * (Nf * T) := by
  have hpart : ∀ j, (do
      let fs ← Counted.filter (fun f ↦ step (decide (f.1 = s))) (I.flushes j)
      let ex ← executedC I j
      flatMap (fun f ↦ Counted.map (fun x ↦ do
          let r ← rowC I cell j x
          ofFn 16 fun k ↦ evalAtC (f.2.get k) r) ex) fs : Counted (List (Vector K 16))).steps ≤
        flushPartPrice Rc T W Nf Pf ∧ (do
      let fs ← Counted.filter (fun f ↦ step (decide (f.1 = s))) (I.flushes j)
      let ex ← executedC I j
      flatMap (fun f ↦ Counted.map (fun x ↦ do
          let r ← rowC I cell j x
          ofFn 16 fun k ↦ evalAtC (f.2.get k) r) ex) fs : Counted (List (Vector K 16))).val.length ≤
        Nf * T := by
    intro j
    have hfs := filter_steps_le (fun f : Side × Vector (CMvPolynomial (I.width j) K) 16 ↦
      step (decide (f.1 = s))) 1 (I.flushes j) fun _ _ ↦ le_refl _
    have hfl := length_filter_val_le (fun f : Side × Vector (CMvPolynomial (I.width j) K) 16 ↦
      step (decide (f.1 = s))) (I.flushes j)
    have hex := executedC_steps_le hT (I := I) j
    have hexl := executedC_length_le hT (I := I) j
    have hN := hNf j
    have hinner : ∀ f ∈ (Counted.filter (fun f ↦ step (decide (f.1 = s))) (I.flushes j)).val,
        (Counted.map (fun x ↦ do
          let r ← rowC I cell j x
          ofFn 16 fun k ↦ evalAtC (f.2.get k) r) (executedC I j).val).steps ≤
            T * (rowPrice Rc W + 16 * (Pf + 1) + 3) + 1 ∧
        (Counted.map (fun x ↦ do
          let r ← rowC I cell j x
          ofFn 16 fun k ↦ evalAtC (f.2.get k) r) (executedC I j).val).val.length ≤ T := by
      intro f hf
      rw [filter_val] at hf
      have hf' := (List.mem_filter.mp hf).1
      refine ⟨(map_steps_le _ (rowPrice Rc W + 16 * (Pf + 1) + 2) _ fun x _ ↦ ?_).trans ?_, ?_⟩
      · have h1 := rowC_steps_le hR hW j x
        have h2 : (ofFn 16 fun k ↦ evalAtC (f.2.get k) (rowC I cell j x).val).steps ≤
            16 * (Pf + 1) + 1 := ofFn_steps_le fun k ↦
          (eval₂C_steps_le _ _ _).trans (hPf j f hf' k)
        simp only [bind_steps]
        omega
      · gcongr
      · rw [map_val, List.length_map]; exact hexl
    have hfm := flatMap_steps_le (l := (Counted.filter (fun f ↦ step (decide (f.1 = s)))
      (I.flushes j)).val) hinner
    have hfml := flatMap_length_le (l := (Counted.filter (fun f ↦ step (decide (f.1 = s)))
      (I.flushes j)).val) (L := T) fun f hf ↦ (hinner f hf).2
    simp only [bind_steps, bind_val]
    refine ⟨?_, hfml.trans (by gcongr; omega)⟩
    unfold flushPartPrice
    have : (Counted.filter (fun f ↦ step (decide (f.1 = s))) (I.flushes j)).val.length *
        (T * (rowPrice Rc W + 16 * (Pf + 1) + 3) + 1 + T + 1) ≤
        Nf * (T * (rowPrice Rc W + 16 * (Pf + 1) + 3) + 1 + T + 1) :=
      Nat.mul_le_mul_right _ (hfl.trans hN)
    have : (I.flushes j).length * (1 + 1) ≤ Nf * 2 := Nat.mul_le_mul hN (le_refl _)
    omega
  refine ⟨(flatMap_steps_le fun j _ ↦ hpart j).trans ?_, ?_⟩
  · rw [List.length_finRange]
    unfold flushTuplesPrice
    omega
  · refine (flatMap_length_le fun j _ ↦ (hpart j).2).trans ?_
    rw [List.length_finRange]

include hR in
theorem boundaryTuplesC_steps_le {Nb : ℕ} {bd : List (BoundaryBlock I.toShape)}
    (hNb : bd.length ≤ Nb) (hbT : ∀ b ∈ bd, 2 ^ b.κ ≤ T) (s : Side) :
    (boundaryTuplesC I cell bd s).steps ≤ boundaryTuplesPrice Rc T Nb ∧
      (boundaryTuplesC I cell bd s).val.length ≤ Nb * T := by
  have hbs := filter_steps_le (fun b : BoundaryBlock I.toShape ↦ step (decide (b.side = s))) 1 bd
    fun _ _ ↦ le_refl _
  have hbl := length_filter_val_le (fun b : BoundaryBlock I.toShape ↦ step (decide (b.side = s)))
    bd
  have hco : ∀ {κ : ℕ} (co : Coord I.toShape κ) (x : Fin (2 ^ κ)),
      (coordCellC I cell co x).steps ≤ Rc + 1 := by
    intro κ co x
    cases co with
    | const c => simp only [coordCellC, step_steps]; omega
    | known col => simp only [coordCellC, step_steps]; omega
    | committed c h =>
      have := hR c (Fin.cast (congrArg (2 ^ ·) h.symm) x)
      simp only [coordCellC]
      omega
  have hpart : ∀ b ∈ (Counted.filter (fun b ↦ step (decide (b.side = s))) bd).val,
      (do
        let xs ← priced (2 ^ b.κ + 1) (List.finRange (2 ^ b.κ))
        Counted.map (fun x ↦ ofFn 16 fun k ↦ coordCellC I cell (b.coords.get k) x) xs :
          Counted (List (Vector K 16))).steps ≤ T + 1 + (T * (16 * (Rc + 2) + 2) + 1) ∧
      (do
        let xs ← priced (2 ^ b.κ + 1) (List.finRange (2 ^ b.κ))
        Counted.map (fun x ↦ ofFn 16 fun k ↦ coordCellC I cell (b.coords.get k) x) xs :
          Counted (List (Vector K 16))).val.length ≤ T := by
    intro b hb
    rw [filter_val] at hb
    have hT' := hbT b (List.mem_filter.mp hb).1
    have hm := map_steps_le (fun x ↦ ofFn 16 fun k ↦ coordCellC I cell (b.coords.get k) x)
      (16 * (Rc + 2) + 1) (List.finRange (2 ^ b.κ)) fun x _ ↦
        (ofFn_steps_le fun k ↦ hco _ x).trans (le_refl _)
    rw [List.length_finRange] at hm
    simp only [bind_steps, priced_steps, priced_val, bind_val, map_val, List.length_map,
      List.length_finRange]
    refine ⟨?_, hT'⟩
    have : 2 ^ b.κ * (16 * (Rc + 2) + 1 + 1) ≤ T * (16 * (Rc + 2) + 2) :=
      Nat.mul_le_mul_right _ hT'
    omega
  have hfm := flatMap_steps_le hpart
  have hfl := flatMap_length_le fun b hb ↦ (hpart b hb).2
  simp only [boundaryTuplesC, bind_steps, bind_val]
  refine ⟨?_, hfl.trans (Nat.mul_le_mul_right _ (hbl.trans hNb))⟩
  unfold boundaryTuplesPrice
  have : (Counted.filter (fun b ↦ step (decide (b.side = s))) bd).val.length *
      (T + 1 + (T * (16 * (Rc + 2) + 2) + 1) + T + 1) ≤
      Nb * (T + 1 + (T * (16 * (Rc + 2) + 2) + 1) + T + 1) :=
    Nat.mul_le_mul_right _ (hbl.trans hNb)
  have : bd.length * (1 + 1) ≤ Nb * 2 := Nat.mul_le_mul hNb (le_refl _)
  omega

include hR hT hW in
theorem tuplesC_steps_le {Nf Pf Nb : ℕ} (hNf : ∀ j, (I.flushes j).length ≤ Nf)
    (hPf : ∀ j, ∀ f ∈ I.flushes j, ∀ k, polyPrice (f.2.get k) ≤ Pf)
    {bd : List (BoundaryBlock I.toShape)} (hNb : bd.length ≤ Nb) (hbT : ∀ b ∈ bd, 2 ^ b.κ ≤ T)
    (s : Side) :
    (tuplesC I cell bd s).steps ≤ tuplesPrice Rc T W I.ntab Nf Pf Nb ∧
      (tuplesC I cell bd s).val.length ≤ tuplesLen T I.ntab Nf Nb := by
  obtain ⟨h1, h1l⟩ := flushTuplesC_steps_le hR hT hW hNf hPf s
  obtain ⟨h2, h2l⟩ := boundaryTuplesC_steps_le hR hNb hbT (cell := cell) s
  simp only [tuplesC, bind_steps, bind_val, append_steps, append_val, List.length_append]
  unfold tuplesPrice tuplesLen
  omega

include hR hT hW in
theorem balancedC_steps_le {Nf Pf Nb : ℕ} (hNf : ∀ j, (I.flushes j).length ≤ Nf)
    (hPf : ∀ j, ∀ f ∈ I.flushes j, ∀ k, polyPrice (f.2.get k) ≤ Pf)
    {bd : List (BoundaryBlock I.toShape)} (hNb : bd.length ≤ Nb) (hbT : ∀ b ∈ bd, 2 ^ b.κ ≤ T) :
    (balancedC I cell bd).steps ≤ balancedPrice Rc T W I.ntab Nf Pf Nb := by
  obtain ⟨h1, h1l⟩ := tuplesC_steps_le hR hT hW hNf hPf hNb hbT .push
  obtain ⟨h2, h2l⟩ := tuplesC_steps_le hR hT hW hNf hPf hNb hbT .pull
  have h3 := isPermC_steps_le 17 (tuplesLen T I.ntab Nf Nb) (tuplesC I cell bd .push).val
    (tuplesC I cell bd .pull).val h2l
  have h4 : (tuplesC I cell bd .push).val.length * (2 * (17 * tuplesLen T I.ntab Nf Nb + 1) + 1) ≤
      tuplesLen T I.ntab Nf Nb * (2 * (17 * tuplesLen T I.ntab Nf Nb + 1) + 1) :=
    Nat.mul_le_mul_right _ h1l
  simp only [balancedC, bind_steps]
  unfold balancedPrice permPrice
  omega

include hR hT in
theorem countsNonzeroC_steps_le {Nk : ℕ} (hNk : ∀ j, (I.counts j).length ≤ Nk) :
    (countsNonzeroC I cell).steps ≤ countsPrice Rc T I.ntab Nk := by
  refine (forallFin_steps_le (B := Nk * (T * (Rc + 3) + 2) + 1) fun j ↦ ?_).trans (le_refl _)
  refine (all_steps_le _ (T * (Rc + 3) + 1) _ fun i _ ↦ ?_).trans ?_
  · refine (forallFin_steps_le (B := Rc + 2) fun x ↦ ?_).trans ?_
    · simp only [bind_steps, tick_steps]
      split
      · have := hR ⟨j, i⟩ x
        simp only [bind_steps, step_steps]
        omega
      · simp only [step_steps]; omega
    · have := hT j
      gcongr
  · have := hNk j
    gcongr

include hR in
theorem publicLinesHoldC_steps_le (input : I.Stmt) :
    (publicLinesHoldC I cell input).steps ≤ linesPrice Rc I.nLines := by
  have h := all_steps_le (fun l : PublicLine I.toShape ↦ (do
    let a ← cell l.col ⟨0, Nat.two_pow_pos _⟩
    let b ← cell l.col ⟨1, Nat.one_lt_two_pow l.pos.ne'⟩
    step (decide (a = l.cell0 ∧ b = l.cell1)) : Counted Bool)) (2 * Rc + 2)
    (I.publicLines input).toList fun l _ ↦ by
      have := hR l.col ⟨0, Nat.two_pow_pos _⟩
      have := hR l.col ⟨1, Nat.one_lt_two_pow l.pos.ne'⟩
      simp only [bind_steps, step_steps]
      omega
  rw [Vector.length_toList, show 2 * Rc + 2 + 1 = 2 * Rc + 3 by omega] at h
  simp only [publicLinesHoldC, bind_steps, priced_steps, priced_val]
  unfold linesPrice
  omega

include hR in
theorem stateC_steps_le (r : KeccakRegion I.toShape) (base : ℕ) (x : Fin (2 ^ r.logSteps)) :
    (stateC I cell r base x).steps ≤ statePrice Rc := by
  refine (ofFn_steps_le (B := Rc + 2) fun l ↦ ?_).trans (by unfold statePrice; omega)
  simp only [bind_steps, step_steps, wordC]
  split
  · have := hR r.col ⟨_, ‹_›⟩; omega
  · simp only [step_steps]; omega

include hR in
theorem auxC_steps_le (hK : ∀ r ∈ I.keccak, 2 ^ r.logSteps ≤ T) :
    (auxC I cell).steps ≤ auxPrice Rc T := by
  unfold auxC
  split
  · simp only [step_steps]; unfold auxPrice; omega
  · rename_i r h
    have hr := hK r (by simp [h])
    refine (forallFin_steps_le (B := 2 * statePrice Rc + segmentPrice + 26) fun x ↦ ?_).trans ?_
    · have h1 := stateC_steps_le hR r 25 x
      have h2 := stateC_steps_le hR r 0 x
      simp only [segTestC, bind_steps, keccakSegmentC, priced_steps]
      omega
    · unfold auxPrice
      have : 2 ^ r.logSteps * (2 * statePrice Rc + segmentPrice + 26 + 1) ≤
          T * (2 * statePrice Rc + segmentPrice + 27) := Nat.mul_le_mul_right _ hr
      omega

include hR hT hW in
/-- **The counted `M3Holds` within `m3Price`.** -/
theorem m3HoldsC_steps_le {Nc Pc Nf Pf Nk Nb : ℕ} (hNc : ∀ j, (I.constraints j).length ≤ Nc)
    (hPc : ∀ j, ∀ C ∈ I.constraints j, polyPrice C ≤ Pc) (hNf : ∀ j, (I.flushes j).length ≤ Nf)
    (hPf : ∀ j, ∀ f ∈ I.flushes j, ∀ k, polyPrice (f.2.get k) ≤ Pf)
    (hNk : ∀ j, (I.counts j).length ≤ Nk)
    {bd : List (BoundaryBlock I.toShape)} (hNb : bd.length ≤ Nb) (hbT : ∀ b ∈ bd, 2 ^ b.κ ≤ T)
    (hK : ∀ r ∈ I.keccak, 2 ^ r.logSteps ≤ T) (input : I.Stmt) :
    (m3HoldsC I cell bd input).steps ≤ m3Price Rc T W I.ntab Nc Pc Nf Pf Nk Nb I.nLines := by
  have h1 := constraintsVanishC_steps_le hR hT hW hNc hPc
  have h2 := balancedC_steps_le hR hT hW hNf hPf hNb hbT
  have h3 := countsNonzeroC_steps_le hR hT hNk
  have h4 := publicLinesHoldC_steps_le hR input
  have h5 := auxC_steps_le hR hK
  have a1 := andC_steps_le (publicLinesHoldC I cell input) (auxC I cell)
  have a2 := andC_steps_le (countsNonzeroC I cell)
    (andC (publicLinesHoldC I cell input) (auxC I cell))
  have a3 := andC_steps_le (balancedC I cell bd)
    (andC (countsNonzeroC I cell) (andC (publicLinesHoldC I cell input) (auxC I cell)))
  have a4 := andC_steps_le (constraintsVanishC I cell) (andC (balancedC I cell bd)
    (andC (countsNonzeroC I cell) (andC (publicLinesHoldC I cell input) (auxC I cell))))
  unfold m3HoldsC m3Price
  omega

end
end Recursion.Steps
