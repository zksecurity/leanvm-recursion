/-
  Recursion.Count.Rel.LeanIsaCost

  The counted leanISA reader, boundary blocks and `M3Holds` within their prices.
-/

module

public import Recursion.Count.Rel.LeanIsa
public import Recursion.Count.Rel.M3Cost
public import Recursion.Count.Rel.LeanIsaTables

/-!
# The leanISA stack, counted: steps

At sizes whose stack has at most `30` variables, every table has at most `2^30` rows
(`height_le_μ`, every table having a committed column), a cell is read within `cellPrice`
(`leanIsaCellC_steps_le`), the boundary blocks are built within `boundaryBuildPrice`
(`boundaryC_steps_le`), and `M3Holds` on a leanISA stack is decided within `m3LeanIsaPrice`
(`m3HoldsLeanIsaC_steps_le`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.LeanIsa CPoly CompPoly Recursion.Counted

@[expose] public section

theorem le_foldl_max_init : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init
  | [], _ => le_refl _
  | a :: l, init => (le_max_left init a).trans (le_foldl_max_init l (max init a))

theorem le_foldl_max : ∀ {l : List ℕ} {a : ℕ} (init : ℕ), a ∈ l → a ≤ l.foldl max init
  | b :: l, a, init, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (le_max_right init a).trans (le_foldl_max_init l _)
    · exact le_foldl_max (max init b) h

theorem constraint_price_le (j : Fin 9) {C : CMvPolynomial (width j) K} (hC : C ∈ constraints j) :
    polyPrice C ≤ leanIsaConstraintMax := by
  unfold leanIsaConstraintMax
  exact (le_foldl_max 0 (List.mem_map.mpr ⟨C, hC, rfl⟩)).trans
    (le_foldl_max 0 (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

theorem flush_price_le (j : Fin 9) {f : Side × Vector (CMvPolynomial (width j) K) 16}
    (hf : f ∈ flushes j) (k : Fin 16) : polyPrice (f.2.get k) ≤ leanIsaFlushMax := by
  unfold leanIsaFlushMax
  exact ((le_foldl_max 0 (List.mem_map.mpr ⟨f.2.get k, by simp [Vector.get], rfl⟩)).trans
    (le_foldl_max 0 (List.mem_map.mpr ⟨f, hf, rfl⟩))).trans
      (le_foldl_max 0 (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

theorem powPrice_le_two_mul (e : ℕ) : powPrice e ≤ 2 * e + 3 := by
  have := Nat.log_le_self 2 e
  unfold powPrice
  omega

theorem powPrice_lt_pow {κ i : ℕ} (hi : i < 2 ^ κ) : powPrice i ≤ 2 * κ + 3 := by
  unfold powPrice
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp only [Nat.log_zero_right]; omega
  · have := Nat.log_lt_of_lt_pow hpos.ne' hi
    omega

variable (prog : LeanIsaProgram) (s : Sizes)

/-- **A committed column's height is at most the stack's.** -/
theorem kappa_le_μ {c : Col} (h : ¬ IsVirtual c) : kappa prog s c ≤ leanIsaμ prog s := by
  have h1 := (blocks prog s).offset_add_pow_le_total (blockOf c h)
  have h2 := blocks_fits prog s
  rw [size_blockOf] at h1
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).mp (by omega)

/-- **Every table's height is at most the stack's**: every table has a committed column. -/
theorem height_le_μ (j : Fin 9) : height prog s j ≤ leanIsaμ prog s := by
  obtain ⟨i, hi⟩ := leanIsa_committed j
  exact kappa_le_μ prog s (c := ⟨j, i⟩) hi

theorem stackOrder_length_le : (stackOrder prog s).length ≤ 165 := by
  rw [stackOrder, List.length_mergeSort, committedColumns, ← leanIsa_columns_length]
  exact List.length_filter_le _ _

theorem kappa_getElem_le {c : ℕ} (h : c < (stackOrder prog s).length) :
    kappa prog s (stackOrder prog s)[c] ≤ leanIsaμ prog s := by
  have h1 := (blocks prog s).offset_add_pow_le_total ⟨c, h⟩
  have h2 := blocks_fits prog s
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).mp (by
    show 2 ^ (blocks prog s).size ⟨c, h⟩ ≤ _
    omega)

variable {prog s} (hμ : leanIsaμ prog s ≤ 30)

include hμ in
theorem offsetC_steps_le {b : ℕ} (hb : b ≤ 165) :
    (offsetC prog s (stackOrder prog s) b).steps ≤ 165 * 229 + 1 := by
  refine (sumRange_steps_le (B := 228) fun c hc ↦ ?_).trans ?_
  · split
    · rename_i h
      have h1 := pow_steps_le 2 (kappa prog s (stackOrder prog s)[c])
      have h2 := powPrice_le_two_mul (kappa prog s (stackOrder prog s)[c])
      have h3 := kappa_getElem_le prog s h
      simp only [bind_steps, tick_steps]
      omega
    · simp only [step_steps]; omega
  · have : b * (228 + 1) ≤ 165 * 229 := Nat.mul_le_mul_right _ hb
    omega

theorem blockIdx_le (c : Col) :
    (blockIdxC (stackOrder prog s) c).val ≤ 165 ∧
      (blockIdxC (stackOrder prog s) c).steps ≤ 331 := by
  have := stackOrder_length_le prog s
  refine ⟨(List.idxOf_le_length).trans this, ?_⟩
  simp only [blockIdxC, priced_steps]
  omega

include hμ in
/-- **A cell of the leanISA stack within `cellPrice`.** -/
theorem leanIsaCellC_steps_le (q : Column (leanIsaμ prog s)) (c : Col)
    (x : Fin (2 ^ kappa prog s c)) :
    (leanIsaCellC prog s (stackOrder prog s) q c x).steps ≤ cellPrice := by
  have hk := blockIdx_le (prog := prog) (s := s) keccakCol
  have hc := blockIdx_le (prog := prog) (s := s) c
  have ok := offsetC_steps_le hμ hk.1
  have oc := offsetC_steps_le hμ hc.1
  unfold leanIsaCellC cellPrice
  simp only [bind_steps, tick_steps]
  split
  · have h25 : (ofFn 25 fun l ↦ priced 5 (q.values.toArray.getD (x.val + 2 ^ s.τ 5 * (25 + l.val) +
        (offsetC prog s (stackOrder prog s) (blockIdxC (stackOrder prog s) keccakCol).val).val)
          0).lane).steps ≤ 25 * (5 + 1) + 1 := ofFn_steps_le fun _ ↦ le_refl _
    simp only [bind_steps, keccakSegmentC, priced_steps, step_steps]
    omega
  · split
    · simp only [bind_steps, priced_steps]
      omega
    · simp only [bind_steps, priced_steps]
      omega

theorem idxColumnC_steps_le {κ : ℕ} (hκ : κ ≤ 30) : (idxColumnC κ).steps ≤ 2 ^ 30 * 64 + 1 + 1 := by
  have h := ofFn_steps_le (n := 2 ^ κ) (B := 63) (f := fun i ↦ Counted.pow g i.val) fun i ↦
    (pow_steps_le g i.val).trans ((powPrice_lt_pow i.isLt).trans (by omega))
  have : 2 ^ κ * (63 + 1) ≤ 2 ^ 30 * 64 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hκ)
  simp only [idxColumnC, bind_steps, step_steps]
  omega

include hμ in
theorem boundaryC_steps_le : (boundaryC prog s).steps ≤ boundaryBuildPrice := by
  have hm : s.logMem ≤ 30 := (kappa_le_μ prog s (c := memCol 0) (by decide)).trans hμ
  have hb : prog.logSize ≤ 30 := (kappa_le_μ prog s (c := bfcntCol) (by decide)).trans hμ
  have h1 := idxColumnC_steps_le hm
  have h2 := idxColumnC_steps_le hb
  have he : ∀ k, (entryColumnC prog k).steps ≤ 2 ^ 30 * (busEntryPrice + 1) + 1 + 1 := fun k ↦ by
    have h := ofFn_steps_le (n := 2 ^ prog.logSize) (B := busEntryPrice)
      (f := fun i ↦ priced busEntryPrice (busEntry (prog.instructions i))[k]) fun _ ↦ le_refl _
    have : 2 ^ prog.logSize * (busEntryPrice + 1) ≤ 2 ^ 30 * (busEntryPrice + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hb)
    simp only [entryColumnC, bind_steps, step_steps]
    omega
  have h3 := ofFn_steps_le (n := 13) he
  simp only [boundaryC, bind_steps, priced_steps]
  unfold boundaryBuildPrice
  omega

include hμ in
/-- **`M3Holds` on a leanISA stack within `m3LeanIsaPrice`**, its polynomials priced at most `Pc`
and `Pf`. -/
theorem m3HoldsLeanIsaC_steps_le' {Pc Pf : ℕ}
    (hPc : ∀ j : Fin 9, ∀ C ∈ constraints j, polyPrice C ≤ Pc)
    (hPf : ∀ j : Fin 9, ∀ f ∈ flushes j, ∀ k, polyPrice (f.2.get k) ≤ Pf)
    (input : PublicInput) (q : Column (leanIsaμ prog s)) :
    (m3HoldsLeanIsaC prog s input q).steps ≤ m3LeanIsaPrice Pc Pf := by
  have hT : ∀ j, 2 ^ (leanIsaInstance prog s).τ j ≤ 2 ^ 30 := fun j ↦
    Nat.pow_le_pow_right (by norm_num) ((height_le_μ prog s j).trans hμ)
  have hbd : (boundaryC prog s).val = boundary prog s := boundaryC_val prog s
  have hm : s.logMem ≤ 30 := (kappa_le_μ prog s (c := memCol 0) (by decide)).trans hμ
  have hb : prog.logSize ≤ 30 := (kappa_le_μ prog s (c := bfcntCol) (by decide)).trans hμ
  have hM := m3HoldsC_steps_le (I := leanIsaInstance prog s)
    (cell := leanIsaCellC prog s (stackOrder prog s) q) (Rc := cellPrice) (T := 2 ^ 30) (W := 92)
    (fun c x ↦ leanIsaCellC_steps_le hμ q c x) hT (fun j ↦ (leanIsa_tables j).1)
    (Nc := 2) (Pc := Pc) (Nf := 56) (Pf := Pf) (Nk := 27) (Nb := 6)
    (fun j ↦ (leanIsa_tables j).2.1) hPc (fun j ↦ (leanIsa_tables j).2.2.1) hPf
    (fun j ↦ (leanIsa_tables j).2.2.2) (bd := (boundaryC prog s).val)
    (by rw [hbd]; rfl)
    (fun b hb' ↦ by
      rw [hbd] at hb'
      simp only [boundary, List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.pow_le_pow_right (by norm_num)
          (by first | exact Nat.zero_le _ | exact hm | exact hb))
    (fun r hr ↦ by
      simp only [Option.mem_def, Option.some.injEq] at hr
      subst hr
      exact Nat.pow_le_pow_right (by norm_num) ((height_le_μ prog s (opIdx 5)).trans hμ))
    input
  have hs := boundaryC_steps_le hμ
  simp only [m3HoldsLeanIsaC, bind_steps, stackOrderC, priced_steps, priced_val,
    leanIsa_columns_length]
  exact Nat.add_le_add_left (Nat.add_le_add hs hM) _

include hμ in
/-- **`M3Holds` on a leanISA stack within `m3LeanIsaPrice`** at leanISA's largest polynomial
prices. -/
theorem m3HoldsLeanIsaC_steps_le (input : PublicInput) (q : Column (leanIsaμ prog s)) :
    (m3HoldsLeanIsaC prog s input q).steps ≤ m3LeanIsaPrice leanIsaConstraintMax leanIsaFlushMax :=
  m3HoldsLeanIsaC_steps_le' hμ (fun j _ hC ↦ constraint_price_le j hC)
    (fun j _ hf k ↦ flush_price_le j hf k) input q

end
end Recursion.Steps
