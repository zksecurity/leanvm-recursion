/-
  Recursion.Count.Rel.BusLeanIsa

  The bus phase's and the table sumcheck's relations on a leanISA candidate within
  `busRelPrice`.
-/

module

public import Recursion.Count.Rel.TableCost
public import Recursion.Count.Doom.BusCost
public import LeanVM.Protocol.EndToEnd.Sound.Assemble

/-!
# The bus relations on a leanISA candidate: steps

At sizes whose stack has at most `30` variables and whose layout is within the verifier's bounds
(`LayoutBounds`, which puts the leaf stacks on at most `36` variables), every relation the bus
phase and the table sumcheck ask of a candidate, its stack read by `leanIsaRd`, is within
`busRelPrice` (`busRels_leanIsa`): leanISA's `9` tables of at most `92` columns
(`leanIsa_tables`), at most `753` blocks a side, its polynomials within leanISA's largest prices
(`leanIsaConstraintMax`, `leanIsaFlushMax`, `leanIsaFormMax`).
-/

namespace Recursion.Steps

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front CPoly CompPoly Recursion.Counted

@[expose] public section

theorem form_one_price_le (j : Fin 9) :
    polyPrice (1 : CMvPolynomial (width j) K) ≤ leanIsaFormMax := by
  unfold leanIsaFormMax
  refine le_trans ?_ (le_foldl_max _ (List.mem_map_of_mem (List.mem_finRange j)))
  exact le_max_left _ _

theorem form_X_price_le (j : Fin 9) (c : Fin (width j)) :
    polyPrice (CMvPolynomial.X c : CMvPolynomial (width j) K) ≤ leanIsaFormMax := by
  unfold leanIsaFormMax
  refine le_trans ?_ (le_foldl_max _ (List.mem_map_of_mem (List.mem_finRange j)))
  refine le_trans ?_ (le_max_right _ _)
  exact le_foldl_max 0 (List.mem_map_of_mem (List.mem_finRange c))

theorem flushMax_le_formMax : leanIsaFlushMax ≤ leanIsaFormMax := by
  unfold leanIsaFormMax
  exact le_foldl_max_init _ _

theorem le_busRelPriceAt_busAfterPrice {Pc Pf Pf' a b : ℕ} (ha : a ≤ leanIsaRdPrice)
    (hb : b ≤ busAfterPrice Pc Pf) : a + b ≤ busRelPriceAt Pc Pf Pf' := by
  unfold busRelPriceAt
  omega

theorem le_busRelPriceAt_busRelInPrice {Pc Pf Pf' a b : ℕ} (ha : a ≤ leanIsaRdPrice)
    (hb : b ≤ busRelInPrice Pc Pf) : a + b ≤ busRelPriceAt Pc Pf Pf' := by
  unfold busRelPriceAt
  omega

theorem le_busRelPriceAt_busRelOutPrice {Pc Pf Pf' a b : ℕ} (ha : a ≤ leanIsaRdPrice)
    (hb : b ≤ busRelOutPrice Pc Pf) : a + b ≤ busRelPriceAt Pc Pf Pf' := by
  unfold busRelPriceAt
  omega

theorem le_busRelPriceAt_busFamPrice {Pc Pf Pf' a b : ℕ} (ha : a ≤ leanIsaRdPrice)
    (hb : b ≤ busFamPrice Pc Pf) : a + b ≤ busRelPriceAt Pc Pf Pf' := by
  unfold busRelPriceAt
  omega

theorem le_busRelPriceAt_busChildPrice {Pc Pf Pf' a b : ℕ} (ha : a ≤ leanIsaRdPrice)
    (hb : b ≤ busChildPrice Pc Pf) : a + b ≤ busRelPriceAt Pc Pf Pf' := by
  unfold busRelPriceAt
  omega

theorem le_busRelPriceAt_busSeamPrice {Pc Pf Pf' a b : ℕ} (ha : a ≤ leanIsaRdPrice)
    (hb : b ≤ busSeamPrice Pc Pf') : a + b ≤ busRelPriceAt Pc Pf Pf' := by
  unfold busRelPriceAt
  omega

theorem le_busRelPriceAt_busTablePrice {Pc Pf Pf' a b : ℕ} (ha : a ≤ leanIsaRdPrice)
    (hb : b ≤ busTablePrice Pc Pf') : a + b ≤ busRelPriceAt Pc Pf Pf' := by
  unfold busRelPriceAt
  omega

variable (prog : LeanIsaProgram) (s : Sizes) (fl : Option (KeccakRegion (shape prog s)))

theorem srcCount_leanIsa : srcCount (leanIsaWith prog s fl) ≤ 753 := by
  unfold srcCount
  have h : ((List.finRange 9).map fun j ↦ (flushes j).length + (counts j).length).sum ≤ 9 * 83 := by
    refine (list_sum_le (B := 83) fun j _ ↦ ?_).trans (by rw [List.length_finRange])
    have := leanIsa_tables j
    omega
  have hb : (boundary prog s).length = 6 := rfl
  show (boundary prog s).length +
    ((List.finRange 9).map fun j ↦ (flushes j).length + (counts j).length).sum ≤ 753
  omega

variable {prog s} (hμ : leanIsaμ prog s ≤ 30) (hlb : LayoutBounds (verifierLayout prog s))
  (hfl : ∀ r ∈ fl, r.logSteps ≤ 30)

include hμ in
theorem leanIsaRd_cell_le (o : ∀ i, TheOracle (leanIsaWith prog s fl) i)
    (c : (leanIsaWith prog s fl).ColumnId) (x : Fin (2 ^ (leanIsaWith prog s fl).κ c)) :
    ((leanIsaRd prog s fl o).val c x).steps ≤ cellPrice :=
  leanIsaCellC_steps_le hμ (theStack o) c x

theorem leanIsaRd_steps (o : ∀ i, TheOracle (leanIsaWith prog s fl) i) :
    (leanIsaRd prog s fl o).steps ≤ leanIsaRdPrice := by
  show (columns.length ^ 2 + 2 * columns.length + 1) + 1 ≤ _
  rw [leanIsa_columns_length]
  rfl

include hμ hlb hfl in
/-- **The bus relations on a leanISA candidate within `busRelPriceAt`**, its polynomials priced
at most `Pc`, `Pf` and `Pf'`. -/
theorem busRels_leanIsa' {Pc Pf Pf' : ℕ}
    (hPc' : ∀ j : Fin 9, ∀ C ∈ constraints j, polyPrice C ≤ Pc)
    (hPf0 : ∀ j : Fin 9, ∀ f ∈ flushes j, ∀ k, polyPrice (f.2.get k) ≤ Pf) (hPfPf' : Pf ≤ Pf')
    (h1 : ∀ j : Fin 9, polyPrice (1 : CMvPolynomial (width j) K) ≤ Pf')
    (hX : ∀ (j : Fin 9) (c : Fin (width j)),
      polyPrice (CMvPolynomial.X c : CMvPolynomial (width j) K) ≤ Pf') (input : PublicInput) :
    BusRelsWithin (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) (leanIsaRd prog s fl)
      input (busRelPriceAt Pc Pf Pf') 36 := by
  have hI := leanIsaWith_conditions prog s fl
  have hMB : (leanIsaWith prog s fl).μBus ≤ 36 := EndToEnd.Sound.μBus_le prog s hlb
  have hT : ∀ j, 2 ^ (leanIsaWith prog s fl).τ j ≤ 2 ^ 30 := fun j ↦
    pow_le_pow_two ((height_le_μ prog s j).trans hμ)
  have hW : ∀ j, (leanIsaWith prog s fl).width j ≤ 92 := fun j ↦ (leanIsa_tables j).1
  have hNc : ∀ j, ((leanIsaWith prog s fl).constraints j).length ≤ 2 := fun j ↦
    (leanIsa_tables j).2.1
  have hPc : ∀ j, ∀ C ∈ (leanIsaWith prog s fl).constraints j,
      polyPrice C ≤ Pc := fun j _ hC ↦ hPc' j _ hC
  have hPf : ∀ j (f : Fin ((leanIsaWith prog s fl).flushes j).length) k,
      polyPrice ((Bus.flushPolys j f).get k) ≤ Pf := fun j f k ↦
    hPf0 j _ (List.getElem_mem f.isLt) k
  have hPf' : ∀ j (f : Fin ((leanIsaWith prog s fl).flushes j).length) k,
      polyPrice ((Bus.flushPolys j f).get k) ≤ Pf' := fun j f k ↦ (hPf j f k).trans hPfPf'
  have hS := srcCount_leanIsa prog s fl
  have hK : ∀ r ∈ (leanIsaWith prog s fl).keccak, 2 ^ r.logSteps ≤ 2 ^ 30 := fun r hr ↦
    pow_le_pow_two (hfl r hr)
  have hKA : ∀ r ∈ (leanIsaWith prog s fl).keccak, r.logSteps ≤ 36 := fun r hr ↦
    (hfl r hr).trans (by norm_num)
  have hτ : (leanIsaWith prog s fl).τmax ≤ 36 := hI.τmax_le.trans hMB
  have hC : (leanIsaWith prog s fl).busClaims ≤ 192 := busClaims_le.trans (le_of_eq rfl)
  have hTC : (leanIsaWith prog s fl).tableColumns ≤ 9 * 92 := tableColumns_le hW
  have hR := leanIsaRd_cell_le fl hμ
  have hrd := leanIsaRd_steps (prog := prog) (s := s) fl
  have hforms : ∀ (w : BusWit) k j, ((Bus.busOut hI (w.layer (leanIsaWith prog s fl) input)
      (w.vals (leanIsaWith prog s fl))).forms k j).length ≤ 17 * 753 := fun w k j ↦
    busOut_forms_length_le hI hS _ _ k j
  have hprices : ∀ (w : BusWit) k j, ∀ t ∈ (Bus.busOut hI (w.layer (leanIsaWith prog s fl) input)
      (w.vals (leanIsaWith prog s fl))).forms k j, polyPrice t.2.1 ≤ Pf' :=
    fun w k j ↦ busOut_forms_price_le hI hPf' h1 hX _ _ k j
  refine ⟨fun x o ↦ ?_, fun x o ↦ ?_, fun x o ↦ ?_, fun n m hm hn j x o ↦ ?_,
    fun n m hm hn i x o ↦ ?_, fun w o ↦ ?_, fun j hj w ξ v o ↦ ?_, hτ, hMB⟩
  · have := afterChallengeC_steps_le (hR o) hT hW hNc hPc (hPf := hPf) hI hMB hS hK x
    simp only [afterR, bind_steps]
    exact le_busRelPriceAt_busAfterPrice (hrd o) this
  · have := relInC_steps_le (hR o) hT hW hNc hPc (hPf := hPf) hI hMB hS hK x
    simp only [relInR, bind_steps]
    exact le_busRelPriceAt_busRelInPrice (hrd o) this
  · have := relOutC_steps_le (hR o) hT hW hNc hPc (hPf := hPf) hI hMB hS hK x
    simp only [relOutR, bind_steps]
    exact le_busRelPriceAt_busRelOutPrice (hrd o) this
  · have hρ := ρOf_le hn
    have := famRelC_steps_le (hR o) hT hW hNc hPc (hPf := hPf) hI hMB hS hK n m (by omega) j x
    simp only [famR, bind_steps]
    exact le_busRelPriceAt_busFamPrice (hrd o) this
  · have hρ := ρOf_le hn
    have := childRelC_steps_le (hR o) hT hW hNc hPc (hPf := hPf) hI hMB hS hK n m (by omega) i x
    simp only [childR, bind_steps]
    exact le_busRelPriceAt_busChildPrice (hrd o) this
  · have := seamBusC_steps_le (hR o) hT hW hNc hPc hK
      (input, Bus.busOut hI (w.layer (leanIsaWith prog s fl) input) (w.vals (leanIsaWith prog s fl)))
      (hforms w) (hprices w) hC
    simp only [seamR, bind_steps]
    exact le_busRelPriceAt_busSeamPrice (hrd o) this
  · have := tableRelC_steps_le (hR o) hT hW hNc hPc hτ j ((busStmt _ hI input w, ξ), v)
      (hforms w) (hprices w) hC hTC hKA hj
    simp only [tableR, bind_steps]
    exact le_busRelPriceAt_busTablePrice (hrd o) this

include hμ hlb hfl in
/-- **The bus relations on a leanISA candidate within `busRelPrice`.** -/
theorem busRels_leanIsa (input : PublicInput) :
    BusRelsWithin (leanIsaWith prog s fl) (leanIsaWith_conditions prog s fl) (leanIsaRd prog s fl)
      input busRelPrice 36 :=
  busRels_leanIsa' fl hμ hlb hfl (fun j _ hC ↦ constraint_price_le j hC)
    (fun j _ hf k ↦ flush_price_le j hf k) flushMax_le_formMax form_one_price_le form_X_price_le
    input

end
end Recursion.Steps
