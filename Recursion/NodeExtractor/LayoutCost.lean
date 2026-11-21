/-
  Recursion.NodeExtractor.LayoutCost

  The price of the verifier's announced sizes, layout and stack commitment, compiled.
-/

module

public import Recursion.NodeExtractor.LayoutC
public import Recursion.NodeExtractor.BusCost

/-!
# The price of the layout and the stack's commitment

* a column's and a product's form, a sum of forms (`formColC_cost`, `formProdC_cost`,
  `formSumC_cost`), the flushes' steps on flushes of at most `60` tuples a side (`FlushesOk`:
  `pairC_cost`, …, `bytecodeC_cost`);
* the tables' flushes and their bus data (`tableBusDC_cost`), the bus blocks (`busBlocksDC_cost`);
* the layout (`buildLayoutC_cost`), **the announced sizes** (`readSizesPrice`, `readSizesSC_cost`)
  and **the stack's commitment** (`commitStackSC_cost`).
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable (P : MachineProgram)

/-! ## Forms -/

theorem formColC_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.Form.col.c1438.costDeps)
    (index e : ℕ) (he : e < 2 ^ 31) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Form.col.c1438.costIdx [encodeValue index,
      encodeValue e] ≤ 18836 := by
  rw [Auto.LeanVM.Protocol.Verifier.Form.col.c1438.costEq P hP index e]
  have := gpowC_cost P (by includes) e he
  omega

theorem formProdC_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.Form.prod.c1437.costDeps)
    (a b e : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (he : e < 2 ^ 31) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Form.prod.c1437.costIdx [encodeValue a,
      encodeValue b, encodeValue e] ≤ 18856 := by
  rw [Auto.LeanVM.Protocol.Verifier.Form.prod.c1437.costEq P hP a b e]
  rw [limbs_of_lt ha, limbs_of_lt hb]
  have := gpowC_cost P (by includes) e he
  simp only [max_self, ite_self]
  omega

theorem col_terms (index e : ℕ) (hi : index < 2 ^ 64) :
    (Form.col index e).terms.length = 1 ∧ TermsOk (Form.col index e).terms := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  simp only [Form.col, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact ⟨by simp, by simpa using hi⟩

theorem prod_terms (a b e : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (Form.prod a b e).terms.length = 1 ∧ TermsOk (Form.prod a b e).terms := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  simp only [Form.prod, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  refine ⟨by simp, fun i hi ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact lt_of_le_of_lt (min_le_left _ _) ha
  · exact max_lt ha hb

theorem const_terms (v : E) : (Form.const v).terms.length = 1 ∧ TermsOk (Form.const v).terms := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  simp only [Form.const, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  simp

theorem formSumC_cost (hP : Includes P formSumC.costDeps) (forms : List Form)
    (hn : forms.length ≤ 5) (hf : ∀ f ∈ forms, f.terms.length ≤ 2 ∧ TermsOk f.terms) :
    machineCost P formSumC.costIdx [encodeValue forms] ≤ 15000 := by
  rw [formSumC.costEq P hP]
  have := listFoldl_le_idx P (by includes) Form.add (.closure formSumC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (formSumC.lam0.costSpec P (by includes) a b)) 2760
    (fun k (acc : Form) ↦ TermsOk acc.terms ∧ acc.terms.length + 2 * k ≤ 10) forms
    (fun k acc ⟨ha, hl⟩ g hg ↦ by
      obtain ⟨g1, g2⟩ := hf g hg
      obtain ⟨l1, o1⟩ := addScaled_terms acc g 1
      refine ⟨⟨o1 ha g2, by unfold Form.add; omega⟩, ?_⟩
      rw [appCost_fn, List.nil_append, formSumC.lam0.costEq P (by includes)]
      have := formAddScaledC_cost P (by includes) acc g 1 ha g2 (M := 12) (by omega)
      have : (80 * 12 + 400) * g.terms.length ≤ (80 * 12 + 400) * 2 := Nat.mul_le_mul_left _ g1
      simp only [List.length_nil]
      omega) forms {} (fun _ h ↦ h) ⟨fun t ht ↦ by simp at ht, by simp; omega⟩
  have : (2760 + 11) * forms.length ≤ 2771 * 5 := Nat.mul_le_mul_left _ hn
  omega

/-! ## The flushes' steps -/

/-- **Flushes of at most `n` tuples a side.** -/
def FlushesOk (n : ℕ) (f : Flushes) : Prop := f.push.length ≤ n ∧ f.pull.length ≤ n

/-- **A step of the flushes**, on flushes of at most `60` tuples a side. -/
def flushStepPrice : ℕ := 150000

theorem pairC_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.Flushes.pair.c1447.costDeps)
    (f : Flushes) (push pull : List Form) (hf : FlushesOk 60 f) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Flushes.pair.c1447.costIdx [encodeValue f,
      encodeValue push, encodeValue pull] ≤ 1400 := by
  rw [Auto.LeanVM.Protocol.Verifier.Flushes.pair.c1447.costEq P hP]
  have := append_cost P (by includes) f.push [push]
  have := append_cost P (by includes) f.pull [pull]
  obtain ⟨h1, h2⟩ := hf
  omega

theorem pair_ok {n : ℕ} {f : Flushes} (hf : FlushesOk n f) (push pull : List Form) :
    FlushesOk (n + 1) (f.pair push pull) := by
  obtain ⟨h1, h2⟩ := hf
  exact ⟨by simp [Flushes.pair]; omega, by simp [Flushes.pair]; omega⟩

theorem countedC_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.Flushes.counted.c1449.costDeps)
    (f : Flushes) (pre : List Form) (counter : Form) (count : ℕ) (suffix : List Form)
    (hf : FlushesOk 60 f) (hpre : pre.length ≤ 2) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Flushes.counted.c1449.costIdx [encodeValue f,
      encodeValue pre, encodeValue counter, encodeValue count, encodeValue suffix] ≤ 21000 := by
  rw [Auto.LeanVM.Protocol.Verifier.Flushes.counted.c1449.costEq P hP]
  have := append_cost P (by includes) pre [counter]
  have := append_cost P (by includes) (pre ++ [counter]) suffix
  have := formColC_cost P (by includes) count 0 (by norm_num)
  have := append_cost P (by includes) pre [Form.col count]
  have := append_cost P (by includes) (pre ++ [Form.col count]) suffix
  have := pairC_cost P (by includes) f (pre ++ [counter] ++ suffix) (pre ++ [Form.col count] ++ suffix)
    hf
  simp only [List.length_append, List.length_singleton] at *
  omega

theorem counted_ok {n : ℕ} {f : Flushes} (hf : FlushesOk n f) (pre : List Form) (counter : Form)
    (count : ℕ) (suffix : List Form) : FlushesOk (n + 1) (f.counted pre counter count suffix) :=
  pair_ok hf _ _

theorem memoryC_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.Flushes.memory.c1451.costDeps)
    (f : Flushes) (address : Form) (count : ℕ) (values : List Form) (hf : FlushesOk 60 f) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Flushes.memory.c1451.costIdx [encodeValue f,
      encodeValue address, encodeValue count, encodeValue values] ≤ 40000 := by
  rw [Auto.LeanVM.Protocol.Verifier.Flushes.memory.c1451.costEq P hP]
  have := formColC_cost P (by includes) count 1 (by norm_num)
  have := countedC_cost P (by includes) f [Form.const sepMem, address] (Form.col count 1) count values
    hf (by simp)
  omega

theorem memoryColsC_cost
    (hP : Includes P Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.costDeps)
    (f : Flushes) (address : Form) (count : ℕ) (columns : List ℕ) (hf : FlushesOk 60 f)
    (hc : columns.length ≤ 3) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.costIdx [encodeValue f,
      encodeValue address, encodeValue count, encodeValue columns] ≤ 100000 := by
  rw [Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.costEq P hP,
    limbs_of_lt (by omega : columns.length < 2 ^ 64)]
  have m := map_cost P (by includes) (fun x ↦ Form.col x)
    (.closure Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.lam0.costSpec P
      (by includes) a)) 18850 columns (fun x _ ↦ by
      rw [appCost_fn, List.nil_append,
        Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.lam0.costEq P (by includes)]
      have := formColC_cost P (by includes) x 0 (by norm_num)
      simp only [List.length_nil]
      omega)
  have l := length_cost P (by includes) columns
  have r := replicate_cost P (by includes) (Form.const 0) (3 - columns.length) (by omega)
  have a := append_cost P (by includes) (columns.map fun x ↦ Form.col x)
    (List.replicate (3 - columns.length) (Form.const 0))
  have mm := memoryC_cost P (by includes) f address count
    (columns.map (fun x ↦ Form.col x) ++ List.replicate (3 - columns.length) (Form.const 0)) hf
  rw [List.length_map] at a
  have : (18850 + 13) * columns.length ≤ 18863 * 3 := Nat.mul_le_mul_left _ hc
  omega

theorem memoryIfC_cost
    (hP : Includes P Auto.LeanVM.Protocol.Verifier.Flushes.memoryIf.c1461.costDeps)
    (f : Flushes) (flag : ℕ) (address : Form) (count : ℕ) (values : List Form) (hf : FlushesOk 60 f)
    (hfl : flag < 2 ^ 64) (hco : count < 2 ^ 64) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Flushes.memoryIf.c1461.costIdx [encodeValue f,
      encodeValue flag, encodeValue address, encodeValue count, encodeValue values] ≤ 100000 := by
  rw [Auto.LeanVM.Protocol.Verifier.Flushes.memoryIf.c1461.costEq P hP]
  have := formColC_cost P (by includes) count 0 (by norm_num)
  have := formProdC_cost P (by includes) flag count 1 hfl hco (by norm_num)
  have := formProdC_cost P (by includes) flag count 0 hfl hco (by norm_num)
  have := formSumC_cost P (by includes) [Form.col count, Form.prod flag count 1, Form.prod flag count]
    (by simp) (fun g hg ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨by simp [Form.col], (col_terms count 0 hco).2⟩
      · exact ⟨by simp [Form.prod], (prod_terms flag count 1 hfl hco).2⟩
      · exact ⟨by simp [Form.prod], (prod_terms flag count 0 hfl hco).2⟩)
  have := countedC_cost P (by includes) f [Form.const sepMem, address]
    (Form.sum [Form.col count, Form.prod flag count 1, Form.prod flag count]) count values hf (by simp)
  omega

theorem stateDerivedC_cost
    (hP : Includes P Auto.LeanVM.Protocol.Verifier.Flushes.stateDerived.c1446.costDeps)
    (f : Flushes) (pc fp : ℕ) (npc nfp : Form) (hf : FlushesOk 60 f) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Flushes.stateDerived.c1446.costIdx [encodeValue f,
      encodeValue pc, encodeValue fp, encodeValue npc, encodeValue nfp] ≤ 40000 := by
  rw [Auto.LeanVM.Protocol.Verifier.Flushes.stateDerived.c1446.costEq P hP]
  have := formColC_cost P (by includes) pc 0 (by norm_num)
  have := formColC_cost P (by includes) fp 0 (by norm_num)
  have := pairC_cost P (by includes) f [Form.const sepState, npc, nfp]
    [Form.const sepState, Form.col pc, Form.col fp] hf
  omega

theorem stateStepC_cost
    (hP : Includes P Auto.LeanVM.Protocol.Verifier.Flushes.stateStep.c1445.costDeps)
    (f : Flushes) (pc fp : ℕ) (hf : FlushesOk 60 f) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Flushes.stateStep.c1445.costIdx [encodeValue f,
      encodeValue pc, encodeValue fp] ≤ 80000 := by
  rw [Auto.LeanVM.Protocol.Verifier.Flushes.stateStep.c1445.costEq P hP]
  have := formColC_cost P (by includes) pc 1 (by norm_num)
  have := formColC_cost P (by includes) fp 0 (by norm_num)
  have := stateDerivedC_cost P (by includes) f pc fp (Form.col pc 1) (Form.col fp) hf
  omega

theorem bytecodeC_cost (hP : Includes P Auto.LeanVM.Protocol.Verifier.Flushes.bytecode.c1448.costDeps)
    (f : Flushes) (pc count opcode : ℕ) (operands : List Form) (hf : FlushesOk 60 f)
    (ho : opcode < 2 ^ 31) :
    machineCost P Auto.LeanVM.Protocol.Verifier.Flushes.bytecode.c1448.costIdx [encodeValue f,
      encodeValue pc, encodeValue count, encodeValue opcode, encodeValue operands] ≤ 80000 := by
  rw [Auto.LeanVM.Protocol.Verifier.Flushes.bytecode.c1448.costEq P hP,
    Auto.LeanVM.Protocol.Verifier.sepBytecode.c1432.costEq P (by includes)]
  have := Guest.powSqE_cost_lt P (by includes) gen 2 2 (by norm_num) (by norm_num) (by norm_num)
  have := formColC_cost P (by includes) pc 0 (by norm_num)
  have := formColC_cost P (by includes) count 1 (by norm_num)
  have := gpowC_cost P (by includes) opcode ho
  have := countedC_cost P (by includes) f [Form.const sepBytecode, Form.col pc] (Form.col count 1)
    count (Form.const (gpow opcode) :: operands) hf (by simp)
  omega

theorem flushesOk_empty : FlushesOk 0 ({} : Flushes) := ⟨le_rfl, le_rfl⟩

theorem flushesOk_mono {m n : ℕ} (h : m ≤ n) {f : Flushes} (hf : FlushesOk m f) : FlushesOk n f :=
  ⟨le_trans hf.1 h, le_trans hf.2 h⟩

theorem stateStep_ok {n : ℕ} {f : Flushes} (hf : FlushesOk n f) (pc fp : ℕ) :
    FlushesOk (n + 1) (f.stateStep pc fp) := pair_ok hf _ _

theorem stateDerived_ok {n : ℕ} {f : Flushes} (hf : FlushesOk n f) (pc fp : ℕ) (a b : Form) :
    FlushesOk (n + 1) (f.stateDerived pc fp a b) := pair_ok hf _ _

theorem bytecode_ok {n : ℕ} {f : Flushes} (hf : FlushesOk n f) (pc count opcode : ℕ)
    (operands : List Form) : FlushesOk (n + 1) (f.bytecode pc count opcode operands) :=
  pair_ok hf _ _

theorem memory_ok {n : ℕ} {f : Flushes} (hf : FlushesOk n f) (address : Form) (count : ℕ)
    (values : List Form) : FlushesOk (n + 1) (f.memory address count values) := pair_ok hf _ _

theorem memoryCols_ok {n : ℕ} {f : Flushes} (hf : FlushesOk n f) (address : Form) (count : ℕ)
    (columns : List ℕ) : FlushesOk (n + 1) (f.memoryCols address count columns) := pair_ok hf _ _

theorem memoryIf_ok {n : ℕ} {f : Flushes} (hf : FlushesOk n f) (flag : ℕ) (address : Form)
    (count : ℕ) (values : List Form) : FlushesOk (n + 1) (f.memoryIf flag address count values) :=
  pair_ok hf _ _

/-! ## The tables' flushes -/

theorem flushesArithDC_cost (hP : Includes P flushesArithDC.costDeps) (opcode : ℕ) (m : Bool)
    (ho : opcode < 2 ^ 31) :
    machineCost P flushesArithDC.costIdx [encodeValue opcode, encodeValue m] ≤ 1000000 := by
  rw [flushesArithDC.costEq P hP]
  have k0 := flushesOk_empty
  have k1 := stateStep_ok k0 0 1
  have k2 := bytecode_ok k1 0 14 opcode [Form.col 2, Form.col 3, Form.col 4, Form.const 0,
    Form.const 0]
  have k3 := memoryCols_ok k2 (Form.prod 1 2) 11 [5, 6, 7]
  have k4 := memoryCols_ok k3 (Form.prod 1 3) 12 [8, 9, 10]
  have c1 := stateStepC_cost P (by includes) {} 0 1 (flushesOk_mono (by norm_num) k0)
  have c2 := bytecodeC_cost P (by includes) (({} : Flushes).stateStep 0 1) 0 14 opcode
    [Form.col 2, Form.col 3, Form.col 4, Form.const 0, Form.const 0] (flushesOk_mono (by norm_num) k1)
    ho
  have c3 := memoryColsC_cost P (by includes) _ (Form.prod 1 2) 11 [5, 6, 7]
    (flushesOk_mono (by norm_num) k2) (by simp)
  have c4 := memoryColsC_cost P (by includes) _ (Form.prod 1 3) 12 [8, 9, 10]
    (flushesOk_mono (by norm_num) k3) (by simp)
  have c5 := fun values ↦ memoryC_cost P (by includes) _ (Form.prod 1 4) 13 values
    (flushesOk_mono (by norm_num) k4)
  have e2 := formColC_cost P (by includes) 2 0 (by norm_num)
  have e3 := formColC_cost P (by includes) 3 0 (by norm_num)
  have e4 := formColC_cost P (by includes) 4 0 (by norm_num)
  have p2 := formProdC_cost P (by includes) 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  have p3 := formProdC_cost P (by includes) 1 3 0 (by norm_num) (by norm_num) (by norm_num)
  have p4 := formProdC_cost P (by includes) 1 4 0 (by norm_num) (by norm_num) (by norm_num)
  have hv : ∀ i ∈ [5, 6, 7, 8, 9, 10], i < 2 ^ 64 := by decide
  have g : ∀ (l : List ℕ) (i : ℕ), (∀ x ∈ l, x < 2 ^ 64) → l.getD i 0 < 2 ^ 64 := fun l i h ↦
    getD_lt_of_forall h (by norm_num) i
  split
  · rw [Auto.LeanVM.Protocol.Verifier.towerLanes.c1443.costEq P (by includes)]
    have mm := map_cost P (by includes) _ (.closure flushesArithDC.lam0.costIdx
        [encodeValue [5, 6, 7], encodeValue [8, 9, 10]])
      (fun a ↦ RunsApp.of_spec (flushesArithDC.lam0.costSpec P (by includes) _ _ a)) 150000
      towerLanes (fun lane hl ↦ by
        have hl5 : lane.length ≤ 5 := by
          simp only [towerLanes, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp
        rw [appCost_fn]
        simp only [List.cons_append, List.nil_append]
        rw [flushesArithDC.lam0.costEq P (by includes)]
        have m2 := map_cost P (by includes) _ (.closure flushesArithDC.lam0.lam0.costIdx
            [encodeValue [5, 6, 7], encodeValue [8, 9, 10]])
          (fun a ↦ RunsApp.of_spec (flushesArithDC.lam0.lam0.costSpec P (by includes) _ _ a)) 19000
          lane (fun x _ ↦ by
            rw [appCost_fn]
            simp only [List.cons_append, List.nil_append]
            rw [flushesArithDC.lam0.lam0.costEq P (by includes)]
            obtain ⟨j, k⟩ := x
            have hjk : ∀ l ∈ towerLanes, ∀ x ∈ l, x.1 ≤ 2 ∧ x.2 ≤ 2 := by decide
            have hjk' := hjk lane hl (j, k) ‹_›
            simp only at hjk'
            have := getD_cost_idx P (by includes) [5, 6, 7] j 0 (by omega)
            have := getD_cost_idx P (by includes) [8, 9, 10] k 0 (by omega)
            have := formProdC_cost P (by includes) ([5, 6, 7].getD j 0) ([8, 9, 10].getD k 0) 0
              (g _ _ (fun x hx ↦ hv x (by simp at hx ⊢; omega)))
              (g _ _ (fun x hx ↦ hv x (by simp at hx ⊢; omega))) (by norm_num)
            simp only [List.length_cons, List.length_nil]
            omega)
        have s := formSumC_cost P (by includes) (lane.map fun x ↦ Prod.casesOn x fun fst snd ↦
          Form.prod ([5, 6, 7].getD fst 0) ([8, 9, 10].getD snd 0)) (by simpa using hl5)
          (fun f hf ↦ by
            obtain ⟨x, -, rfl⟩ := List.mem_map.1 hf
            obtain ⟨j, k⟩ := x
            exact ⟨by simp [Form.prod], (prod_terms _ _ 0
              (g _ _ (fun x hx ↦ hv x (by simp at hx ⊢; omega)))
              (g _ _ (fun x hx ↦ hv x (by simp at hx ⊢; omega)))).2⟩)
        have : (19000 + 13) * lane.length ≤ 19013 * 5 := Nat.mul_le_mul_left _ hl5
        simp only [List.length_cons, List.length_nil] at s ⊢
        omega)
    have := c5 (towerLanes.map fun lane ↦ Form.sum (lane.map fun x ↦ Prod.casesOn x fun fst snd ↦
      Form.prod ([5, 6, 7].getD fst 0) ([8, 9, 10].getD snd 0)))
    have ht : towerLanes.length = 3 := rfl
    rw [ht] at mm
    omega
  · have r3 := rangeLoop_cost P (by includes) 3 [] (by norm_num)
    have mm := map_cost P (by includes) _ (.closure flushesArithDC.lam1.costIdx
        [encodeValue [5, 6, 7], encodeValue [8, 9, 10]])
      (fun a ↦ RunsApp.of_spec (flushesArithDC.lam1.costSpec P (by includes) _ _ a)) 50000
      (List.range 3) (fun i hi ↦ by
        have hi := List.mem_range.1 hi
        rw [appCost_fn]
        simp only [List.cons_append, List.nil_append]
        rw [flushesArithDC.lam1.costEq P (by includes)]
        have := getD_cost P (by includes) [5, 6, 7] i 0 (by omega)
        have := getD_cost P (by includes) [8, 9, 10] i 0 (by omega)
        have ha := g [5, 6, 7] i (fun x hx ↦ hv x (by simp at hx ⊢; omega))
        have hb := g [8, 9, 10] i (fun x hx ↦ hv x (by simp at hx ⊢; omega))
        have := formColC_cost P (by includes) ([5, 6, 7].getD i 0) 0 (by norm_num)
        have := formColC_cost P (by includes) ([8, 9, 10].getD i 0) 0 (by norm_num)
        have := formAddScaledC_cost P (by includes) (Form.col ([5, 6, 7].getD i 0))
          (Form.col ([8, 9, 10].getD i 0)) 1 (col_terms _ 0 ha).2 (col_terms _ 0 hb).2 (M := 2)
          (by simp [Form.col])
        simp only [Form.col, List.length_cons, List.length_nil] at *
        omega)
    have := c5 ((List.range 3).map fun i ↦ (Form.col ([5, 6, 7].getD i 0)).add
      (Form.col ([8, 9, 10].getD i 0)))
    simp only [List.length_range] at mm
    omega

theorem flushesSetDC_cost (hP : Includes P flushesSetDC.costDeps) :
    machineCost P flushesSetDC.costIdx [] ≤ 1000000 := by
  rw [flushesSetDC.costEq P hP]
  have k0 := flushesOk_empty
  have k1 := stateStep_ok k0 0 1
  have k2 := bytecode_ok k1 0 7 opSet (Form.col 2 :: List.map (fun x ↦ Form.col x) [3, 4, 5] ++
    [Form.const 0])
  have c1 := stateStepC_cost P (by includes) {} 0 1 (flushesOk_mono (by norm_num) k0)
  have c2 := bytecodeC_cost P (by includes) (({} : Flushes).stateStep 0 1) 0 7 opSet
    (Form.col 2 :: List.map (fun x ↦ Form.col x) [3, 4, 5] ++ [Form.const 0])
    (flushesOk_mono (by norm_num) k1) (by decide)
  have c3 := memoryColsC_cost P (by includes) _ (Form.prod 1 2) 6 [3, 4, 5]
    (flushesOk_mono (by norm_num) k2) (by simp)
  have e2 := formColC_cost P (by includes) 2 0 (by norm_num)
  have p2 := formProdC_cost P (by includes) 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  have mm := map_cost P (by includes) (fun x ↦ Form.col x)
    (.closure Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.lam0.costSpec P
      (by includes) a)) 18850 [3, 4, 5] (fun x _ ↦ by
      rw [appCost_fn, List.nil_append,
        Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.lam0.costEq P (by includes)]
      have := formColC_cost P (by includes) x 0 (by norm_num)
      simp only [List.length_nil]
      omega)
  have a := append_cost P (by includes) (Form.col 2 :: List.map (fun x ↦ Form.col x) [3, 4, 5])
    [Form.const 0]
  simp only [List.length_cons, List.length_nil] at mm
  have : (Form.col 2 :: List.map (fun x ↦ Form.col x) [3, 4, 5]).length = 4 := rfl
  omega

theorem flushesDerefDC_cost (hP : Includes P flushesDerefDC.costDeps) :
    machineCost P flushesDerefDC.costIdx [] ≤ 2000000 := by
  rw [flushesDerefDC.costEq P hP]
  have gl : ∀ i, [8, 9, 10].getD i 0 < 2 ^ 64 := fun i ↦ getD_lt_of_forall (by decide) (by norm_num) i
  have gc : ∀ i, i < 3 → machineCost P Auto.List.getD.c225.costIdx [encodeValue [8, 9, 10],
      encodeValue i, encodeValue 0] ≤ 60 := fun i hi ↦ by
    have := getD_cost P (by includes) [8, 9, 10] i 0 (by omega)
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hcol : ∀ c e, e < 2 ^ 31 → machineCost P Auto.LeanVM.Protocol.Verifier.Form.col.c1438.costIdx
      [encodeValue c, encodeValue e] ≤ 18836 := fun c e he ↦ formColC_cost P (by includes) c e he
  have hprod : ∀ a b e, a < 2 ^ 64 → b < 2 ^ 64 → e < 2 ^ 31 →
      machineCost P Auto.LeanVM.Protocol.Verifier.Form.prod.c1437.costIdx
        [encodeValue a, encodeValue b, encodeValue e] ≤ 18856 :=
    fun a b e ha hb he ↦ formProdC_cost P (by includes) a b e ha hb he
  have hsum : ∀ forms : List Form, forms.length ≤ 5 →
      (∀ f ∈ forms, f.terms.length ≤ 2 ∧ TermsOk f.terms) →
      machineCost P formSumC.costIdx [encodeValue forms] ≤ 15000 :=
    fun forms h1 h2 ↦ formSumC_cost P (by includes) forms h1 h2
  have tc : ∀ c e, c < 2 ^ 64 → (Form.col c e).terms.length ≤ 2 ∧ TermsOk (Form.col c e).terms :=
    fun c e hc ↦ ⟨by simp [Form.col], (col_terms c e hc).2⟩
  have tp : ∀ a b e, a < 2 ^ 64 → b < 2 ^ 64 →
      (Form.prod a b e).terms.length ≤ 2 ∧ TermsOk (Form.prod a b e).terms :=
    fun a b e ha hb ↦ ⟨by simp [Form.prod], (prod_terms a b e ha hb).2⟩
  have s0 := hsum ([Form.col ([8, 9, 10].getD 0 0), Form.prod 5 ([8, 9, 10].getD 0 0),
    Form.prod 6 ([8, 9, 10].getD 0 0)] ++ [Form.prod 5 0 2, Form.prod 6 1]) (by simp)
    (fun f hf ↦ by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact tc _ _ (gl 0)
      · exact tp _ _ _ (by norm_num) (gl 0)
      · exact tp _ _ _ (by norm_num) (gl 0)
      · exact tp _ _ _ (by norm_num) (by norm_num)
      · exact tp _ _ _ (by norm_num) (by norm_num))
  have s1 := fun i ↦ hsum [Form.col ([8, 9, 10].getD i 0), Form.prod 5 ([8, 9, 10].getD i 0),
    Form.prod 6 ([8, 9, 10].getD i 0)] (by simp) (fun f hf ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact tc _ _ (gl i)
      · exact tp _ _ _ (by norm_num) (gl i)
      · exact tp _ _ _ (by norm_num) (gl i))
  have k0 := flushesOk_empty
  have k1 := stateStep_ok k0 0 1
  have k2 := bytecode_ok k1 0 14 opDeref [Form.col 2, Form.col 3, Form.col 4, Form.col 5, Form.col 6]
  have k3 := memoryCols_ok k2 (Form.prod 1 2) 11 [7]
  have c1 := stateStepC_cost P (by includes) {} 0 1 (flushesOk_mono (by norm_num) k0)
  have c2 := bytecodeC_cost P (by includes) (({} : Flushes).stateStep 0 1) 0 14 opDeref
    [Form.col 2, Form.col 3, Form.col 4, Form.col 5, Form.col 6] (flushesOk_mono (by norm_num) k1)
    (by decide)
  have c3 := memoryColsC_cost P (by includes) _ (Form.prod 1 2) 11 [7]
    (flushesOk_mono (by norm_num) k2) (by simp)
  have c4 := fun values ↦ memoryC_cost P (by includes) _ (Form.prod 7 3) 12 values
    (flushesOk_mono (by norm_num) k3)
  have c5 := fun values ↦ memoryColsC_cost P (by includes)
    (((({} : Flushes).stateStep 0 1).bytecode 0 14 opDeref
      [Form.col 2, Form.col 3, Form.col 4, Form.col 5, Form.col 6]).memoryCols (Form.prod 1 2) 11
      [7] |>.memory (Form.prod 7 3) 12 values) (Form.prod 1 4) 13 [8, 9, 10]
    (flushesOk_mono (by norm_num) (memory_ok k3 _ _ values)) (by simp)
  have a1 := append_cost P (by includes) [Form.col ([8, 9, 10].getD 0 0),
    Form.prod 5 ([8, 9, 10].getD 0 0), Form.prod 6 ([8, 9, 10].getD 0 0)]
    [Form.prod 5 0 2, Form.prod 6 1]
  have := gc 0 (by norm_num)
  have := gc 1 (by norm_num)
  have := gc 2 (by norm_num)
  have := hcol ([8, 9, 10].getD 0 0) 0 (by norm_num)
  have := hcol ([8, 9, 10].getD 1 0) 0 (by norm_num)
  have := hcol ([8, 9, 10].getD 2 0) 0 (by norm_num)
  have := hprod 5 ([8, 9, 10].getD 0 0) 0 (by norm_num) (gl 0) (by norm_num)
  have := hprod 6 ([8, 9, 10].getD 0 0) 0 (by norm_num) (gl 0) (by norm_num)
  have := hprod 5 ([8, 9, 10].getD 1 0) 0 (by norm_num) (gl 1) (by norm_num)
  have := hprod 6 ([8, 9, 10].getD 1 0) 0 (by norm_num) (gl 1) (by norm_num)
  have := hprod 5 ([8, 9, 10].getD 2 0) 0 (by norm_num) (gl 2) (by norm_num)
  have := hprod 6 ([8, 9, 10].getD 2 0) 0 (by norm_num) (gl 2) (by norm_num)
  have := hprod 5 0 2 (by norm_num) (by norm_num) (by norm_num)
  have := hprod 6 1 0 (by norm_num) (by norm_num) (by norm_num)
  have := hprod 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  have := hprod 7 3 0 (by norm_num) (by norm_num) (by norm_num)
  have := hprod 1 4 0 (by norm_num) (by norm_num) (by norm_num)
  have := hcol 2 0 (by norm_num)
  have := hcol 3 0 (by norm_num)
  have := hcol 4 0 (by norm_num)
  have := hcol 5 0 (by norm_num)
  have := hcol 6 0 (by norm_num)
  have := s1 1
  have := s1 2
  have := c4 [Form.sum ([Form.col ([8, 9, 10].getD 0 0), Form.prod 5 ([8, 9, 10].getD 0 0),
    Form.prod 6 ([8, 9, 10].getD 0 0)] ++ [Form.prod 5 0 2, Form.prod 6 1]),
    Form.sum [Form.col ([8, 9, 10].getD 1 0), Form.prod 5 ([8, 9, 10].getD 1 0),
      Form.prod 6 ([8, 9, 10].getD 1 0)],
    Form.sum [Form.col ([8, 9, 10].getD 2 0), Form.prod 5 ([8, 9, 10].getD 2 0),
      Form.prod 6 ([8, 9, 10].getD 2 0)]]
  have := c5 [Form.sum ([Form.col ([8, 9, 10].getD 0 0), Form.prod 5 ([8, 9, 10].getD 0 0),
    Form.prod 6 ([8, 9, 10].getD 0 0)] ++ [Form.prod 5 0 2, Form.prod 6 1]),
    Form.sum [Form.col ([8, 9, 10].getD 1 0), Form.prod 5 ([8, 9, 10].getD 1 0),
      Form.prod 6 ([8, 9, 10].getD 1 0)],
    Form.sum [Form.col ([8, 9, 10].getD 2 0), Form.prod 5 ([8, 9, 10].getD 2 0),
      Form.prod 6 ([8, 9, 10].getD 2 0)]]
  simp only [List.length_cons, List.length_nil] at a1
  omega

theorem flushesJumpDC_cost (hP : Includes P flushesJumpDC.costDeps) :
    machineCost P flushesJumpDC.costIdx [] ≤ 2000000 := by
  rw [flushesJumpDC.costEq P hP]
  have hp : ∀ a b e, a < 2 ^ 64 → b < 2 ^ 64 → e < 2 ^ 31 →
      machineCost P Auto.LeanVM.Protocol.Verifier.Form.prod.c1437.costIdx
        [encodeValue a, encodeValue b, encodeValue e] ≤ 18856 :=
    fun a b e ha hb he ↦ formProdC_cost P (by includes) a b e ha hb he
  have hc : ∀ c e, e < 2 ^ 31 → machineCost P Auto.LeanVM.Protocol.Verifier.Form.col.c1438.costIdx
      [encodeValue c, encodeValue e] ≤ 18836 := fun c e he ↦ formColC_cost P (by includes) c e he
  have tp := fun a b e (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) ↦ prod_terms a b e ha hb
  have tc := fun c e (h : c < 2 ^ 64) ↦ col_terms c e h
  have add1 := formAddScaledC_cost P (by includes) (Form.prod 13 6) (Form.prod 13 0 1) 1
    (tp 13 6 0 (by norm_num) (by norm_num)).2 (tp 13 0 1 (by norm_num) (by norm_num)).2 (M := 2)
    (by simp [Form.prod])
  have add2 := formAddScaledC_cost P (by includes) (Form.prod 13 7) (Form.prod 13 1) 1
    (tp 13 7 0 (by norm_num) (by norm_num)).2 (tp 13 1 0 (by norm_num) (by norm_num)).2 (M := 2)
    (by simp [Form.prod])
  obtain ⟨l1, o1⟩ := addScaled_terms (Form.prod 13 6) (Form.prod 13 0 1) 1
  obtain ⟨l2, o2⟩ := addScaled_terms (Form.prod 13 7) (Form.prod 13 1) 1
  have add3 := formAddScaledC_cost P (by includes) ((Form.prod 13 6).add (Form.prod 13 0 1))
    (Form.col 0 1) 1 (o1 (tp 13 6 0 (by norm_num) (by norm_num)).2
      (tp 13 0 1 (by norm_num) (by norm_num)).2) (tc 0 1 (by norm_num)).2 (M := 3)
    (by unfold Form.add; simp [Form.prod, Form.col] at l1 ⊢; omega)
  have add4 := formAddScaledC_cost P (by includes) ((Form.prod 13 7).add (Form.prod 13 1))
    (Form.col 1) 1 (o2 (tp 13 7 0 (by norm_num) (by norm_num)).2
      (tp 13 1 0 (by norm_num) (by norm_num)).2) (tc 1 0 (by norm_num)).2 (M := 3)
    (by unfold Form.add; simp [Form.prod, Form.col] at l2 ⊢; omega)
  have k0 := flushesOk_empty
  have k1 := stateDerived_ok k0 0 1 (((Form.prod 13 6).add (Form.prod 13 0 1)).add (Form.col 0 1))
    (((Form.prod 13 7).add (Form.prod 13 1)).add (Form.col 1))
  have k2 := bytecode_ok k1 0 11 opJump [Form.col 2, Form.col 3, Form.col 4, Form.const 0,
    Form.const 0]
  have k3 := memoryCols_ok k2 (Form.prod 1 2) 8 [5]
  have k4 := memoryCols_ok k3 (Form.prod 1 3) 9 [6]
  have c1 := stateDerivedC_cost P (by includes) {} 0 1
    (((Form.prod 13 6).add (Form.prod 13 0 1)).add (Form.col 0 1))
    (((Form.prod 13 7).add (Form.prod 13 1)).add (Form.col 1)) (flushesOk_mono (by norm_num) k0)
  have c2 := bytecodeC_cost P (by includes) _ 0 11 opJump
    [Form.col 2, Form.col 3, Form.col 4, Form.const 0, Form.const 0] (flushesOk_mono (by norm_num) k1)
    (by decide)
  have c3 := memoryColsC_cost P (by includes) _ (Form.prod 1 2) 8 [5]
    (flushesOk_mono (by norm_num) k2) (by simp)
  have c4 := memoryColsC_cost P (by includes) _ (Form.prod 1 3) 9 [6]
    (flushesOk_mono (by norm_num) k3) (by simp)
  have c5 := memoryColsC_cost P (by includes) _ (Form.prod 1 4) 10 [7]
    (flushesOk_mono (by norm_num) k4) (by simp)
  have := hp 13 6 0 (by norm_num) (by norm_num) (by norm_num)
  have := hp 13 0 1 (by norm_num) (by norm_num) (by norm_num)
  have := hp 13 7 0 (by norm_num) (by norm_num) (by norm_num)
  have := hp 13 1 0 (by norm_num) (by norm_num) (by norm_num)
  have := hp 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  have := hp 1 3 0 (by norm_num) (by norm_num) (by norm_num)
  have := hp 1 4 0 (by norm_num) (by norm_num) (by norm_num)
  have := hc 0 1 (by norm_num)
  have := hc 1 0 (by norm_num)
  have := hc 2 0 (by norm_num)
  have := hc 3 0 (by norm_num)
  have := hc 4 0 (by norm_num)
  have e1 : (Form.prod 13 0 1).terms.length = 1 := rfl
  have e2 : (Form.prod 13 1).terms.length = 1 := rfl
  have e3 : (Form.col 0 1).terms.length = 1 := rfl
  have e4 : (Form.col 1).terms.length = 1 := rfl
  omega

/-! ## The `KECCAK` table's flushes -/

theorem layoutLimbCoreC_cost (hP : Includes P layoutLimbCoreC.costDeps) (a b : Option ℕ) (flag : ℕ)
    (ha : ∀ x, a = some x → x < 2 ^ 64) (hb : ∀ x, b = some x → x < 2 ^ 64) (hf : flag < 2 ^ 64) :
    machineCost P layoutLimbCoreC.costIdx [encodeValue a, encodeValue b, encodeValue flag] ≤
      100000 := by
  rw [layoutLimbCoreC.costEq P hP]
  have tc := fun c e (h : c < 2 ^ 64) ↦ col_terms c e h
  have tp := fun a b e (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) ↦ prod_terms a b e ha hb
  rcases a with _ | x <;> rcases b with _ | y
  · simp only; omega
  · have hy := hb y rfl
    have := formProdC_cost P (by includes) flag y 0 hf hy (by norm_num)
    have := formSumC_cost P (by includes) [Form.prod flag y] (by simp) (fun f hf' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      subst hf'; exact ⟨by simp [Form.prod], (tp _ _ 0 hf hy).2⟩)
    simp only; omega
  · have hx := ha x rfl
    have := formColC_cost P (by includes) x 0 (by norm_num)
    have := formProdC_cost P (by includes) flag x 0 hf hx (by norm_num)
    have := formSumC_cost P (by includes) [Form.col x, Form.prod flag x] (by simp) (fun f hf' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl
      · exact ⟨by simp [Form.col], (tc _ 0 hx).2⟩
      · exact ⟨by simp [Form.prod], (tp _ _ 0 hf hx).2⟩)
    simp only; omega
  · have hx := ha x rfl
    have hy := hb y rfl
    have := formColC_cost P (by includes) x 0 (by norm_num)
    have := formProdC_cost P (by includes) flag x 0 hf hx (by norm_num)
    have := formProdC_cost P (by includes) flag y 0 hf hy (by norm_num)
    have := formSumC_cost P (by includes) [Form.col x, Form.prod flag x, Form.prod flag y] (by simp)
      (fun f hf' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
        rcases hf' with rfl | rfl | rfl
        · exact ⟨by simp [Form.col], (tc _ 0 hx).2⟩
        · exact ⟨by simp [Form.prod], (tp _ _ 0 hf hx).2⟩
        · exact ⟨by simp [Form.prod], (tp _ _ 0 hf hy).2⟩)
    simp only
    rw [limbs_of_lt hx, limbs_of_lt hy, max_self]
    split <;> omega

theorem layoutLimbDC_cost (hP : Includes P layoutLimbDC.costDeps) (even odd : Option ℕ) (flag : ℕ)
    (missing : Option ℕ) (he : ∀ x, even = some x → x < 2 ^ 64)
    (ho : ∀ x, odd = some x → x < 2 ^ 64) (hm : ∀ x, missing = some x → x < 2 ^ 64)
    (hf : flag < 2 ^ 64) :
    machineCost P layoutLimbDC.costIdx [encodeValue even, encodeValue odd, encodeValue flag,
      encodeValue missing] ≤ 100020 := by
  rw [layoutLimbDC.costEq P hP]
  have := layoutLimbCoreC_cost P (by includes) (Option.casesOn even missing fun val ↦ some val)
    (Option.casesOn odd missing fun val ↦ some val) flag
    (fun x hx ↦ by cases even <;> simp at hx <;> [exact hm x hx; exact hx ▸ he _ rfl])
    (fun x hx ↦ by cases odd <;> simp at hx <;> [exact hm x hx; exact hx ▸ ho _ rfl]) hf
  rcases even <;> rcases odd <;> simp only at this ⊢ <;> omega

theorem cellLanes_le : ∀ (odd : Bool) (c : ℕ), c < 13 →
    (∀ x, (Semantics.cellLanes odd c).1 = some x → x ≤ 24) ∧
      (∀ x, (Semantics.cellLanes odd c).2 = some x → x ≤ 24) := by
  decide

theorem cellLanesC_cost (hP : Includes P Auto.LeanVM.Semantics.cellLanes.c292.costDeps) (odd : Bool)
    (c : ℕ) (hc : c < 13) :
    machineCost P Auto.LeanVM.Semantics.cellLanes.c292.costIdx [encodeValue odd, encodeValue c] ≤ 40 := by
  rw [Auto.LeanVM.Semantics.cellLanes.c292.costEq P hP]
  simp (disch := omega) only [limbs_of_lt, max_self]
  split_ifs <;> omega

theorem laneMapC_cost (hP : Includes P Auto.Option.map.c194.costDeps)
    (hP' : Includes P Auto.List.sum.c244.lam0.costDeps) (lanes : ℕ) (o : Option ℕ) (hl : lanes ≤ 40)
    (ho : ∀ a, o = some a → a ≤ 24) :
    machineCost P Auto.Option.map.c194.costIdx [.closure Auto.List.sum.c244.lam0.costIdx
      [encodeValue lanes], encodeValue o] ≤ 20 :=
  (optionMap_cost P hP (fun x ↦ lanes + x)
    (.closure Auto.List.sum.c244.lam0.costIdx [encodeValue lanes])
    (fun a ↦ RunsApp.of_spec (Auto.List.sum.c244.lam0.costSpec P hP' lanes a)) 12 o
    (fun a ha ↦ by
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      rw [Auto.List.sum.c244.lam0.costEq P hP']
      have := ho a ha
      simp (disch := omega) only [limbs_of_lt, max_self]
      simp only [List.length_cons, List.length_nil]
      omega)).trans (by norm_num)

theorem limbParts_cost (hP : Includes P cellValuesDC.lam0.costDeps) (flag : ℕ)
    (missing : Option ℕ) (lanes : ℕ) (o1 o2 : Option ℕ) (hf : flag < 2 ^ 64)
    (hm : ∀ x, missing = some x → x < 2 ^ 64) (hl : lanes ≤ 40) (h1 : ∀ a, o1 = some a → a ≤ 24)
    (h2 : ∀ a, o2 = some a → a ≤ 24) :
    machineCost P Auto.Option.map.c194.costIdx [.closure Auto.List.sum.c244.lam0.costIdx
        [encodeValue lanes], encodeValue o1] +
      machineCost P Auto.Option.map.c194.costIdx [.closure Auto.List.sum.c244.lam0.costIdx
        [encodeValue lanes], encodeValue o2] +
      machineCost P layoutLimbDC.costIdx [encodeValue (Option.map (fun x ↦ lanes + x) o1),
        encodeValue (Option.map (fun x ↦ lanes + x) o2), encodeValue flag, encodeValue missing] ≤
      100060 := by
  have m1 := laneMapC_cost P (by includes) (by includes) lanes o1 hl h1
  have m2 := laneMapC_cost P (by includes) (by includes) lanes o2 hl h2
  have lc := layoutLimbDC_cost P (by includes) (Option.map (fun x ↦ lanes + x) o1)
    (Option.map (fun x ↦ lanes + x) o2) flag missing
    (fun x hx ↦ by obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hx; have := h1 a ha; omega)
    (fun x hx ↦ by obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hx; have := h2 a ha; omega) hm hf
  omega

theorem keccakLimbC_cost (hP : Includes P cellValuesDC.lam0.costDeps) (flag : ℕ)
    (missing : Option ℕ) (lanes cell h : ℕ) (hf : flag < 2 ^ 64)
    (hm : ∀ x, missing = some x → x < 2 ^ 64) (hl : lanes ≤ 40) (hc : cell < 13) (hh : h < 2) :
    machineCost P cellValuesDC.lam0.costIdx [encodeValue flag, encodeValue missing,
      encodeValue lanes, encodeValue cell, encodeValue h] ≤ 100200 := by
  rw [cellValuesDC.lam0.costEq P hP, limbs_of_lt (by omega : h < 2 ^ 64)]
  have c1 := cellLanesC_cost P (by includes) false cell hc
  have c2 := cellLanesC_cost P (by includes) true cell hc
  obtain ⟨b1, b2⟩ := cellLanes_le false cell hc
  obtain ⟨b3, b4⟩ := cellLanes_le true cell hc
  split_ifs
  · have := limbParts_cost P (by includes) flag missing lanes _ _ hf hm hl b1 b3
    omega
  · have := limbParts_cost P (by includes) flag missing lanes _ _ hf hm hl b2 b4
    omega

theorem cellValuesDC_cost (hP : Includes P cellValuesDC.costDeps) (flag : ℕ) (missing : Option ℕ)
    (lanes cell : ℕ) (hf : flag < 2 ^ 64) (hm : ∀ x, missing = some x → x < 2 ^ 64) (hl : lanes ≤ 40)
    (hc : cell < 13) :
    machineCost P cellValuesDC.costIdx [encodeValue flag, encodeValue missing, encodeValue lanes,
      encodeValue cell] ≤ 200600 := by
  rw [cellValuesDC.costEq P hP]
  have m := map_cost P (by includes) _ (.closure cellValuesDC.lam0.costIdx
      [encodeValue flag, encodeValue missing, encodeValue lanes, encodeValue cell])
    (fun h ↦ RunsApp.of_spec (cellValuesDC.lam0.costSpec P (by includes) flag missing lanes cell h))
    100210 [0, 1] (fun h hh ↦ by
      have hh : h < 2 := by simp at hh; omega
      rw [appCost_fn]
      simp only [List.cons_append, List.nil_append]
      have := keccakLimbC_cost P (by includes) flag missing lanes cell h hf hm hl hc hh
      simp only [List.length_cons, List.length_nil]
      omega)
  simp only [List.length_cons, List.length_nil] at m
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add m
    ((append_cost P (by includes) _ _).trans (show _ ≤ 25 by simp))) 41) (by norm_num)

theorem cellValuesD_length (flag : ℕ) (missing : Option ℕ) (lanes cell : ℕ) :
    (cellValuesD flag missing lanes cell).length = 3 := by simp [cellValuesD]

theorem keccakCellC_cost (hP : Includes P flushesKeccakDC.lam0.lam0.costDeps) (flag : ℕ)
    (missing : Option ℕ) (lanes side : ℕ) (f : Flushes) (cell : ℕ) (hf : flag < 2 ^ 64)
    (hm : ∀ x, missing = some x → x < 2 ^ 64) (hl : lanes ≤ 40) (hs : side < 2) (hc : cell < 13)
    (hfl : FlushesOk 60 f) :
    machineCost P flushesKeccakDC.lam0.lam0.costIdx [encodeValue flag, encodeValue missing,
      encodeValue lanes, encodeValue side, encodeValue [2, 3, 4, 5], encodeValue f,
      encodeValue cell] ≤ 330000 := by
  rw [flushesKeccakDC.lam0.lam0.costEq P hP]
  have cv := cellValuesDC_cost P (by includes) flag missing lanes cell hf hm hl hc
  have hmem := fun address ↦ memoryC_cost P (by includes) f address
    (65 + 13 * side + cell) (cellValuesD flag missing lanes cell) hfl
  have hif := fun flag' address (h' : flag' < 2 ^ 64) ↦ memoryIfC_cost P (by includes) f flag'
    address (65 + 13 * side + cell) (cellValuesD flag missing lanes cell) hfl h' (by omega)
  have hp := fun a b e (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (he : e < 2 ^ 31) ↦
    formProdC_cost P (by includes) a b e ha hb he
  have hg := getD_cost P (by includes) [2, 3, 4, 5] cell 0 (by omega)
  have hgl : [2, 3, 4, 5].getD cell 0 < 2 ^ 64 := getD_lt_of_forall (by decide) (by norm_num) cell
  simp only [List.length_cons, List.length_nil] at hg
  simp (disch := omega) only [limbs_of_lt, max_self]
  split_ifs <;> first
    | (have := hp 1 ([2, 3, 4, 5].getD cell 0) 0 (by norm_num) hgl (by norm_num)
       have := hmem (Form.prod 1 ([2, 3, 4, 5].getD cell 0)); omega)
    | (have := hp 1 6 (cell - 4) (by norm_num) (by norm_num) (by omega)
       have := hmem (Form.prod 1 6 (cell - 4)); omega)
    | (have := hp 1 7 0 (by norm_num) (by norm_num) (by norm_num)
       have := hmem (Form.prod 1 7); omega)
    | (have := hp 1 8 (cell - 9) (by norm_num) (by norm_num) (by omega)
       have := hmem (Form.prod 1 8 (cell - 9)); omega)
    | (have := hp 1 9 0 (by norm_num) (by norm_num) (by norm_num)
       have := hmem (Form.prod 1 9); omega)
    | (have := hp 1 9 cell (by norm_num) (by norm_num) (by omega)
       have := hif 12 (Form.prod 1 9 cell) (by norm_num); omega)
    | (have := hp 1 9 cell (by norm_num) (by norm_num) (by omega)
       have := hif 13 (Form.prod 1 9 cell) (by norm_num); omega)

theorem foldl_flushesOk {β : Type} (g : Flushes → β → Flushes)
    (hg : ∀ n f b, FlushesOk n f → FlushesOk (n + 1) (g f b)) :
    ∀ (l : List β) (n : ℕ) (f : Flushes), FlushesOk n f → FlushesOk (n + l.length) (l.foldl g f)
  | [], n, f, h => by simpa using h
  | b :: l, n, f, h => by
    rw [List.foldl_cons, List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega]
    exact foldl_flushesOk g hg l (n + 1) (g f b) (hg n f b h)

theorem keccakCell_ok (flag : ℕ) (missing : Option ℕ) (lanes side : ℕ) (n : ℕ) (f : Flushes)
    (cell : ℕ) (hf : FlushesOk n f) :
    FlushesOk (n + 1) (let values := cellValuesD flag missing lanes cell
      let count := 65 + 13 * side + cell
      if side = 0 then f.memory (if cell < 4 then Form.prod 1 ([2, 3, 4, 5].getD cell 0)
          else if cell < 8 then Form.prod 1 6 (cell - 4) else if cell = 8 then Form.prod 1 7
          else Form.prod 1 8 (cell - 9)) count values
      else if cell = 0 then f.memory (Form.prod 1 9) count values
      else f.memoryIf (if cell = 1 then 12 else 13) (Form.prod 1 9 cell) count values) := by
  dsimp only
  split_ifs
  all_goals first | exact memory_ok hf _ _ _ | exact memoryIf_ok hf _ _ _ _

theorem keccakSideC_cost (hP : Includes P flushesKeccakDC.lam0.costDeps) (f : Flushes)
    (x : (ℕ × ℕ × Option ℕ) × ℕ) (hx : x ∈ [(15, 10, some 14), (40, 11, none)].zipIdx) {n : ℕ}
    (hn : n + 13 ≤ 60) (hf : FlushesOk n f) :
    machineCost P flushesKeccakDC.lam0.costIdx [encodeValue [2, 3, 4, 5], encodeValue f,
      encodeValue x] ≤ 4300000 := by
  rw [flushesKeccakDC.lam0.costEq P hP]
  obtain ⟨⟨lanes, flag, missing⟩, side⟩ := x
  have hx' : (lanes = 15 ∧ flag = 10 ∧ missing = some 14 ∧ side = 0) ∨
      (lanes = 40 ∧ flag = 11 ∧ missing = none ∧ side = 1) := by
    simp [List.zipIdx] at hx; tauto
  have hl : lanes ≤ 40 := by omega
  have hfl : flag < 2 ^ 64 := by omega
  have hs : side < 2 := by omega
  have hm : ∀ y, missing = some y → y < 2 ^ 64 := fun y hy ↦ by
    rcases hx' with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
    · simp at hy; omega
    · simp at hy
  dsimp only
  have r := rangeLoop_cost P (by includes) 13 [] (by norm_num)
  have g := listFoldl_le_idx P (by includes) _ (.closure flushesKeccakDC.lam0.lam0.costIdx
      [encodeValue flag, encodeValue missing, encodeValue lanes, encodeValue side,
        encodeValue [2, 3, 4, 5]])
    (fun a b ↦ RunsApp.of_spec (flushesKeccakDC.lam0.lam0.costSpec P (by includes) flag missing
      lanes side [2, 3, 4, 5] a b)) 330010
    (fun k (acc : Flushes) ↦ k ≤ 13 ∧ FlushesOk (n + 13 - k) acc) (List.range 13)
    (fun k acc ⟨hk, hacc⟩ cell hc ↦ by
      have hc := List.mem_range.1 hc
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have := keccakCell_ok flag missing lanes side _ acc cell hacc
        exact flushesOk_mono (by omega) this
      · rw [appCost_fn]
        simp only [List.cons_append, List.nil_append]
        have := keccakCellC_cost P (by includes) flag missing lanes side acc cell hfl hm hl hs hc
          (flushesOk_mono (by omega) hacc)
        simp only [List.length_cons, List.length_nil]
        omega) (List.range 13) f (fun _ h ↦ h)
    ⟨by simp, by simpa using hf⟩
  simp only [List.length_range] at g
  omega

theorem flushesKeccakDC_cost (hP : Includes P flushesKeccakDC.costDeps) :
    machineCost P flushesKeccakDC.costIdx [] ≤ 12000000 := by
  rw [flushesKeccakDC.costEq P hP]
  have k0 := flushesOk_empty
  have k1 := stateStep_ok k0 0 1
  have k2 := bytecode_ok k1 0 91 opKeccak
    ((([2, 3, 4, 5] : List ℕ) ++ [6, 7, 8, 9, 10, 11, 12, 13]).map fun x ↦ Form.col x)
  have c1 := stateStepC_cost P (by includes) {} 0 1 (flushesOk_mono (by norm_num) k0)
  have c2 := bytecodeC_cost P (by includes) (({} : Flushes).stateStep 0 1) 0 91 opKeccak
    ((([2, 3, 4, 5] : List ℕ) ++ [6, 7, 8, 9, 10, 11, 12, 13]).map fun x ↦ Form.col x)
    (flushesOk_mono (by norm_num) k1) (by decide)
  have a1 := append_cost P (by includes) ([2, 3, 4, 5] : List ℕ) [6, 7, 8, 9, 10, 11, 12, 13]
  have mm := map_cost P (by includes) (fun x ↦ Form.col x)
    (.closure Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.lam0.costSpec P
      (by includes) a)) 18850 ([2, 3, 4, 5] ++ [6, 7, 8, 9, 10, 11, 12, 13]) (fun x _ ↦ by
      rw [appCost_fn, List.nil_append,
        Auto.LeanVM.Protocol.Verifier.Flushes.memoryCols.c1450.lam0.costEq P (by includes)]
      have := formColC_cost P (by includes) x 0 (by norm_num)
      simp only [List.length_nil]
      omega)
  have z := zipIdx_cost P (by includes) [(15, 10, some 14), (40, 11, none)] 0 (by norm_num)
  have g := listFoldl_le_idx P (by includes) _ (.closure flushesKeccakDC.lam0.costIdx
      [encodeValue [2, 3, 4, 5]])
    (fun a b ↦ RunsApp.of_spec (flushesKeccakDC.lam0.costSpec P (by includes) [2, 3, 4, 5] a b))
    4300010 (fun k (acc : Flushes) ↦ k ≤ 2 ∧ FlushesOk (28 - 13 * k) acc)
    [(15, 10, some 14), (40, 11, none)].zipIdx
    (fun k acc ⟨hk, hacc⟩ x hx ↦ by
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · obtain ⟨⟨lanes, flag, missing⟩, side⟩ := x
        dsimp only
        have := foldl_flushesOk _ (fun n f c h ↦ keccakCell_ok flag missing lanes side n f c h)
          (List.range 13) _ acc hacc
        rw [List.length_range] at this
        exact flushesOk_mono (by omega) this
      · rw [appCost_fn]
        simp only [List.cons_append, List.nil_append]
        have := keccakSideC_cost P (by includes) acc x hx (n := 28 - 13 * (k + 1)) (by omega) hacc
        simp only [List.length_cons, List.length_nil]
        omega)
    [(15, 10, some 14), (40, 11, none)].zipIdx
    ((({} : Flushes).stateStep 0 1).bytecode 0 91 opKeccak
      ((([2, 3, 4, 5] : List ℕ) ++ [6, 7, 8, 9, 10, 11, 12, 13]).map fun x ↦ Form.col x))
    (fun _ h ↦ h) ⟨by simp, flushesOk_mono (by norm_num) k2⟩
  have hz : [(15, 10, some 14), (40, 11, none)].zipIdx.length = 2 := rfl
  have hz' : ([(15, 10, some 14), (40, 11, none)] : List ((ℕ × ℕ × Option ℕ))).length = 2 := rfl
  have h12 : ([2, 3, 4, 5] ++ [6, 7, 8, 9, 10, 11, 12, 13] : List ℕ).length = 12 := rfl
  have h4 : ([2, 3, 4, 5] : List ℕ).length = 4 := rfl
  rw [hz] at g
  rw [hz'] at z
  rw [h12] at mm
  rw [h4] at a1
  omega

theorem tableBusDC_cost (hP : Includes P tableBusDC.costDeps) :
    machineCost P tableBusDC.costIdx [] ≤ 30000000 := by
  rw [tableBusDC.costEq P hP]
  have := flushesArithDC_cost P (by includes) 0 false (by norm_num)
  have := flushesArithDC_cost P (by includes) 1 true (by norm_num)
  have := flushesSetDC_cost P (by includes)
  have := flushesDerefDC_cost P (by includes)
  have := flushesJumpDC_cost P (by includes)
  have := flushesKeccakDC_cost P (by includes)
  have r := rangeLoop_cost P (by includes) 27 [] (by norm_num)
  have m := map_cost P (by includes) (65 + ·) (.closure tableBusDC.lam0.costIdx [])
    (fun a ↦ RunsApp.of_spec (tableBusDC.lam0.costSpec P (by includes) a)) 5 (List.range 27)
    (fun x hx ↦ by
      have := List.mem_range.1 hx
      rw [appCost_fn, List.nil_append, tableBusDC.lam0.costEq P (by includes)]
      simp (disch := omega) only [limbs_of_lt, max_self, List.length_nil]
      omega)
  simp only [List.length_range] at m
  omega

/-! ## The bus blocks and the layout -/

theorem tableBusD_sizes : ∀ x ∈ tableBusD, x.2.1.push.length ≤ 30 ∧ x.2.1.pull.length ≤ 30 ∧
    x.2.2.length ≤ 27 := by
  decide +kernel

theorem busBlocksDC_cost (hP : Includes P busBlocksDC.costDeps) (heights rows : List ℕ)
    (hh : ∀ x ∈ heights, x < 2 ^ 64) (hr : ∀ x ∈ rows, x < 2 ^ 64) (hhl : heights.length ≤ 6) :
    machineCost P busBlocksDC.costIdx [encodeValue heights, encodeValue rows] ≤ 40000000 := by
  rw [busBlocksDC.costEq P hP]
  have t := tableBusDC_cost P (by includes)
  have z1 := listZipWith_le P (by includes) (fun a b ↦ (a, b)) (.closure busBlocksDC.lam1.costIdx [])
    (fun a b ↦ RunsApp.of_spec (busBlocksDC.lam1.costSpec P (by includes) a b)) 5 heights rows
    (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, busBlocksDC.lam1.costEq P (by includes)]; simp)
  have z2 := listZipWith_le P (by includes) (fun a b ↦ (a, b)) (.closure busBlocksDC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (busBlocksDC.lam0.costSpec P (by includes) a b)) 5 tableBusD
    (heights.zip rows) (fun a _ b _ ↦ by
      rw [appCost_fn, List.nil_append, busBlocksDC.lam0.costEq P (by includes)]; simp)
  have hl6 : tableBusD.length = 6 := rfl
  have hz : (tableBusD.zip (heights.zip rows)).length ≤ 6 := by
    rw [List.length_zip]; exact le_trans (min_le_left _ _) (by rw [hl6])
  have hmem : ∀ x ∈ tableBusD.zip (heights.zip rows), x.1.2.1.push.length ≤ 30 ∧
      x.1.2.1.pull.length ≤ 30 ∧ x.1.2.2.length ≤ 27 ∧ x.2.1 < 2 ^ 64 ∧ x.2.2 < 2 ^ 64 ∧
      x.1.1 < 2 ^ 64 := fun x hx ↦ by
    have h1 := tableBusD_sizes x.1 (List.of_mem_zip hx).1
    have h2 := List.of_mem_zip (List.of_mem_zip hx).2
    have ho : ∀ y ∈ tableBusD, y.1 < 2 ^ 64 := by decide +kernel
    exact ⟨h1.1, h1.2.1, h1.2.2, hh _ h2.1, hr _ h2.2, ho _ (List.of_mem_zip hx).1⟩
  have m2 := map_cost P (by includes) _ (.closure busBlocksDC.lam2.costIdx [])
    (fun a ↦ RunsApp.of_spec (busBlocksDC.lam2.costSpec P (by includes) a)) 800
    (tableBusD.zip (heights.zip rows)) (fun x hx ↦ by
      obtain ⟨⟨op, fl, cc⟩, h, n⟩ := x
      obtain ⟨p1, p2, -, -, -, -⟩ := hmem _ hx
      simp only at p1
      rw [appCost_fn, List.nil_append, busBlocksDC.lam2.costEq P (by includes)]
      dsimp only
      have := map_cost P (by includes) _ (.closure busBlocksDC.lam2.lam0.costIdx
          [encodeValue h, encodeValue n, encodeValue op])
        (fun a ↦ RunsApp.of_spec (busBlocksDC.lam2.lam0.costSpec P (by includes) h n op a)) 12 fl.push
        (fun c _ ↦ by
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [busBlocksDC.lam2.lam0.costEq P (by includes)]
          simp)
      have : (12 + 13) * fl.push.length ≤ 25 * 30 := Nat.mul_le_mul_left _ p1
      simp only [List.length_nil]
      omega)
  have m3 := map_cost P (by includes) _ (.closure busBlocksDC.lam3.costIdx [])
    (fun a ↦ RunsApp.of_spec (busBlocksDC.lam3.costSpec P (by includes) a)) 800
    (tableBusD.zip (heights.zip rows)) (fun x hx ↦ by
      obtain ⟨⟨op, fl, cc⟩, h, n⟩ := x
      obtain ⟨-, p2, -, -, -, -⟩ := hmem _ hx
      simp only at p2
      rw [appCost_fn, List.nil_append, busBlocksDC.lam3.costEq P (by includes)]
      dsimp only
      have := map_cost P (by includes) _ (.closure busBlocksDC.lam2.lam0.costIdx
          [encodeValue h, encodeValue n, encodeValue op])
        (fun a ↦ RunsApp.of_spec (busBlocksDC.lam2.lam0.costSpec P (by includes) h n op a)) 12 fl.pull
        (fun c _ ↦ by
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [busBlocksDC.lam2.lam0.costEq P (by includes)]
          simp)
      have : (12 + 13) * fl.pull.length ≤ 25 * 30 := Nat.mul_le_mul_left _ p2
      simp only [List.length_nil]
      omega)
  have m4 := map_cost P (by includes) _ (.closure busBlocksDC.lam4.costIdx [])
    (fun a ↦ RunsApp.of_spec (busBlocksDC.lam4.costSpec P (by includes) a)) 600000
    (tableBusD.zip (heights.zip rows)) (fun x hx ↦ by
      obtain ⟨⟨op, fl, cc⟩, h, n⟩ := x
      obtain ⟨-, -, p3, -, -, -⟩ := hmem _ hx
      simp only at p3
      rw [appCost_fn, List.nil_append, busBlocksDC.lam4.costEq P (by includes)]
      dsimp only
      have := map_cost P (by includes) _ (.closure busBlocksDC.lam4.lam0.costIdx
          [encodeValue h, encodeValue n, encodeValue op])
        (fun a ↦ RunsApp.of_spec (busBlocksDC.lam4.lam0.costSpec P (by includes) h n op a)) 18860 cc
        (fun l _ ↦ by
          rw [appCost_fn]
          simp only [List.cons_append, List.nil_append]
          rw [busBlocksDC.lam4.lam0.costEq P (by includes)]
          have := formColC_cost P (by includes) l 0 (by norm_num)
          simp only [List.length_cons, List.length_nil]
          omega)
      have : (18860 + 13) * cc.length ≤ 18873 * 27 := Nat.mul_le_mul_left _ p3
      simp only [List.length_nil]
      omega)
  have : (800 + 13) * (tableBusD.zip (heights.zip rows)).length ≤ 813 * 6 :=
    Nat.mul_le_mul_left _ hz
  have : (600000 + 13) * (tableBusD.zip (heights.zip rows)).length ≤ 600013 * 6 :=
    Nat.mul_le_mul_left _ hz
  have hmin1 : (5 + 19) * min heights.length rows.length ≤ 24 * 6 :=
    Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) hhl)
  have hmin2 : (5 + 19) * min tableBusD.length (heights.zip rows).length ≤ 24 * 6 :=
    Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) (by rw [hl6]))
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t z1) z2) m2)
      (flatten_cost P (by includes) 30 _ ?_)) m3) (flatten_cost P (by includes) 30 _ ?_)) m4)
    (flatten_cost P (by includes) 27 _ ?_)) 26) ?_
  · intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    obtain ⟨p1, -⟩ := hmem x hx
    obtain ⟨⟨op, fl, cc⟩, h, n⟩ := x
    simpa using p1
  · intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    obtain ⟨-, p2, -⟩ := hmem x hx
    obtain ⟨⟨op, fl, cc⟩, h, n⟩ := x
    simpa using p2
  · intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    obtain ⟨-, -, p3, -⟩ := hmem x hx
    obtain ⟨⟨op, fl, cc⟩, h, n⟩ := x
    simpa using p3
  · simp only [List.length_map]
    have : (11 * 30 + 11) * (tableBusD.zip (heights.zip rows)).length ≤ 341 * 6 :=
      Nat.mul_le_mul_left _ hz
    have : (11 * 27 + 11) * (tableBusD.zip (heights.zip rows)).length ≤ 308 * 6 :=
      Nat.mul_le_mul_left _ hz
    omega


open LeanVM.Cost.Extractor in
theorem buildLayoutC_cost (hP : Includes P buildLayoutC.costDeps) (bytecode : List K)
    (logMemory : ℕ) (tableRows : List ℕ) (hb : bytecode.length < 2 ^ 63) (hm : logMemory < 2 ^ 64)
    (hr : ∀ r ∈ tableRows, r < 2 ^ 64) (hrl : tableRows.length ≤ 6) :
    machineCost P buildLayoutC.costIdx [encodeValue bytecode, encodeValue logMemory, encodeValue tableRows] ≤
      8 * bytecode.length + 1017200000 := by
  rw [buildLayoutC.costEq P hP]
  have hbl := length_cost P (by includes) bytecode (by omega)
  have hls := log2Strict_cost P (by includes) bytecode.length (by omega)
  cases hlog : log2Strict bytecode.length with
  | none => simp only; omega
  | some val =>
    simp only
    have hval := log2Strict_le (by omega) hlog
    have hall := all_cost P (by includes) (fun x : ℕ ↦ decide (x ≤ 2 ^ 30))
      (.closure LeanVM.Cost.Extractor.buildLayoutLiteC.lam0.costIdx [])
      (fun x ↦ RunsApp.of_spec (LeanVM.Cost.Extractor.buildLayoutLiteC.lam0.costSpec P (by includes) x)) 7 tableRows
      (fun x hx ↦ by
        rw [appCost_fn, List.length_nil, Nat.add_zero, List.nil_append, LeanVM.Cost.Extractor.buildLayoutLiteC.lam0.costEq P (by includes),
          limbs_of_lt (hr x hx), limbs_of_lt (by norm_num : 1 <<< 30 < 2 ^ 64),
          limbs_of_lt (by norm_num : (2 : ℕ) ^ 30 < 2 ^ 64)]
        simp)
    have hlr := length_cost P (by includes) tableRows (by omega)
    simp only [busBits, FastLib.tablesLength, limbs_of_lt hm, limbs_of_lt (by omega : val < 2 ^ 64),
      limbs_of_lt (by omega : val - 4 < 2 ^ 64), limbs_of_lt (by omega : tableRows.length < 2 ^ 64),
      limbs_of_lt (by norm_num : (4 : ℕ) < 2 ^ 64), max_self]
    have h6 : limbCount 6 = 1 := limbs_of_lt (by norm_num)
    by_cases hc : 4 ≤ val ∧ 1 ≤ logMemory ∧ logMemory ≤ 30 ∧
        (tableRows.all fun x ↦ decide (x ≤ 2 ^ 30)) = true ∧ val - 4 ≤ 30 ∧ tableRows.length = 6
    · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
      have hr30 : ∀ r ∈ tableRows, r ≤ 2 ^ 30 := fun r hr' ↦ by
        have := List.all_eq_true.1 c4 r hr'; simpa using this
      set heights := List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows
        tableLogFloors with hheights
      obtain ⟨hhl, hhm⟩ := heights_facts tableRows hr30
      have hhl' : heights.length ≤ 6 := hhl
      have hhD : ∀ i, heights.getD i 0 ≤ 30 := fun i ↦ by
        rcases getD_mem_or heights i 0 with h' | h'
        · exact hhm _ h'
        · rw [h']; omega
      have htf : machineCost P LeanVM.Cost.Extractor.tableLogFloorsC.costIdx [] = 25 := LeanVM.Cost.Extractor.tableLogFloorsC.costEq P (by includes)
      have hzip := listZipWith_le P (by includes) (fun rows floor ↦ max (log2Ceil rows) floor)
        (.closure LeanVM.Cost.Extractor.buildLayoutLiteC.lam1.costIdx [])
        (fun r f ↦ RunsApp.of_spec (LeanVM.Cost.Extractor.buildLayoutLiteC.lam1.costSpec P (by includes) r f)) 1555
        tableRows tableLogFloors (fun r hr' f hf ↦ by
          rw [tableLogFloors_eq] at hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          have hf9 : f ≤ 9 := by rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [appCost_fn, List.length_nil, Nat.add_zero, List.nil_append, LeanVM.Cost.Extractor.buildLayoutLiteC.lam1.costEq P (by includes)]
          have hb1 := bitLength_cost P (by includes) (r - 1) (by have := hr r hr'; omega)
          have hl := log2Ceil_lt (hr r hr')
          rw [limbs_of_lt (hr r hr'), limbs_of_lt (by omega : log2Ceil r < 2 ^ 64),
            limbs_of_lt (by omega : f < 2 ^ 64)]
          simp only [max_self]
          split_ifs <;> omega)
      have hgk := getD_cost P (by includes) heights opKeccak 0 (by simp [opKeccak])
      have hb49 := bitLength_cost P (by includes) (25 * keccakSegments - 1)
        (by simp [keccakSegments, keccakDepth])
      have hmap := map_cost P (by includes)
        (fun p : ℕ × ℕ ↦ List.replicate p.1 (heights.getD p.2 0))
        (.closure LeanVM.Cost.Extractor.buildLayoutLiteC.lam2.costIdx [encodeValue heights])
        (fun p ↦ RunsApp.of_spec (LeanVM.Cost.Extractor.buildLayoutLiteC.lam2.costSpec P (by includes) heights p)) 1493
        [(15, 0), (15, 1), (8, 2), (15, 3), (14, 4), (92, 5)] (fun p hp ↦ by
          have hp1 : p.1 ≤ 92 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          rw [appCost_fn, List.length_singleton, List.cons_append, List.nil_append,
            LeanVM.Cost.Extractor.buildLayoutLiteC.lam2.costEq P (by includes)]
          have g := getD_cost P (by includes) heights p.2 0 (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have rp := replicate_cost P (by includes) (heights.getD p.2 0) p.1 (by omega)
          omega)
      have hflat := (flatten_cost_length P (by includes)
        ((List.map (fun p : ℕ × ℕ ↦ List.replicate p.1 (heights.getD p.2 0))
          [(15, 0), (15, 1), (8, 2), (15, 3), (14, 4), (92, 5)]))).trans (le_of_eq (show _ = 1818 by
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.length_append, List.length_replicate, List.length_cons, List.length_nil]))
      have happ := (append_cost P (by includes)
        [logMemory, logMemory, logMemory, logMemory, val - 4,
          heights.getD opKeccak 0 + qkeccakSlotBits]
        (List.flatMap (fun p : ℕ × ℕ ↦ List.replicate p.1 (heights.getD p.2 0))
          [(15, 0), (15, 1), (8, 2), (15, 3), (14, 4), (92, 5)])).trans (le_of_eq (show _ = 69 by rfl))
      have htl : tableLogFloors.length = 6 := by rw [tableLogFloors_eq]; rfl
      obtain ⟨hkl, hkm⟩ := columnKappas_facts logMemory (val - 4) heights c3 c5 hhD
      have hpl := placementsOf_cost P (by includes) (columnKappas logMemory (val - 4) heights)
        (by omega) hkm
      have hbb := busBlocksDC_cost P (by includes) heights tableRows
        (fun x hx ↦ by have := hhm x hx; omega) hr (by omega)
      rcases busBlocks heights tableRows with ⟨push, pull, count⟩
      have hq := qkeccakSlotBits_eq
      have hgk' := hhD opKeccak
      simp only [List.length_cons, List.length_nil] at hmap
      rw [hhl.antisymm (by simp [tableLogFloors_eq]; omega)] at hgk
      rw [ite_eq_left (show 4 ≤ val ∧ 1 ≤ logMemory ∧ logMemory ≤ 30 ∧
        (tableRows.all fun x ↦ decide (x ≤ 2 ^ 30)) = true ∧ val - 4 ≤ 30 ∧ tableRows.length = 6
        from ⟨c1, c2, c3, c4, c5, c6⟩)]
      simp only [c1, c2, c3, c4, c5, ↓reduceIte, keccakDepth, keccakSegments,
        limbs_of_lt (by norm_num : (12 : ℕ) < 2 ^ 64), limbs_of_lt (by norm_num : (2 : ℕ) < 2 ^ 64),
        limbs_of_lt (by norm_num : (50 : ℕ) < 2 ^ 64),
        limbs_of_lt (by omega : heights.getD opKeccak 0 < 2 ^ 64),
        limbs_of_lt (by omega : qkeccakSlotBits < 2 ^ 64),
        limbs_of_lt (by omega : heights.getD opKeccak 0 + qkeccakSlotBits < 2 ^ 64)] at hb49 ⊢
      simp only [Nat.reduceDiv, Nat.reduceMul] at hb49 ⊢
      have hmin : min tableRows.length tableLogFloors.length ≤ 6 := by omega
      simp only [max_self] at ⊢
      omega
    · rw [ite_eq_right hc]
      split_ifs <;> omega

theorem buildLayout_stackLog {bytecode : List K} {logMemory : ℕ} {tableRows : List ℕ}
    {layout : Layout} (h : buildLayout bytecode logMemory tableRows = some layout) :
    layout.stackLog ≤ 64 := by
  have := LeanVM.Extraction.Fast.buildLayoutLite_eq bytecode logMemory tableRows
  rw [h, Option.map_some] at this
  exact buildLayoutLite_stackLog this

/-- **The announced sizes** at a bytecode of at most `BL` words. -/
def readSizesPrice (BL : ℕ) : ℕ := (readSPrice + 60) * 8 + 8 * BL + 1017300000

theorem readSizesSC_cost (hP : Includes P readSizesSC.costDeps) (bytecode : List K)
    (s : VerifierProgramState) {L BL : ℕ} (h : Inv L s) (hb : bytecode.length ≤ BL)
    (hBL : BL < 2 ^ 63) :
    machineCost P readSizesSC.costIdx [encodeValue bytecode, encodeValue s] ≤ readSizesPrice BL := by
  rw [readSizesSC.costEq P hP]
  have c1 := readNS_cost P (by includes) 8 s (by norm_num) h.1
  unfold readSizesPrice
  rcases h1 : readNS 8 s with _ | ⟨xs, s1⟩
  · simp only; omega
  simp only
  have hxl := readNS_length _ _ h1
  simp only at hxl
  have hall := all_cost P (by includes) (fun value : E ↦ decide (value.limb 1 = 0 ∧ value.limb 2 = 0))
    (.closure readSizesSC.lam0.costIdx [])
    (fun v ↦ RunsApp.of_spec (readSizesSC.lam0.costSpec P (by includes) v)) 9 xs
    (fun v _ ↦ by
      rw [appCost_fn, List.nil_append, readSizesSC.lam0.costEq P (by includes)]
      simp only [List.length_nil]
      split <;> omega)
  have hd := drop_cost P (by includes) 1 xs (by norm_num)
  have ht := take_cost P (by includes) 6 (List.drop 1 xs) (by norm_num)
  have hm := map_cost P (by includes) (fun value : E ↦ kToNat (value.limb 0))
    (.closure readSizesSC.lam1.costIdx [])
    (fun v ↦ RunsApp.of_spec (readSizesSC.lam1.costSpec P (by includes) v)) 2
    (List.take 6 (List.drop 1 xs))
    (fun v _ ↦ by rw [appCost_fn, List.nil_append, readSizesSC.lam1.costEq P (by includes)]; simp)
  have hrv := reverseAux_cost P (by includes) xs []
  have hbl := buildLayoutC_cost P (by includes) bytecode (kToNat ((xs.headD 0).limb 0))
    (List.map (fun value ↦ kToNat (value.limb 0)) (List.take 6 (List.drop 1 xs))) (by omega)
    (kToNat_lt _) (fun r hr' ↦ by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hr'
      exact kToNat_lt _) (by simp)
  have hdl : (List.take 6 (List.drop 1 xs)).length = 6 := by simp [hxl]
  rw [hdl] at hm
  rw [hxl] at hall hrv
  have hk := kToNat_lt ((xs.getLastD 0).limb 0)
  rw [limbs_of_lt hk]
  have hc1 : @List.rec E (fun _ ↦ ℕ) 7 (fun _ _ _ ↦ 3) xs ≤ 7 := by cases xs <;> simp
  have hc2 : @List.rec E (fun _ ↦ ℕ) 7 (fun _ _ _ ↦ 3) xs.reverse ≤ 7 := by
    cases xs.reverse <;> simp
  obtain ⟨o, ho⟩ : ∃ o, buildLayout bytecode (kToNat ((xs.headD 0).limb 0))
      (List.map (fun value ↦ kToNat (value.limb 0)) (List.take 6 (List.drop 1 xs))) = o := ⟨_, rfl⟩
  simp only [ho]
  rcases o with _ | layout
  · dsimp only
    split_ifs <;> omega
  dsimp only
  have := buildLayout_stackLog ho
  rw [limbs_of_lt (by omega : layout.stackLog < 2 ^ 64),
    limbs_of_lt (by simp [Whir.minLogStack] : Whir.minLogStack < 2 ^ 64),
    limbs_of_lt (by simp [Whir.maxLogStack] : Whir.maxLogStack < 2 ^ 64)]
  simp only [max_self]
  split_ifs <;> omega


theorem commitStackSC_cost (hP : Includes P commitStackSC.costDeps) (logN R : ℕ)
    (s : VerifierProgramState) (hN : logN < 2 ^ 63) (hR : R < 2 ^ 60) (h : StateOk s) :
    machineCost P commitStackSC.costIdx [encodeValue logN, encodeValue R, encodeValue s] ≤
      commitPrice s.roots.length + 4000 := by
  rw [commitStackSC.costEq P hP]
  have hl := ladder_cost P (by includes) logN R (by omega) (by omega)
  rcases hla : Whir.ladder logN R with _ | _ | ⟨level, rest⟩
  · simp only; omega
  · simp only; omega
  simp only
  obtain ⟨-, hlv, -, -, -⟩ := ladderOk_of_ladder hla
  obtain ⟨hf, hr, -⟩ := hlv level List.mem_cons_self
  rw [Auto.LeanVM.Protocol.Verifier.levelShape.c1477.costEq P (by includes), Nat.one_shiftLeft,
    limbs_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega) : 2 ^ level.fold < 2 ^ 64),
    limbs_of_lt (by omega : level.fold < 2 ^ 64), limbs_of_lt (by omega : logN < 2 ^ 64),
    limbs_of_lt (by omega : logN - level.fold + level.logInvRate < 2 ^ 64),
    limbs_of_lt (by omega : logN - level.fold < 2 ^ 64),
    limbs_of_lt (by omega : level.logInvRate < 2 ^ 64)]
  rcases levelShape logN level (2 ^ level.fold) with ⟨height, width⟩
  have := commitSC_cost P (by includes) height width s h
  simp only [max_self]
  omega

end

end Recursion.NodeExtractor
