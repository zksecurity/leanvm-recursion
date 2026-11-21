/-
  Recursion.NodeExtractor.TableCost

  The price of the verifier's table sumcheck, compiled.
-/

module

public import Recursion.NodeExtractor.TableC
public import Recursion.NodeExtractor.GkrCost

/-!
# The price of the table sumcheck

On states of the invariant (`Inv L`), the bus's forms of bounded data (`FormsOk T`: per table at
most three forms of at most `T` monomials of degree at most two):

* the tables' weights (`tableWeightsC_cost`), a form's value (`formEvaluateC_cost`), the `JUMP`
  constraints (`jumpConstraintsDC_cost`);
* the tables' terms (`tableTermsPrice T`, `tableTermsSC_cost`);
* **the table phase** (`tablePhasePrice T`, `tablePhaseSC_cost`), with at most `40` rounds.
-/

namespace Recursion.NodeExtractor

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **The bus's forms have bounded data**: at most three forms a table, each of at most `T`
monomials of degree at most two in word-sized columns. -/
def FormsOk (T : ℕ) (forms : List (List Form)) : Prop :=
  ∀ fs ∈ forms, fs.length ≤ 3 ∧ ∀ f ∈ fs, f.terms.length ≤ T ∧
    ∀ t ∈ f.terms, t.1.length ≤ 2 ∧ ∀ i ∈ t.1, i < 2 ^ 64

variable (P : MachineProgram)

/-- **The tables' weights** at a point (`tableWeights`), at most six tables of word-sized heights
and an equality point of at most `40` coordinates: `9100` a coordinate. -/
theorem tableWeightsC_cost (hP : Includes P tableWeightsC.costDeps) (heights : List ℕ)
    (eqPoint point : List E) (hh : heights.length ≤ 6) (hh' : ∀ h ∈ heights, h < 2 ^ 64)
    (he : eqPoint.length ≤ 40) (hp : point.length < 2 ^ 62) :
    machineCost P tableWeightsC.costIdx [encodeValue heights, encodeValue eqPoint, encodeValue point] ≤
      9100 * point.length + 200 := by
  rw [tableWeightsC.costEq P hP]
  have h1 := map_cost P (by includes) _ (.closure tableWeightsC.lam1.costIdx [])
    (fun x ↦ RunsApp.of_spec (tableWeightsC.lam1.costSpec P (by includes) x)) 10 heights
    (fun x _ ↦ by rw [appCost_fn, List.nil_append, tableWeightsC.lam1.costEq P (by includes)]; simp)
  have h2 := zipIdx_cost P (by includes) point 0 (by omega)
  have h3 := listFoldl_le P (by includes) _
    (.closure tableWeightsC.lam0.costIdx [encodeValue heights, encodeValue eqPoint])
    (fun a b ↦ RunsApp.of_spec (tableWeightsC.lam0.costSpec P (by includes) heights eqPoint a b)) 9000
    (fun w : List E ↦ w.length ≤ 6) point.zipIdx (heights.map fun _ ↦ (1 : E)) (by simpa using hh)
    (fun w hw x hx ↦ ⟨by simp only [List.length_zipWith]; omega, by
      rw [appCost_fn, List.cons_append, List.cons_append, List.nil_append,
        tableWeightsC.lam0.costEq P (by includes)]
      obtain ⟨c, k⟩ := x
      have hk := (List.mem_zipIdx hx).2.1
      simp only at hk ⊢
      have g := getD_cost P (by includes) eqPoint k 0 (by omega)
      have z := listZipWith_le P (by includes) _
        (.closure tableWeightsC.lam0.lam0.costIdx [encodeValue c, encodeValue k,
          encodeValue (1 + eqPoint.getD k 0 + c)])
        (fun a b ↦ RunsApp.of_spec (tableWeightsC.lam0.lam0.costSpec P (by includes) c k _ a b)) 400
        w heights (fun a _ b hb ↦ by
          rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
            tableWeightsC.lam0.lam0.costEq P (by includes), limbs_of_lt (by omega : k < 2 ^ 64),
            limbs_of_lt (hh' b hb)]
          split_ifs <;> simp)
      have : min w.length heights.length ≤ 6 := le_trans (min_le_left _ _) hw
      simp only [List.length_cons, List.length_nil]
      omega⟩)
  rw [List.length_zipIdx] at h3
  omega

/-- **A form's value** (`Form.evaluate`) at a column reader of price at most `C`, `T` monomials of
degree at most two. -/
def formPrice (C T : ℕ) : ℕ := (6 * C + 800) * T + 30

theorem formEvaluateC_cost (hP : Includes P formEvaluateC.costDeps) (f : Form) (column : ℕ → E)
    (cVal : MachineValue) (hc : ∀ a, RunsApp P cVal [encodeValue a] (encodeValue (column a))) (C T : ℕ)
    (hC : ∀ i : ℕ, appCost P cVal [encodeValue i] ≤ C) (hT : f.terms.length ≤ T)
    (hd : ∀ t ∈ f.terms, t.1.length ≤ 2) :
    machineCost P formEvaluateC.costIdx [encodeValue f, cVal] ≤ formPrice C T := by
  rw [formEvaluateC.costEq P hP f column cVal hc]
  have h1 := map_cost P (by includes) (fun t : List ℕ × E ↦ t.1.foldl (fun acc i ↦ acc * column i) t.2)
    (.closure formEvaluateC.lam0.costIdx [cVal])
    (fun t ↦ RunsApp.of_spec (formEvaluateC.lam0.costSpec P (by includes) column cVal hc t)) (6 * C + 700)
    f.terms (fun t ht ↦ by
      rw [appCost_fn, List.cons_append, List.nil_append, formEvaluateC.lam0.costEq P (by includes) column cVal hc]
      have := listFoldl_le P (by includes) (fun acc i ↦ acc * column i)
        (.closure formEvaluateC.lam0.lam0.costIdx [cVal])
        (fun a b ↦ RunsApp.of_spec (formEvaluateC.lam0.lam0.costSpec P (by includes) column cVal hc a b))
        (3 * C + 310) (fun _ ↦ True) t.1 t.2 trivial (fun acc _ i _ ↦ ⟨trivial, by
          rw [appCost_fn, List.cons_append, List.nil_append,
            formEvaluateC.lam0.lam0.costEq P (by includes) column cVal hc]
          have := hC i
          simp only [List.length_cons, List.length_nil]
          omega⟩)
      have hl := hd t ht
      have : (3 * C + 310 + 11) * t.1.length ≤ (3 * C + 310 + 11) * 2 := Nat.mul_le_mul_left _ hl
      simp only [List.length_cons, List.length_nil]
      omega)
  have h2 := sumEC_cost P (by includes) (f.terms.map fun t ↦ t.1.foldl (fun acc i ↦ acc * column i) t.2)
  rw [List.length_map] at h2
  unfold formPrice
  have : (6 * C + 700 + 13) * f.terms.length ≤ (6 * C + 713) * T := Nat.mul_le_mul_left _ hT
  have : (6 * C + 800) * T = (6 * C + 713) * T + 87 * T := by ring
  omega

/-- **The `JUMP` constraints** at a row of at most `92` evaluations. -/
theorem jumpConstraintsDC_cost (hP : Includes P jumpConstraintsDC.costDeps) (columns : List E)
    (hc : columns.length ≤ 92) :
    machineCost P jumpConstraintsDC.costIdx [encodeValue columns] ≤ 5000 := by
  rw [jumpConstraintsDC.costEq P hP]
  have := getD_cost P (by includes) columns 5 0 (by norm_num)
  have := getD_cost P (by includes) columns 12 0 (by norm_num)
  have := getD_cost P (by includes) columns 13 0 (by norm_num)
  omega

theorem constraintsOfC_cost (hP : Includes P constraintsOfC.costDeps) (opcode : ℕ) (evals : List E)
    (ho : opcode < 2 ^ 64) (hc : evals.length ≤ 92) :
    machineCost P constraintsOfC.costIdx [encodeValue opcode, encodeValue evals] ≤ 5010 := by
  rw [constraintsOfC.costEq P hP, limbs_of_lt ho]
  have := jumpConstraintsDC_cost P (by includes) evals hc
  split <;> omega

theorem length_constraintsOf_le (opcode : ℕ) (evals : List E) : (constraintsOf opcode evals).length ≤ 2 := by
  unfold constraintsOf jumpConstraintsD; split <;> simp

end

end Recursion.NodeExtractor
