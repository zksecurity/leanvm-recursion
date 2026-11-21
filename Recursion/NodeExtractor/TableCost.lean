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
    (hC : ∀ t ∈ f.terms, ∀ i ∈ t.1, appCost P cVal [encodeValue i] ≤ C) (hT : f.terms.length ≤ T)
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
        (3 * C + 310) (fun _ ↦ True) t.1 t.2 trivial (fun acc _ i hi ↦ ⟨trivial, by
          rw [appCost_fn, List.cons_append, List.nil_append,
            formEvaluateC.lam0.lam0.costEq P (by includes) column cVal hc]
          have := hC t ht i hi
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

/-! ## The tables' terms -/

/-- **A table's terms**: its evaluations read, its constraints and forms summed, its column claims. -/
def tableRowPrice (T : ℕ) : ℕ := (readSPrice + 60) * 92 + 3 * formPrice 1500 T + 200000

/-- **The rows of the tables' terms are bounded**: opcodes, widths of at most `92`, at most two
constraints, heights of at most `40`, the forms' data within `T`. -/
def RowsOk (T : ℕ) (rows : List ((ℕ × ℕ × ℕ) × ℕ × List Form × E)) : Prop :=
  ∀ r ∈ rows, r.1.1 < 2 ^ 64 ∧ r.1.2.1 ≤ 92 ∧ r.1.2.2 ≤ 2 ∧ r.2.1 ≤ 40 ∧ FormsOk T [r.2.2.1]

theorem tableTermsSC_cost (hP : Includes P tableTermsSC.costDeps) (T : ℕ) (cp fp point : List E)
    (hfp : fp.length ≤ 3) (hpt : point.length ≤ 40) :
    ∀ (rows : List ((ℕ × ℕ × ℕ) × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (claims : List ColumnClaim) (s : VerifierProgramState) {L : ℕ}, Inv L s → RowsOk T rows →
      cursor + (rows.map (·.1.2.2)).sum ≤ 2 → claims.length + 92 * rows.length ≤ 552 →
      machineCost P tableTermsSC.costIdx [encodeValue cp, encodeValue fp, encodeValue point,
        encodeValue rows, encodeValue cursor, encodeValue final, encodeValue claims, encodeValue s] ≤
        rows.length * (tableRowPrice T + 50) + 13
  | [], _, _, _, _, _, _, _, _, _ => by rw [tableTermsSC.costEq_nil P hP]; omega
  | ((opcode, width, nC), height, forms, weight) :: rest, cursor, final, claims, s, L, h, hr, hc, hcl => by
    rw [tableTermsSC.costEq_cons P hP]
    simp only [List.length_cons]
    obtain ⟨ho, hw, hn, hh, hf⟩ := hr _ List.mem_cons_self
    simp only at ho hw hn hh hf ⊢
    simp only [List.length_cons] at hcl
    simp only [List.map_cons, List.sum_cons] at hc
    obtain ⟨hf1, hf2⟩ := hf forms List.mem_cons_self
    have c1 := readNS_cost P (by includes) width s (by omega) h.1
    have c1' : (readSPrice + 60) * width ≤ (readSPrice + 60) * 92 := Nat.mul_le_mul_left _ hw
    have e : (rest.length + 1) * (tableRowPrice T + 50) =
        rest.length * (tableRowPrice T + 50) + (tableRowPrice T + 50) := by ring
    unfold tableRowPrice at e ⊢
    rcases h1 : readNS width s with _ | ⟨evals, s1⟩
    · simp only; omega
    simp only
    obtain ⟨i1, -⟩ := readNS_inv _ h h1
    have l1 := readNS_length _ _ h1
    simp only at l1
    have c2 := drop_cost P (by includes) cursor cp (by omega)
    have c3 := take_cost P (by includes) nC (cp.drop cursor) (by omega)
    have c4 := constraintsOfC_cost P (by includes) opcode evals ho (by omega)
    have c5 := dotC_cost P (by includes) ((cp.drop cursor).take nC) (constraintsOf opcode evals)
    have c5' : min ((cp.drop cursor).take nC).length (constraintsOf opcode evals).length ≤ 2 :=
      le_trans (min_le_right _ _) (length_constraintsOf_le _ _)
    have c6 := map_cost P (by includes) (fun x : Form ↦ x.evaluate fun x ↦ evals.getD x 0)
      (.closure tableTermsSC.lam0.costIdx [encodeValue evals])
      (fun x ↦ RunsApp.of_spec (tableTermsSC.lam0.costSpec P (by includes) evals x)) (formPrice 1500 T + 10)
      forms (fun x hx ↦ by
        rw [appCost_fn, List.cons_append, List.nil_append, tableTermsSC.lam0.costEq P (by includes)]
        obtain ⟨hx1, hx2⟩ := hf2 x hx
        have := formEvaluateC_cost P (by includes) x (fun x ↦ evals.getD x 0)
          (.closure tableTermsSC.lam0.lam0.costIdx [encodeValue evals])
          (fun a ↦ RunsApp.of_spec (tableTermsSC.lam0.lam0.costSpec P (by includes) evals a)) 1500 T
          (fun t ht i hi ↦ by
            rw [appCost_fn, List.cons_append, List.nil_append, tableTermsSC.lam0.lam0.costEq P (by includes)]
            have := getD_cost P (by includes) evals i 0 ((hx2 t ht).2 i hi)
            simp only [List.length_cons, List.length_nil]
            omega) hx1 (fun t ht ↦ (hx2 t ht).1)
        simp only [List.length_cons, List.length_nil]
        omega)
    have c7 := dotC_cost P (by includes) fp (forms.map fun x ↦ x.evaluate fun x ↦ evals.getD x 0)
    have c7' : min fp.length (forms.map fun x ↦ x.evaluate fun x ↦ evals.getD x 0).length ≤ 3 :=
      le_trans (min_le_left _ _) hfp
    have c8 := zipIdx_cost P (by includes) evals 0 (by omega)
    have c9 := map_cost P (by includes)
      (fun x : E × ℕ ↦ (⟨globalColumnBasesD.getD opcode 0 + x.2, point.take height, x.1⟩ : ColumnClaim))
      (.closure tableTermsSC.lam1.costIdx [encodeValue height, encodeValue opcode, encodeValue point])
      (fun x ↦ RunsApp.of_spec (tableTermsSC.lam1.costSpec P (by includes) height opcode point x)) 1200
      evals.zipIdx (fun x hx ↦ by
        rw [appCost_fn, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
          tableTermsSC.lam1.costEq P (by includes),
          Auto.Recursion.NodeExtractor.globalColumnBasesD.c1339.costEq P (by includes)]
        obtain ⟨v, k⟩ := x
        have hk := (List.mem_zipIdx hx).2.1
        simp only at hk ⊢
        have g := getD_cost P (by includes) globalColumnBasesD opcode 0 ho
        have tk := take_cost P (by includes) height point (by omega)
        have hb : globalColumnBasesD.getD opcode 0 ≤ 73 := by
          unfold globalColumnBasesD
          rcases opcode with _ | _ | _ | _ | _ | _ | o <;> simp
        rw [limbs_of_lt (by omega : globalColumnBasesD.getD opcode 0 + k < 2 ^ 64),
          limbs_of_lt (by omega : globalColumnBasesD.getD opcode 0 < 2 ^ 64), limbs_of_lt (by omega : k < 2 ^ 64)]
        simp only [globalColumnBasesD, List.length_cons, List.length_nil] at g ⊢
        omega)
    rw [List.length_zipIdx] at c9
    have c10 := append_cost P (by includes) claims
      (evals.zipIdx.map fun x : E × ℕ ↦
        (⟨globalColumnBasesD.getD opcode 0 + x.2, point.take height, x.1⟩ : ColumnClaim))
    have hrest := tableTermsSC_cost hP T cp fp point hfp hpt rest (cursor + nC)
      (final + weight * (dot ((cp.drop cursor).take nC) (constraintsOf opcode evals) +
        dot fp (forms.map fun x ↦ x.evaluate fun x ↦ evals.getD x 0)))
      (claims ++ evals.zipIdx.map fun x : E × ℕ ↦
        (⟨globalColumnBasesD.getD opcode 0 + x.2, point.take height, x.1⟩ : ColumnClaim)) s1 i1
      (fun r hr' ↦ hr r (List.mem_cons_of_mem _ hr')) (by omega)
      (by simp only [List.length_append, List.length_map, List.length_zipIdx]; omega)
    rw [limbs_of_lt (by omega : cursor + nC < 2 ^ 64), limbs_of_lt (by omega : cursor < 2 ^ 64),
      limbs_of_lt (by omega : nC < 2 ^ 64)]
    simp only [max_self]
    unfold tableRowPrice at hrest
    have : 3 * (formPrice 1500 T + 10 + 13) ≥ (formPrice 1500 T + 10 + 13) * forms.length := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hf1
    omega

/-! ## The table sumcheck and the phase -/

theorem length_tableWeights (heights : List ℕ) (eqPoint point : List E) :
    (tableWeights heights eqPoint point).length = heights.length := by
  unfold tableWeights
  have : ∀ (l : List (E × ℕ)) (w : List E), w.length = heights.length →
      (l.foldl (fun weights (x : E × ℕ) ↦ List.zipWith (fun weight height ↦ weight *
        if x.2 < height then 1 + eqPoint.getD x.2 0 + x.1 else x.1) weights heights) w).length =
        heights.length := by
    intro l; induction l with
    | nil => intro w hw; simpa using hw
    | cons x l ih => intro w hw; rw [List.foldl_cons]; exact ih _ (by simp [hw])
  exact this _ _ (by simp)

theorem sum_nC_zip {α : Type} (Y : List α) : ((tablesD.zip Y).map (·.1.2.2)).sum ≤ 2 := by
  unfold tablesD
  rcases Y with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp

theorem mem_tablesD {t : ℕ × ℕ × ℕ} (h : t ∈ tablesD) : t.1 < 6 ∧ t.2.1 ≤ 92 ∧ t.2.2 ≤ 2 := by
  simp only [tablesD, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The table sumcheck** at most `40` rounds, the bus's forms of data within `T`. -/
def tableSumcheckPrice (T : ℕ) : ℕ :=
  sumcheckPrice 4 40 + 9100 * 40 + 6 * (tableRowPrice T + 50) + 3000

theorem tableSumcheckSC_cost (hP : Includes P tableSumcheckSC.costDeps) (T : ℕ) (heights : List ℕ)
    (busForms : List (List Form)) (cp fp eqPoint : List E) (target : E) {L : ℕ} (s : VerifierProgramState)
    (h : Inv L s) (hh : heights.length ≤ 6) (hh' : ∀ x ∈ heights, x ≤ 40) (hf : FormsOk T busForms)
    (he : eqPoint.length ≤ 40) (hfp : fp.length ≤ 3) :
    machineCost P tableSumcheckSC.costIdx [encodeValue heights, encodeValue busForms, encodeValue cp,
      encodeValue fp, encodeValue eqPoint, encodeValue target, encodeValue s] ≤ tableSumcheckPrice T := by
  rw [tableSumcheckSC.costEq P hP]
  have hmax : heights.foldl max 0 ≤ 40 := by
    have : ∀ (l : List ℕ) (a : ℕ), a ≤ 40 → (∀ x ∈ l, x ≤ 40) → l.foldl max a ≤ 40 := by
      intro l; induction l with
      | nil => intro a ha _; simpa using ha
      | cons x l ih =>
        intro a ha hl
        rw [List.foldl_cons]
        exact ih _ (max_le ha (hl x List.mem_cons_self)) (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
    exact this heights 0 (by norm_num) hh'
  have c1 := listFoldl_le P (by includes) (fun a b : ℕ ↦ max a b) (.closure Extractor.maxOrderC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (Extractor.maxOrderC.lam0.costSpec P (by includes) a b)) 20
    (fun a ↦ a ≤ 40) heights 0 (by norm_num) (fun acc hacc b hb ↦ ⟨max_le hacc (hh' b hb), by
      rw [appCost_fn, List.nil_append, Extractor.maxOrderC.lam0.costEq P (by includes),
        limbs_of_lt (by omega : acc < 2 ^ 64), limbs_of_lt (by have := hh' b hb; omega : b < 2 ^ 64)]
      split <;> simp⟩)
  have c2 := replicate_cost P (by includes) (none : Option E) (heights.foldl max 0) (by omega)
  have c3 := sumcheckSC_cost P (by includes) 4 (by norm_num) (by norm_num)
    (List.replicate (heights.foldl max 0) none) target s h
  have c3' : sumcheckPrice 4 (List.replicate (heights.foldl max 0) (none : Option E)).length ≤
      sumcheckPrice 4 40 := by
    rw [List.length_replicate]; unfold sumcheckPrice
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hmax) _
  unfold tableSumcheckPrice
  rcases h1 : sumcheckS target 4 (List.replicate (heights.foldl max 0) none) s with
    _ | ⟨⟨challenges, claim⟩, s1⟩
  · simp only
    have := Nat.zero_le (6 * (tableRowPrice T + 50))
    omega
  simp only
  obtain ⟨i1, l1⟩ := sumcheckS_spec _ _ _ _ h h1
  simp only [List.length_replicate] at l1
  have c4 := reverseAux_cost P (by includes) challenges []
  have c5 := tableWeightsC_cost P (by includes) heights eqPoint challenges.reverse hh
    (fun x hx ↦ by have := hh' x hx; omega) he (by simp; omega)
  rw [Auto.Recursion.NodeExtractor.tablesD.c1342.costEq P (by includes)]
  have hw := length_tableWeights heights eqPoint challenges.reverse
  have z1 := listZipWith_le P (by includes) (fun (a : List Form) (b : E) ↦ (a, b))
    (.closure tableSumcheckSC.lam2.costIdx [])
    (fun a b ↦ RunsApp.of_spec (tableSumcheckSC.lam2.costSpec P (by includes) a b)) 10 busForms
    (tableWeights heights eqPoint challenges.reverse)
    (fun a _ b _ ↦ by rw [appCost_fn, List.nil_append, tableSumcheckSC.lam2.costEq P (by includes)]; norm_num)
  have z2 := listZipWith_le P (by includes) (fun (a : ℕ) (b : List Form × E) ↦ (a, b))
    (.closure tableSumcheckSC.lam1.costIdx [])
    (fun a b ↦ RunsApp.of_spec (tableSumcheckSC.lam1.costSpec P (by includes) a b)) 10 heights
    (busForms.zip (tableWeights heights eqPoint challenges.reverse))
    (fun a _ b _ ↦ by rw [appCost_fn, List.nil_append, tableSumcheckSC.lam1.costEq P (by includes)]; norm_num)
  have z3 := listZipWith_le P (by includes) (fun (a : ℕ × ℕ × ℕ) (b : ℕ × List Form × E) ↦ (a, b))
    (.closure tableSumcheckSC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (tableSumcheckSC.lam0.costSpec P (by includes) a b)) 10 tablesD
    (heights.zip (busForms.zip (tableWeights heights eqPoint challenges.reverse)))
    (fun a _ b _ ↦ by rw [appCost_fn, List.nil_append, tableSumcheckSC.lam0.costEq P (by includes)]; norm_num)
  have hlen : (tablesD.zip (heights.zip (busForms.zip (tableWeights heights eqPoint challenges.reverse)))).length ≤ 6 := by
    simp only [List.length_zip]; unfold tablesD; simp
  have c6 := tableTermsSC_cost P (by includes) T cp fp challenges.reverse hfp (by simp; omega)
    (tablesD.zip (heights.zip (busForms.zip (tableWeights heights eqPoint challenges.reverse)))) 0 0 [] s1 i1
    (fun r hr ↦ by
      obtain ⟨hr1, hr2⟩ := List.of_mem_zip hr
      obtain ⟨hr3, hr4⟩ := List.of_mem_zip hr2
      obtain ⟨hr5, -⟩ := List.of_mem_zip hr4
      obtain ⟨t1, t2, t3⟩ := mem_tablesD hr1
      exact ⟨by omega, t2, t3, hh' _ hr3, fun fs hfs ↦ by
        simp only [List.mem_singleton] at hfs; subst hfs; exact hf _ hr5⟩)
    (by have := sum_nC_zip (heights.zip (busForms.zip (tableWeights heights eqPoint challenges.reverse))); omega)
    (by simp only [List.length_nil]; omega)
  have c6' : (tablesD.zip (heights.zip (busForms.zip (tableWeights heights eqPoint challenges.reverse)))).length *
      (tableRowPrice T + 50) ≤ 6 * (tableRowPrice T + 50) := Nat.mul_le_mul_right _ hlen
  have mz1 : min busForms.length (tableWeights heights eqPoint challenges.reverse).length ≤ 6 := by
    rw [hw]; omega
  have mz2 : min heights.length (busForms.zip (tableWeights heights eqPoint challenges.reverse)).length ≤ 6 := by
    omega
  have mz3 : min tablesD.length (heights.zip (busForms.zip (tableWeights heights eqPoint challenges.reverse))).length ≤ 6 := by
    simp [tablesD]
  rw [List.length_reverse] at c5
  rcases tableTermsS cp fp challenges.reverse
      (tablesD.zip (heights.zip (busForms.zip (tableWeights heights eqPoint challenges.reverse)))) 0 0 [] s1 with
    _ | ⟨⟨final, claims⟩, s2⟩
  · simp only; omega
  · simp only; split_ifs <;> omega

/-- **The table phase**, the bus's forms of data within `T`. -/
def tablePhasePrice (T : ℕ) : ℕ := sampleSPrice + tableSumcheckPrice T + 6000

theorem tablePhaseSC_cost (hP : Includes P tablePhaseSC.costDeps) (T : ℕ) (heights : List ℕ)
    (bus : BusResult) {L : ℕ} (s : VerifierProgramState) (h : Inv L s) (hh : heights.length ≤ 6)
    (hh' : ∀ x ∈ heights, x ≤ 40) (hf : FormsOk T bus.forms) (he : bus.point.length ≤ 40)
    (hc : bus.claims.length ≤ 5) :
    machineCost P tablePhaseSC.costIdx [encodeValue heights, encodeValue bus, encodeValue s] ≤
      tablePhasePrice T := by
  rw [tablePhaseSC.costEq P hP]
  have c1 := sampleSC_cost P (by includes) s h.1
  unfold tablePhasePrice
  rcases h1 : sampleS s with ⟨xi, s1⟩
  obtain ⟨i1, -⟩ := sampleS_inv h
  rw [h1] at i1
  simp only
  have hp : (powers xi (2 + 3)).length = 5 := LeanVM.Protocol.Whir.Sound.length_powers _ _
  have c2 := powersC_cost P (by includes) xi (2 + 3) (by norm_num)
  have c3 := take_cost P (by includes) 2 (powers xi (2 + 3)) (by norm_num)
  have c4 := drop_cost P (by includes) 2 (powers xi (2 + 3)) (by norm_num)
  have c5 := dotC_cost P (by includes) ((powers xi (2 + 3)).drop 2) bus.totals
  have c5' : min ((powers xi (2 + 3)).drop 2).length bus.totals.length ≤ 3 := by
    rw [List.length_drop, hp]; omega
  have c6 := tableSumcheckSC_cost P (by includes) T heights bus.forms ((powers xi (2 + 3)).take 2)
    ((powers xi (2 + 3)).drop 2) bus.point (dot ((powers xi (2 + 3)).drop 2) bus.totals) s1 i1 hh hh' hf he
    (by rw [List.length_drop, hp])
  have c7 := optionMap_cost P (by includes) _ (.closure tablePhaseSC.lam0.costIdx [encodeValue bus])
    (fun r ↦ RunsApp.of_spec (tablePhaseSC.lam0.costSpec P (by includes) bus r)) 100
    (tableSumcheckS heights bus.forms ((powers xi (2 + 3)).take 2) ((powers xi (2 + 3)).drop 2) bus.point
      (dot ((powers xi (2 + 3)).drop 2) bus.totals) s1) (fun r _ ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append]
        rw [tablePhaseSC.lam0.costEq P (by includes)]
        have := append_cost P (by includes) bus.claims r.1
        simp only [List.length_cons, List.length_nil]
        omega)
  rw [limbs_of_lt (by norm_num : 2 + 3 < 2 ^ 64)]
  omega

end

end Recursion.NodeExtractor
