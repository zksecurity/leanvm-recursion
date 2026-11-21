/-
  Recursion.ErasureCost.LocatorCost

  The price of the erasure decoder's locator, compiled.
-/

module

public import Recursion.ErasureCost.Decoder
public import RecursionStatement.ErasureCost
public import LeanVM.Cost.Bounds.PMFFT.PlanCost
public import LeanVM.Cost.Bounds.PMFFT.Stages
public import LeanVM.Cost.Bounds.FastPath

/-!
# The price of the locator

* `planFwdQ_cost`, `planInvQ_cost`: leanVM's planned transforms by a plan of any twiddles of size
  `2^j`, at leanVM's prices of `planFwdC_cost` and `planInvC_cost` (every stage costs the same
  whatever its twiddles, `fwdStage_cost`, `invStage_cost`);
* the plan over a coset (`cosetPlanC_cost`), `spanProd` (`spanProdC_cost`), the products of nodes
  (`mulNodesC_cost`), the product tree (`treeRootC_cost`), the derivative (`derivCoeffsC_cost`),
  `c_D` (`domainDerivC_cost`);
* **`locatorC_cost`**: the locator of `2^κ` columns below `2^(κ+R)`, `κ + R ≤ 40`, within
  `locatorPrice κ R`.
-/

namespace Recursion.ErasureCost

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Bounds.PMFFT LeanVM.Cost.Library
open LeanVM.Cost.Extractor LeanVM.Parameters LeanVM.Extraction LeanVM.Extraction.Fast.FFT
open Recursion.Decoder Finset

public section

variable (P : MachineProgram)

/-! ## Library -/

theorem sum_two_pow (κ : ℕ) : ∑ i ∈ range κ, 2 ^ i = 2 ^ κ - 1 := by
  induction κ with
  | zero => rfl
  | succ κ ih =>
    rw [sum_range_succ, ih, pow_succ]
    have := Nat.one_le_two_pow (n := κ)
    omega

/-- `List.map` (`map.c30`), element `a` at most `B a`: `Σ (B a + 13) + 3`. -/
theorem map_cost_sum (hP : Includes P Auto.List.map.c30.costDeps) {α β : Type} [MachineEncoding α]
    [MachineEncoding β] (f : α → β) (fVal : MachineValue)
    (hf : ∀ a : α, RunsApp P fVal [encodeValue a] (encodeValue (f a))) (B : α → ℕ) :
    ∀ l : List α, (∀ a ∈ l, appCost P fVal [encodeValue a] ≤ B a) →
      machineCost P Auto.List.map.c30.costIdx [fVal, encodeValue l] ≤ (l.map fun a ↦ B a + 13).sum + 3
  | [], _ => by rw [Auto.List.map.c30.costEq_nil P hP f fVal hf]; simp
  | a :: l, hB => by
    rw [Auto.List.map.c30.costEq_cons P hP f fVal hf]
    have h1 := map_cost_sum hP f fVal hf B l fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    have h2 := hB a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    omega

/-- `List.foldl` over `[s, s + k)` (`listFoldl`), the step at `j` at most `B j` on the accumulators
an invariant `I j` holds, for the steps below `E = s + k`: `Σ (B j + 11) + 3`. -/
theorem listFoldl_range'_le (hP : Includes P listFoldl.costDeps) {α : Type} [MachineEncoding α]
    (f : α → ℕ → α) (fVal : MachineValue)
    (hf : ∀ a b, RunsApp P fVal [encodeValue a, encodeValue b] (encodeValue (f a b)))
    (B : ℕ → ℕ) (I : ℕ → α → Prop) (E : ℕ)
    (hB : ∀ j acc, j < E → I j acc →
      I (j + 1) (f acc j) ∧ appCost P fVal [encodeValue acc, encodeValue j] ≤ B j) :
    ∀ (k s : ℕ) (init : α), s + k = E → I s init →
      machineCost P listFoldl.costIdx [fVal, encodeValue init, encodeValue (List.range' s k)] ≤
        (∑ t ∈ range k, (B (s + t) + 11)) + 3 := by
  intro k
  induction k with
  | zero => intro s init _ _; rw [List.range'_zero, listFoldl.costEq_nil P hP f fVal hf]; simp
  | succ k ih =>
    intro s init hE hI
    rw [List.range'_succ, listFoldl.costEq_cons P hP f fVal hf]
    obtain ⟨hI', h2⟩ := hB s init (by omega) hI
    have h1 := ih (s + 1) (f init s) (by omega) hI'
    rw [sum_range_succ']
    have e : ∑ t ∈ range k, (B (s + 1 + t) + 11) = ∑ t ∈ range k, (B (s + (t + 1)) + 11) :=
      sum_congr rfl fun t _ ↦ by rw [show s + 1 + t = s + (t + 1) by omega]
    rw [e] at h1
    simp only [Nat.add_zero]
    omega

/-- The sum `Σ_{K}` of a list of `n` words: `14·n + 7`. -/
theorem sumKC_cost (hP : Includes P sumKC.costDeps) (l : List K) :
    machineCost P sumKC.costIdx [encodeValue l] ≤ 14 * l.length + 7 := by
  rw [sumKC.costEq P hP]
  have := foldr_cost P (by includes) _ (.closure sumKC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (sumKC.lam0.costSpec P (by includes) a b)) 3 0 l
    (fun a _ b ↦ by rw [appCost_fn, List.nil_append, sumKC.lam0.costEq P (by includes),
      List.length_nil])
  omega

/-- The product `∏_{K}` of a list of `n` words: `40·n + 7`. -/
theorem prodKC_cost (hP : Includes P prodKC.costDeps) (l : List K) :
    machineCost P prodKC.costIdx [encodeValue l] ≤ 40 * l.length + 7 := by
  rw [prodKC.costEq P hP]
  have := foldr_cost P (by includes) _ (.closure prodKC.lam0.costIdx [])
    (fun a b ↦ RunsApp.of_spec (prodKC.lam0.costSpec P (by includes) a b)) 29 1 l
    (fun a _ b ↦ by rw [appCost_fn, List.nil_append, prodKC.lam0.costEq P (by includes),
      List.length_nil])
  omega

/-! ## The transforms by any plan -/

/-- **The forward transform by a plan of size `2^j`**, whatever its twiddles: leanVM's price of
`planFwdC_cost`. -/
theorem planFwdQ_cost (hP : Includes P planFwdC.costDeps) {Q : FFTPlan} {j : ℕ} (hQ : Q.log = j)
    (hj : j ≤ 40) (c : Array K) :
    machineCost P planFwdC.costIdx [encodeValue Q, encodeValue c] ≤ planFwdPrice j := by
  subst hQ
  unfold planFwdPrice
  rw [planFwdC.costEq P hP]
  have hNle : 2 ^ Q.log ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hj
  have hof := ofFnFrom_cost P (by includes) (n := 2 ^ Q.log) (by omega) _
    (.closure toNovelInPlaceC.lam0.costIdx [encodeValue Q, encodeValue c])
    (fun p ↦ RunsApp.of_spec (toNovelInPlaceC.lam0.costSpec P (by includes) Q c p)) 6
    (fun p ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [toNovelInPlaceC.lam0.costEq P (by includes) Q c p]) 0 (Nat.zero_le _)
  have hr := rangeLoop_cost P (by includes) Q.log [] (by omega)
  have hf := foldr_cost P (by includes) _
    (.closure planFwdC.lam0.costIdx [encodeValue Q])
    (fun i b ↦ RunsApp.of_spec (planFwdC.lam0.costSpec P (by includes) Q i b))
    (129 * 2 ^ Q.log + 71) (Array.ofFn fun p : Fin (2 ^ Q.log) ↦ c.getD p 0) (List.range Q.log)
    (fun i hi b ↦ by
      have hi := List.mem_range.mp hi
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [planFwdC.lam0.costEq P (by includes)]
      have := fwdStage_cost P (by includes) hi hj (Q.twiddles.getD i #[]) b
      omega)
  rw [ofFnFrom_length, limbs_shift (by omega), limbs_of_lt (by omega : Q.log < 2 ^ 64),
    List.length_range] at *
  simp only [Nat.sub_zero] at hof
  have : (129 * 2 ^ Q.log + 71 + 11) * Q.log = 129 * (2 ^ Q.log * Q.log) + 82 * Q.log := by ring
  omega

/-- **The inverse transform by a plan of size `2^j`**, whatever its twiddles: leanVM's price of
`planInvC_cost`. -/
theorem planInvQ_cost (hP : Includes P planInvC.costDeps) {Q : FFTPlan} {j : ℕ} (hQ : Q.log = j)
    (hj : j ≤ 40) (y : Array K) :
    machineCost P planInvC.costIdx [encodeValue Q, encodeValue y] ≤ planInvPrice j := by
  subst hQ
  unfold planInvPrice
  rw [planInvC.costEq P hP]
  have hr := rangeLoop_cost P (by includes) Q.log [] (by omega)
  have hf := listFoldl_le P (by includes) _
    (.closure planInvC.lam0.costIdx [encodeValue Q])
    (fun b i ↦ RunsApp.of_spec (planInvC.lam0.costSpec P (by includes) Q b i))
    (87 * 2 ^ Q.log + 46) (fun _ ↦ True) (List.range Q.log) y trivial
    (fun acc _ i hi ↦ ⟨trivial, by
      have hi := List.mem_range.mp hi
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [planInvC.lam0.costEq P (by includes)]
      have := invStage_cost P (by includes) hi hj (Q.twiddles.getD i #[]) acc
      omega⟩)
  rw [List.length_range] at hf
  have : (87 * 2 ^ Q.log + 46 + 11) * Q.log = 87 * (2 ^ Q.log * Q.log) + 57 * Q.log := by ring
  omega

/-! ## Field functions -/

/-- `Ŵ_i(a)` (`normSubspacePoly`): two subspace polynomials and an inverse. -/
theorem normSubspacePolyC_cost (hP : Includes P normSubspacePolyC.costDeps) {i : ℕ} (hi : i < 64)
    (a : K) : machineCost P normSubspacePolyC.costIdx [encodeValue i, encodeValue a] ≤
      94 * 2 ^ i + 2885 := by
  rw [normSubspacePolyC.costEq P hP]
  have h1 := subspacePoly_cost P (by includes) i hi a
  have h2 := subspacePoly_cost P (by includes) i hi (K.ofBits (2 ^ i))
  have h3 := invK_cost P (by includes) (subspacePoly i (K.ofBits (2 ^ i)))
  rw [limbs_shift hi, limbs_two_pow hi, limbs_of_lt (by omega : i < 2 ^ 64)]
  simp only [max_self]
  omega

/-- `γ_j = W_j(x_{2^j})` (`gammaAt`). -/
theorem gammaAtC_cost (hP : Includes P gammaAtC.costDeps) {j : ℕ} (hj : j < 64) :
    machineCost P gammaAtC.costIdx [encodeValue j] ≤ 47 * 2 ^ j + 19 := by
  rw [gammaAtC.costEq P hP]
  have h1 := subspacePoly_cost P (by includes) j hj (K.ofBits (2 ^ j))
  rw [limbs_shift hj, limbs_two_pow hj, limbs_of_lt (by omega : j < 2 ^ 64)]
  simp only [max_self]
  omega

theorem size_spanProd (c : ℕ → K) (r : ℕ) : (spanProd c r).size = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [spanProd, Array.size_append, ih, Array.size_ofFn, pow_succ]; ring

/-- **The products of subsets by doubling** (`spanProd`), the closure at `t` at most `C t`. -/
theorem spanProdC_cost (hP : Includes P spanProdC.costDeps) (c : ℕ → K) (cVal : MachineValue)
    (hc : ∀ a : ℕ, RunsApp P cVal [encodeValue a] (encodeValue (c a))) (C : ℕ → ℕ) :
    ∀ r, r ≤ 40 → (∀ t, t < r → appCost P cVal [encodeValue t] ≤ C t) →
      machineCost P spanProdC.costIdx [cVal, encodeValue r] ≤
        54 * 2 ^ r + (∑ t ∈ range r, (C t + 36)) + 11 := by
  intro r
  induction r with
  | zero => intro _ _; rw [spanProdC.costEq_zero P hP c cVal hc]; simp
  | succ k ih =>
    intro hk hC
    rw [spanProdC.costEq_succ P hP c cVal hc]
    have h1 := ih (by omega) fun t ht ↦ hC t (by omega)
    have h2 := hC k (by omega)
    have hN : 2 ^ k ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hof := ofFnFrom_cost P (by includes) (n := 2 ^ k) (by omega) _
      (.closure spanProdC.lam0.costIdx [encodeValue k, encodeValue (spanProd c k),
        encodeValue (c k)])
      (fun w ↦ RunsApp.of_spec (spanProdC.lam0.costSpec P (by includes) k _ _ w)) 35
      (fun w ↦ by
        simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil]
        rw [spanProdC.lam0.costEq P (by includes) k (spanProd c k) (c k) w]) 0 (Nat.zero_le _)
    unfold spanProdC.lam0.costIdx at hof
    rw [ofFnFrom_length, size_spanProd, Array.size_ofFn, limbs_shift (by omega),
      limbs_of_lt (by omega : k < 2 ^ 64), limbs_of_lt (by omega : k + 1 < 2 ^ 64), sum_range_succ,
      pow_succ]
    simp only [Nat.sub_zero, max_self] at hof ⊢
    omega

/-! ## The plans -/

/-- **The plan over a coset** (`cosetPlan`), `κ ≤ 40`: within `cosetPlanPrice κ`. -/
theorem cosetPlanC_cost (hP : Includes P cosetPlanC.costDeps) {κ : ℕ} (hκ : κ ≤ 40) (s : K) :
    machineCost P cosetPlanC.costIdx [encodeValue κ, encodeValue s] ≤ cosetPlanPrice κ := by
  rw [cosetPlanC.costEq P hP]
  have hA := mkPlanC_cost P (by includes) hκ
  have hE := ofFnFrom_cost_sum0 P (by includes) (n := κ) (by omega) _
    (.closure cosetPlanC.lam0.costIdx [encodeValue κ, encodeValue s, encodeValue (mkPlan κ)])
    (fun i ↦ RunsApp.of_spec (cosetPlanC.lam0.costSpec P (by includes) κ s (mkPlan κ) i))
    (fun i ↦ 94 * 2 ^ i + 27 * 2 ^ (κ - (i + 1)) + 2923)
    (fun i ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [cosetPlanC.lam0.costEq P (by includes)]
      have hi := i.isLt
      have h1 := normSubspacePolyC_cost P (by includes) (i := i.val) (by omega) s
      have hw : 2 ^ (κ - (i.val + 1)) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := ofFnFrom_cost P (by includes) (n := 2 ^ (κ - (i.val + 1))) (by omega) _
        (.closure cosetPlanC.lam0.lam0.costIdx [encodeValue κ, encodeValue i,
          encodeValue ((mkPlan κ).twiddles.getD i.val #[]),
          encodeValue (normSubspacePoly i.val s)])
        (fun w ↦ RunsApp.of_spec (cosetPlanC.lam0.lam0.costSpec P (by includes) κ i _ _ w)) 10
        (fun w ↦ by
          simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
            List.length_nil]
          rw [cosetPlanC.lam0.lam0.costEq P (by includes)]) 0 (Nat.zero_le _)
      rw [ofFnFrom_length, limbs_shift (by omega), limbs_of_lt (by omega : i.val < 2 ^ 64),
        limbs_of_lt (by omega : i.val + 1 < 2 ^ 64), limbs_of_lt (by omega : κ < 2 ^ 64),
        limbs_of_lt (by omega : κ - (i.val + 1) < 2 ^ 64)]
      simp only [Nat.sub_zero, max_self] at h2 ⊢
      omega)
  simp only [sum_add_distrib, ← mul_sum, sum_two_pow, sum_two_pow_reflect, sum_const, card_range,
    smul_eq_mul] at hE
  rw [ofFnFrom_length]
  unfold cosetPlanPrice
  have := Nat.one_le_two_pow (n := κ)
  omega

/-! ## The product tree -/

/-- Two nodes padded (`padNode`): `29` per entry and `20`. -/
theorem padNodeC_cost (hP : Includes P padNodeC.costDeps) {j : ℕ} (hj : j + 1 < 64) (γ : K)
    (c : Array K) :
    machineCost P padNodeC.costIdx [encodeValue j, encodeValue γ, encodeValue c] ≤
      33 * 2 ^ (j + 1) + 20 := by
  rw [padNodeC.costEq P hP]
  have hN : 2 ^ (j + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hj
  have h := ofFnFrom_cost P (by includes) (n := 2 ^ (j + 1)) hN _
    (.closure padNodeC.lam0.costIdx [encodeValue j, encodeValue γ, encodeValue c])
    (fun p ↦ RunsApp.of_spec (padNodeC.lam0.costSpec P (by includes) j γ c p)) 16
    (fun p ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [padNodeC.lam0.costEq P (by includes)]
      have := p.isLt
      rw [limbs_of_lt (by omega : p.val < 2 ^ 64), limbs_two_pow (by omega : j < 64),
        limbs_shift (by omega : j < 64), limbs_of_lt (by omega : j < 2 ^ 64)]
      simp only [max_self]
      split_ifs <;> omega) 0 (Nat.zero_le _)
  rw [ofFnFrom_length, limbs_of_lt (by omega : j + 1 < 2 ^ 64), limbs_of_lt (by omega : j < 2 ^ 64),
    limbs_shift hj]
  simp only [max_self, Nat.sub_zero] at h ⊢
  omega

/-- **The product of two nodes of height `j`** (`mulNodes`) by a plan of size `2^(j+1)`. -/
theorem mulNodesC_cost (hP : Includes P mulNodesC.costDeps) {j : ℕ} (hj : j + 1 ≤ 40)
    {Q : FFTPlan} (hQ : Q.log = j + 1) (γ : K) (a b : Array K) :
    machineCost P mulNodesC.costIdx [encodeValue j, encodeValue Q, encodeValue γ, encodeValue a,
      encodeValue b] ≤ mulNodesPrice j := by
  rw [mulNodesC.costEq P hP]
  have hN : 2 ^ (j + 1) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hj
  have ha := padNodeC_cost P (by includes) (j := j) (by omega) γ a
  have hb := padNodeC_cost P (by includes) (j := j) (by omega) γ b
  have hfa := planFwdQ_cost P (by includes) hQ hj (padNode j γ a)
  have hfb := planFwdQ_cost P (by includes) hQ hj (padNode j γ b)
  have hof := ofFnFrom_cost P (by includes) (n := 2 ^ (j + 1)) (by omega) _
    (.closure mulNodesC.lam0.costIdx [encodeValue j, encodeValue (planFwd Q (padNode j γ a)),
      encodeValue (planFwd Q (padNode j γ b))])
    (fun p ↦ RunsApp.of_spec (mulNodesC.lam0.costSpec P (by includes) j _ _ p)) 38
    (fun p ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [mulNodesC.lam0.costEq P (by includes)]) 0 (Nat.zero_le _)
  have hi := planInvQ_cost P (by includes) hQ hj (Array.ofFn fun p : Fin (2 ^ (j + 1)) ↦
    (planFwd Q (padNode j γ a)).getD p.val 0 * (planFwd Q (padNode j γ b)).getD p.val 0)
  rw [ofFnFrom_length, limbs_of_lt (by omega : j + 1 < 2 ^ 64), limbs_of_lt (by omega : j < 2 ^ 64),
    limbs_shift (by omega)]
  simp only [max_self, Nat.sub_zero] at hof ⊢
  unfold planFwdPrice at hfa hfb
  unfold planInvPrice at hi
  unfold mulNodesPrice
  omega

theorem length_pairNodes (f : Array K → Array K → Array K) :
    ∀ l : List (Array K), (pairNodes f l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [pairNodes]
  | a :: b :: l => by
    rw [pairNodes, List.length_cons, length_pairNodes f l]
    simp only [List.length_cons]
    omega

/-- The products of adjacent pairs (`pairNodes`), a product at most `B`. -/
theorem pairNodesC_cost (hP : Includes P pairNodesC.costDeps) (f : Array K → Array K → Array K)
    (fVal : MachineValue)
    (hf : ∀ a b, RunsApp P fVal [encodeValue a, encodeValue b] (encodeValue (f a b))) (B : ℕ)
    (hB : ∀ a b : Array K, appCost P fVal [encodeValue a, encodeValue b] ≤ B) :
    ∀ l : List (Array K), machineCost P pairNodesC.costIdx [fVal, encodeValue l] ≤
      (B + 18) * (l.length / 2) + 7
  | [] => by rw [pairNodesC.costEq_nil P hP f fVal hf]; omega
  | [a] => by rw [pairNodesC.costEq_cons P hP f fVal hf]; simp
  | a :: b :: t => by
    rw [pairNodesC.costEq_cons P hP f fVal hf]
    have h1 := pairNodesC_cost hP f fVal hf B hB t
    have h2 := hB a b
    have e : (t.length + 1 + 1) / 2 = t.length / 2 + 1 := by omega
    simp only [List.length_cons, e]
    nlinarith

/-- **The product tree of `2^κ` columns** (`treeRoot`), `κ < 40`. -/
theorem treeRootC_cost (hP : Includes P treeRootC.costDeps) {κ : ℕ} (hκ : κ ≤ 40) (T : List ℕ)
    (hT : T.length = 2 ^ κ) (hlt : ∀ v ∈ T, v < 2 ^ 64) :
    machineCost P treeRootC.costIdx [encodeValue κ, encodeValue T] ≤ treeRootPrice κ := by
  rw [treeRootC.costEq P hP]
  have hm := map_cost P (by includes) _ (.closure treeRootC.lam1.costIdx [])
    (fun v ↦ RunsApp.of_spec (treeRootC.lam1.costSpec P (by includes) v)) 9 T
    (fun v hv ↦ by
      rw [appCost_fn, List.nil_append, treeRootC.lam1.costEq P (by includes), List.length_nil,
        limbs_of_lt (hlt v hv)])
  have hr := rangeLoop_cost P (by includes) κ [] (by omega)
  have hfold := listFoldl_range'_le P (by includes) _ (.closure treeRootC.lam0.costIdx [])
    (fun ns j ↦ RunsApp.of_spec (treeRootC.lam0.costSpec P (by includes) ns j))
    (fun j ↦ treeStepPrice κ j) (fun j ns ↦ ns.length = 2 ^ (κ - j)) κ
    (fun j ns hj hns ↦ by
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [length_pairNodes, hns, show κ - j = κ - (j + 1) + 1 by omega, pow_succ]
        omega
      · simp only [appCost_fn, List.nil_append, List.length_nil, Nat.add_zero]
        rw [treeRootC.lam0.costEq P (by includes)]
        have h1 := mkPlanC_cost P (by includes) (j := j + 1) (by omega)
        have h2 := gammaAtC_cost P (by includes) (j := j) (by omega)
        have h3 := pairNodesC_cost P (by includes) _
          (.closure treeRootC.lam0.lam0.costIdx [encodeValue j, encodeValue (mkPlan (j + 1)),
            encodeValue (gammaAt j)])
          (fun a b ↦ RunsApp.of_spec (treeRootC.lam0.lam0.costSpec P (by includes) j _ _ a b))
          (mulNodesPrice j + 9)
          (fun a b ↦ by
            simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
              List.length_nil]
            rw [treeRootC.lam0.lam0.costEq P (by includes)]
            have := mulNodesC_cost P (by includes) (j := j) (by omega) (Q := mkPlan (j + 1))
              (mkPlan_log _) (gammaAt j) a b
            omega) ns
        rw [hns, show κ - j = κ - (j + 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
          at h3
        rw [limbs_of_lt (by omega : j + 1 < 2 ^ 64), limbs_of_lt (by omega : j < 2 ^ 64)]
        unfold treeStepPrice mkPlanPrice
        simp only [max_self]
        nlinarith) κ 0 (T.map fun v ↦ #[K.ofBits v]) (by omega)
      (by rw [List.length_map, hT, Nat.sub_zero])
  rw [← List.range_eq_range'] at hfold
  simp only [Nat.zero_add] at hfold
  rw [hT] at hm
  unfold treeRootPrice
  generalize List.foldl _ _ _ = l
  cases l <;> dsimp only <;> omega

/-! ## The derivative and the domain's constant -/

/-- `Ŵ_i'` (`normDeriv`): `i` of the `γ_t`, their product, `γ_i` and an inverse. -/
theorem normDerivC_cost (hP : Includes P normDerivC.costDeps) {i : ℕ} (hi : i < 64) :
    machineCost P normDerivC.costIdx [encodeValue i] ≤ 94 * 2 ^ i + 89 * i + 2893 := by
  rw [normDerivC.costEq P hP]
  have hr := rangeLoop_cost P (by includes) i [] (by omega)
  have hm := map_cost_sum P (by includes) _ (.closure normDerivC.lam0.costIdx [])
    (fun t ↦ RunsApp.of_spec (normDerivC.lam0.costSpec P (by includes) t))
    (fun t ↦ 47 * 2 ^ t + 21) (List.range i)
    (fun t ht ↦ by
      rw [appCost_fn, List.nil_append, normDerivC.lam0.costEq P (by includes), List.length_nil]
      have := gammaAtC_cost P (by includes) (j := t) (by have := List.mem_range.1 ht; omega)
      omega)
  have hp := prodKC_cost P (by includes) ((List.range i).map gammaAt)
  have hg := gammaAtC_cost P (by includes) hi
  have hv := invK_cost P (by includes) (gammaAt i)
  rw [sum_map_range] at hm
  simp only [sum_add_distrib, ← mul_sum, sum_two_pow, sum_const, card_range, smul_eq_mul] at hm
  rw [List.length_map, List.length_range] at hp
  have := Nat.one_le_two_pow (n := i)
  omega

/-- **The derivative's coefficients** (`derivCoeffs`), `κ < 40`. -/
theorem derivCoeffsC_cost (hP : Includes P derivCoeffsC.costDeps) {κ : ℕ} (hκ : κ ≤ 40)
    (c : Array K) :
    machineCost P derivCoeffsC.costIdx [encodeValue κ, encodeValue c] ≤ derivCoeffsPrice κ := by
  rw [derivCoeffsC.costEq P hP]
  have hN : 2 ^ κ ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA := ofFnFrom_cost_sum0 P (by includes) (n := κ) (by omega) _
    (.closure derivCoeffsC.lam0.costIdx [encodeValue κ])
    (fun i ↦ RunsApp.of_spec (derivCoeffsC.lam0.costSpec P (by includes) κ i))
    (fun i ↦ 94 * 2 ^ i + 89 * κ + 2896)
    (fun i ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [derivCoeffsC.lam0.costEq P (by includes)]
      have := normDerivC_cost P (by includes) (i := i.val) (by have := i.isLt; omega)
      have := i.isLt
      nlinarith)
  simp only [sum_add_distrib, ← mul_sum, sum_two_pow, sum_const, card_range, smul_eq_mul] at hA
  have eA : κ * (89 * κ) = 89 * (κ * κ) := by ring
  have hB := ofFnFrom_cost P (by includes) (n := 2 ^ κ) (by omega) _
    (.closure derivCoeffsC.lam1.costIdx [encodeValue κ, encodeValue c,
      encodeValue (Array.ofFn fun i : Fin κ ↦ normDeriv i.val)])
    (fun m ↦ RunsApp.of_spec (derivCoeffsC.lam1.costSpec P (by includes) κ c _ m)) (98 * κ + 32)
    (fun m ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [derivCoeffsC.lam1.costEq P (by includes)]
      have hm := m.isLt
      have h1 := rangeLoop_cost P (by includes) κ [] (by omega)
      have h2 := map_cost P (by includes) _
        (.closure derivCoeffsC.lam1.lam0.costIdx [encodeValue κ, encodeValue c,
          encodeValue (Array.ofFn fun i : Fin κ ↦ normDeriv i.val), encodeValue m])
        (fun i ↦ RunsApp.of_spec (derivCoeffsC.lam1.lam0.costSpec P (by includes) κ c _ m i)) 56
        (List.range κ)
        (fun i hi ↦ by
          have hi := List.mem_range.1 hi
          simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons,
            List.length_nil]
          rw [derivCoeffsC.lam1.lam0.costEq P (by includes)]
          have hpi : 2 ^ i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := testBit_cost P (by includes) m.val i (by omega) (by omega)
          rw [limbs_shift (by omega), limbs_of_lt (by omega : i < 2 ^ 64),
            limbs_of_lt (by omega : m.val + 2 ^ i < 2 ^ 64), limbs_of_lt (by omega : m.val < 2 ^ 64),
            limbs_two_pow (by omega)]
          simp only [max_self]
          split_ifs <;> omega)
      have h3 := sumKC_cost P (by includes) ((List.range κ).map fun i ↦
        if m.val.testBit i = true then 0
        else (Array.ofFn fun i : Fin κ ↦ normDeriv i.val).getD i 0 * c.getD (m.val + 2 ^ i) 0)
      rw [List.length_map, List.length_range] at h3
      rw [List.length_range] at h2
      omega) 0 (Nat.zero_le _)
  rw [ofFnFrom_length, ofFnFrom_length, limbs_shift (by omega), limbs_of_lt (by omega : κ < 2 ^ 64)]
  simp only [max_self, Nat.sub_zero] at hB ⊢
  unfold derivCoeffsPrice
  have e1 : (98 * κ + 32 + 16) * 2 ^ κ = 98 * (κ * 2 ^ κ) + 48 * 2 ^ κ := by ring
  have e2 : (98 * κ + 143) * 2 ^ κ = 98 * (κ * 2 ^ κ) + 143 * 2 ^ κ := by ring
  have := Nat.one_le_two_pow (n := κ)
  omega

/-- **`c_D`** (`domainDeriv`), `n ≤ 2^40`. -/
theorem domainDerivC_cost (hP : Includes P domainDerivC.costDeps) {n : ℕ} (hn : n ≤ 2 ^ 40) :
    machineCost P domainDerivC.costIdx [encodeValue n] ≤ domainDerivPrice n := by
  rw [domainDerivC.costEq P hP]
  have hr := rangeLoop_cost P (by includes) (n - 1) [] (by omega)
  have hm := map_cost P (by includes) _ (.closure domainDerivC.lam0.costIdx [])
    (fun u ↦ RunsApp.of_spec (domainDerivC.lam0.costSpec P (by includes) u)) 5 (List.range (n - 1))
    (fun u hu ↦ by
      have := List.mem_range.1 hu
      rw [appCost_fn, List.nil_append, domainDerivC.lam0.costEq P (by includes), List.length_nil,
        limbs_of_lt (by omega : u < 2 ^ 64), limbs_of_lt (by omega : u + 1 < 2 ^ 64)]
      simp)
  have hp := prodKC_cost P (by includes) ((List.range (n - 1)).map fun u ↦ K.ofBits (u + 1))
  rw [List.length_map, List.length_range] at hp
  rw [List.length_range] at hm
  rw [limbs_of_lt (by omega : n < 2 ^ 64)]
  unfold domainDerivPrice
  omega

/-! ## The locator -/

theorem length_batchInvAux : ∀ (l : List K) (p : K), (batchInvAux l p).1.length = l.length
  | [], _ => rfl
  | b :: l, p => by
    simp only [batchInvAux, List.length_cons, length_batchInvAux l (p * b)]

/-- **The locator of `2^κ` present columns below `2^(κ+R)`** (`locator`), `κ + R ≤ 40`: within
`locatorPrice κ R`. -/
theorem locatorC_cost (hP : Includes P locatorC.costDeps) {κ R : ℕ} (hκR : κ + R ≤ 40)
    (T : List ℕ) (hT : T.length = 2 ^ κ) (hlt : ∀ v ∈ T, v < 2 ^ (κ + R)) :
    machineCost P locatorC.costIdx [encodeValue κ, encodeValue R, encodeValue T] ≤
      locatorPrice κ R := by
  rw [locatorC.costEq P hP]
  have hn : 2 ^ (κ + R) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hκR
  have hN : 2 ^ κ ≤ 2 ^ (κ + R) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRn : 2 ^ R ≤ 2 ^ (κ + R) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt64 : ∀ v ∈ T, v < 2 ^ 64 := fun v hv ↦ by have := hlt v hv; omega
  have c1 := mkPlanC_cost P (by includes) hκR
  have c2 := cosetPlanC_cost P (by includes) (κ := κ) (by omega) (K.ofBits (2 ^ (κ + R)))
  have c3 := treeRootC_cost P (by includes) (κ := κ) (by omega) T hT hlt64
  have c4 := derivCoeffsC_cost P (by includes) (κ := κ) (by omega) (treeRoot κ T)
  have c5 := planFwdQ_cost P (by includes) (Q := mkPlan (κ + R)) (mkPlan_log _) hκR
    (derivCoeffs κ (treeRoot κ T))
  have c6 := rangeLoop_cost P (by includes) κ [] (by omega)
  have c7 := map_cost_sum P (by includes) _ (.closure normDerivC.lam0.costIdx [])
    (fun t ↦ RunsApp.of_spec (normDerivC.lam0.costSpec P (by includes) t))
    (fun t ↦ 47 * 2 ^ t + 21) (List.range κ)
    (fun t ht ↦ by
      rw [appCost_fn, List.nil_append, normDerivC.lam0.costEq P (by includes), List.length_nil]
      have := gammaAtC_cost P (by includes) (j := t) (by have := List.mem_range.1 ht; omega)
      omega)
  rw [sum_map_range] at c7
  simp only [sum_add_distrib, ← mul_sum, sum_two_pow, sum_const, card_range, smul_eq_mul] at c7
  have c8 := prodKC_cost P (by includes) ((List.range κ).map gammaAt)
  rw [List.length_map, List.length_range] at c8
  have c9 := map_cost P (by includes) _
    (.closure locatorC.lam0.costIdx [encodeValue (planFwd (mkPlan (κ + R))
      (derivCoeffs κ (treeRoot κ T))), encodeValue (mkPlan (κ + R)),
      encodeValue ((List.range κ).map gammaAt).prod, encodeValue (treeRoot κ T)])
    (fun v ↦ RunsApp.of_spec (locatorC.lam0.costSpec P (by includes) _ _ _ _ v)) 10 T
    (fun v _ ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [locatorC.lam0.costEq P (by includes)])
  have c10 := batchInvAux_cost P (by includes) (T.map fun v ↦ ((List.range κ).map gammaAt).prod +
    (planFwd (mkPlan (κ + R)) (derivCoeffs κ (treeRoot κ T))).getD v 0) 1
  rw [List.length_map] at c10
  have c10' := batchInvC.costEq P (by includes) (T.map fun v ↦ ((List.range κ).map gammaAt).prod +
    (planFwd (mkPlan (κ + R)) (derivCoeffs κ (treeRoot κ T))).getD v 0)
  have c11 := planFwdQ_cost P (by includes) (Q := cosetPlan κ (K.ofBits (2 ^ (κ + R)))) (j := κ) rfl
    (by omega) (treeRoot κ T)
  have c12 := subspacePoly_cost P (by includes) κ (by omega) (K.ofBits (2 ^ (κ + R)))
  have c13 := domainDerivC_cost P (by includes) hn
  have c14 := subspacePoly_cost P (by includes) (κ + R) (by omega) (K.ofBits (2 ^ (κ + R)))
  have c15 := invK_cost P (by includes)
    (subspacePoly (κ + R) (K.ofBits (2 ^ (κ + R))))
  have c16 := spanProdC_cost P (by includes) _
    (.closure locatorC.lam1.costIdx [encodeValue κ, encodeValue (K.ofBits (2 ^ (κ + R))),
      encodeValue (2 ^ (κ + R))])
    (fun t ↦ RunsApp.of_spec (locatorC.lam1.costSpec P (by includes) κ _ _ t))
    (fun t ↦ 94 * 2 ^ (κ + t) + 2893) R (by omega)
    (fun t ht ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [locatorC.lam1.costEq P (by includes), limbs_of_lt (by omega : κ + t < 2 ^ 64),
        limbs_of_lt (by omega : κ < 2 ^ 64), limbs_of_lt (by omega : t < 2 ^ 64)]
      have := normSubspacePolyC_cost P (by includes) (i := κ + t) (by omega)
        (K.ofBits (2 ^ (κ + R)))
      simp only [max_self]
      omega)
  have e16 : ∑ t ∈ range R, (94 * 2 ^ (κ + t) + 2893 + 36) ≤ 94 * 2 ^ (κ + R) + 2929 * R := by
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
    have : ∑ t ∈ range R, 2 ^ (κ + t) = 2 ^ κ * (2 ^ R - 1) := by
      rw [← sum_two_pow, mul_sum]; exact sum_congr rfl fun t _ ↦ by rw [pow_add]
    rw [this, pow_add]
    have := Nat.one_le_two_pow (n := R)
    have : 2 ^ κ * (2 ^ R - 1) ≤ 2 ^ κ * 2 ^ R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have c17 := listZipWith_le P (by includes) _ (.closure locatorC.lam2.costIdx [])
    (fun a b ↦ RunsApp.of_spec (locatorC.lam2.costSpec P (by includes) a b)) 5 T
    (batchInv (T.map fun v ↦ ((List.range κ).map gammaAt).prod +
      (planFwd (mkPlan (κ + R)) (derivCoeffs κ (treeRoot κ T))).getD v 0))
    (fun a _ b _ ↦ by rw [appCost_fn, List.nil_append, locatorC.lam2.costEq P (by includes),
      List.length_nil])
  have c18 := ofFnFrom_cost P (by includes) (n := 2 ^ κ) (by omega) _
    (.closure locatorC.lam3.costIdx [encodeValue κ,
      encodeValue (planFwd (cosetPlan κ (K.ofBits (2 ^ (κ + R)))) (treeRoot κ T)),
      encodeValue (domainDeriv (2 ^ (κ + R)) * (subspacePoly (κ + R) (K.ofBits (2 ^ (κ + R))))⁻¹),
      encodeValue (subspacePoly κ (K.ofBits (2 ^ (κ + R)))),
      encodeValue (cosetPlan κ (K.ofBits (2 ^ (κ + R)))), encodeValue (K.ofBits (2 ^ (κ + R))),
      encodeValue (2 ^ (κ + R)), encodeValue (treeRoot κ T)])
    (fun j ↦ RunsApp.of_spec (locatorC.lam3.costSpec P (by includes) κ _ _ _ _ _ _ _ j)) 42
    (fun j ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [locatorC.lam3.costEq P (by includes)]) 0 (Nat.zero_le _)
  rw [ofFnFrom_length, limbs_of_lt (by omega : κ + R < 2 ^ 64), limbs_of_lt (by omega : κ < 2 ^ 64),
    limbs_of_lt (by omega : R < 2 ^ 64), limbs_shift (by omega), limbs_shift (by omega),
    limbs_two_pow (by omega)]
  have hbl : (batchInv (T.map fun v ↦ ((List.range κ).map gammaAt).prod +
      (planFwd (mkPlan (κ + R)) (derivCoeffs κ (treeRoot κ T))).getD v 0)).length = 2 ^ κ := by
    rw [batchInv, length_batchInvAux, List.length_map, hT]
  rw [hbl, hT, min_self] at c17
  rw [hT] at c9 c10
  simp only [max_self, Nat.sub_zero] at c18 ⊢
  unfold locatorPrice planFwdPrice at *
  unfold mkPlanPrice
  have := Nat.one_le_two_pow (n := κ)
  omega

end

end Recursion.ErasureCost
