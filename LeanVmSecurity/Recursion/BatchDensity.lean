/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.BatchOracle
public import ArkLib.Data.Probability.Instances
public import LeanVmSecurity.Compiled.CostScale

/-! The batching relation's density at every challenge key. The lambda draw over `2n` claims of
`n` children is bad with probability at most `(2n - 1) / |E|`: the batched discrepancy is a nonzero
polynomial of degree below `2n` in lambda. Each quadratic sumcheck round is bad with probability at
most `2 / |E|`: the round discrepancy has degree at most two in the round challenge. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Recursion.Batch
open LeanVmSecurity.Field LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security StateRestoration
open OracleComp OracleSpec Polynomial
open scoped ENNReal

attribute [local instance] Protocol.RingSwitch.sampleableE

section PolyLE

/-- A field function given by a polynomial of degree at most `d`. -/
def PolyLE (d : ℕ) (f : E → E) : Prop := ∃ P : E[X], P.natDegree ≤ d ∧ ∀ r, f r = P.eval r

/-- Constants have degree zero. -/
theorem PolyLE.const (c : E) : PolyLE 0 (fun _ => c) := ⟨C c, by simp, by simp⟩

/-- The identity has degree one. -/
theorem PolyLE.id : PolyLE 1 (fun r => r) := ⟨X, natDegree_X_le, by simp⟩

/-- Degree bounds may be raised. -/
theorem PolyLE.mono {d e : ℕ} {f : E → E} (le : d ≤ e) (h : PolyLE d f) : PolyLE e f :=
  let ⟨P, hP, ev⟩ := h
  ⟨P, hP.trans le, ev⟩

/-- Sums keep a common degree bound. -/
theorem PolyLE.add {d : ℕ} {f g : E → E} (hf : PolyLE d f) (hg : PolyLE d g) :
    PolyLE d (fun r => f r + g r) :=
  let ⟨P, hP, ef⟩ := hf
  let ⟨Q, hQ, eg⟩ := hg
  ⟨P + Q, (natDegree_add_le _ _).trans (max_le hP hQ), fun r => by show f r + g r = _; rw [ef, eg, Polynomial.eval_add]⟩

/-- Differences keep a common degree bound. -/
theorem PolyLE.sub {d : ℕ} {f g : E → E} (hf : PolyLE d f) (hg : PolyLE d g) :
    PolyLE d (fun r => f r - g r) :=
  let ⟨P, hP, ef⟩ := hf
  let ⟨Q, hQ, eg⟩ := hg
  ⟨P - Q, (natDegree_sub_le _ _).trans (max_le hP hQ), fun r => by show f r - g r = _; rw [ef, eg, Polynomial.eval_sub]⟩

/-- Products add degree bounds. -/
theorem PolyLE.mul {d e : ℕ} {f g : E → E} (hf : PolyLE d f) (hg : PolyLE e g) :
    PolyLE (d + e) (fun r => f r * g r) :=
  let ⟨P, hP, ef⟩ := hf
  let ⟨Q, hQ, eg⟩ := hg
  ⟨P * Q, (natDegree_mul_le).trans (Nat.add_le_add hP hQ), fun r => by show f r * g r = _; rw [ef, eg, Polynomial.eval_mul]⟩

/-- Finite sums keep a common degree bound. -/
theorem PolyLE.finset_sum {ι : Type} (s : Finset ι) {d : ℕ} (f : ι → E → E)
    (h : ∀ i ∈ s, PolyLE d (f i)) : PolyLE d (fun r => ∑ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (PolyLE.const 0).mono (Nat.zero_le d)
  | insert a s fresh ih =>
    simp only [Finset.sum_insert fresh]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i member => h i (Finset.mem_insert_of_mem member))

/-- List sums keep a common degree bound. -/
theorem PolyLE.list_sum {α : Type} (l : List α) {d : ℕ} (f : α → E → E)
    (h : ∀ a ∈ l, PolyLE d (f a)) : PolyLE d (fun r => (l.map fun a => f a r).sum) := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using (PolyLE.const 0).mono (Nat.zero_le d)
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b member => h b (List.mem_cons_of_mem a member))

/-- Finite products add their degree bounds. -/
theorem PolyLE.finset_prod {ι : Type} (s : Finset ι) (d : ι → ℕ) (f : ι → E → E)
    (h : ∀ i ∈ s, PolyLE (d i) (f i)) : PolyLE (∑ i ∈ s, d i) (fun r => ∏ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using PolyLE.const 1
  | insert a s fresh ih =>
    simp only [Finset.prod_insert fresh, Finset.sum_insert fresh]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i member => h i (Finset.mem_insert_of_mem member))

/-- A degree-bounded function that is somewhere nonzero vanishes at a uniform point with
probability at most its degree over `|E|`. -/
theorem PolyLE.prob_zero_le {d : ℕ} {f : E → E} (h : PolyLE d f) (nonzero : ∃ r, f r ≠ 0) :
    Pr{let r ← ($ᵗ E : ProbComp E)}[f r = 0] ≤ (d : ℝ≥0∞) / Fintype.card E := by
  obtain ⟨P, hP, ev⟩ := h
  obtain ⟨r, hr⟩ := nonzero
  have ne : P ≠ 0 := fun zero => hr (by rw [ev, zero, eval_zero])
  have bound := Probability.prob_polynomial_eval_eq_le (q := (0 : E[X])) ne hP (by simp)
  refine (prEvent_mono _ _ _ (fun x hx => ?_)).trans bound
  rw [← ev x, eval_zero]
  exact hx

end PolyLE

section Algebra

variable {setup : Setup}

/-- `eqFactor` is affine in its first argument. -/
theorem PolyLE.eqFactor_left {d : ℕ} {g : E → E} (h : PolyLE d g) (b : E) :
    PolyLE d (fun r => eqFactor (g r) b) := by
  unfold eqFactor
  have one : PolyLE d (fun r => (1 - g r) * (1 - b)) := by
    simpa only [Nat.add_zero] using ((PolyLE.const 1).mono (Nat.zero_le d) |>.sub h).mul (PolyLE.const (1 - b))
  have two : PolyLE d (fun r => g r * b) := by
    simpa only [Nat.add_zero] using h.mul (PolyLE.const b)
  exact one.add two

/-- `eqFactor` is affine in its second argument. -/
theorem PolyLE.eqFactor_right {d : ℕ} {g : E → E} (h : PolyLE d g) (a : E) :
    PolyLE d (fun r => eqFactor a (g r)) := by
  have := h.eqFactor_left a
  refine this.mono le_rfl |> fun ⟨P, hP, ev⟩ => ⟨P, hP, fun r => ?_⟩
  rw [← ev r]
  unfold eqFactor
  ring

/-- A coordinate of `point ++ r :: tail` is the challenge exactly at the position after `point`. -/
theorem PolyLE.coordinate (point tail : List E) (k : ℕ) :
    PolyLE (if k = point.length then 1 else 0) (fun r => (point ++ r :: tail).getD k 0) := by
  rcases lt_trichotomy k point.length with lt | rfl | gt
  · simp only [show ¬ k = point.length by omega, ↓reduceIte]
    refine ⟨C (point.getD k 0), by simp, fun r => ?_⟩
    simp only [eval_C, List.getD_eq_getElem?_getD, List.getElem?_append_left lt]
  · simp only [↓reduceIte]
    refine ⟨X, natDegree_X_le, fun r => ?_⟩
    simp only [eval_X, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  · simp only [show ¬ k = point.length by omega, ↓reduceIte]
    refine ⟨C ((point ++ 0 :: tail).getD k 0), by simp, fun r => ?_⟩
    simp only [eval_C, List.getD_eq_getElem?_getD, List.getElem?_append_right gt.le]
    obtain ⟨j, hj⟩ : ∃ j, k - point.length = j + 1 := ⟨k - point.length - 1, by omega⟩
    rw [hj, List.getElem?_cons_succ, List.getElem?_cons_succ]

/-- At most one coordinate of an `n`-variable point is the challenge. -/
theorem coordinate_degree_le (n K : ℕ) :
    ∑ k : Fin n, (if k.val = K then 1 else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun k : Fin n => k.val = K) ⊆
      (if h : K < n then {⟨K, h⟩} else ∅) := by
    intro k member
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member
    split
    · exact Finset.mem_singleton.mpr (Fin.ext member)
    · omega
  refine (Nat.cast_le.mpr (Finset.card_le_card this)).trans ?_
  split <;> simp

/-- An equality-weight product at a point with one free coordinate is affine in that coordinate. -/
theorem PolyLE.eqProduct (n : ℕ) (point tail : List E) (other : Fin n → E) (left : Bool) :
    PolyLE 1 (fun r => ∏ k : Fin n, if left then eqFactor ((point ++ r :: tail).getD k.val 0) (other k)
      else eqFactor (other k) ((point ++ r :: tail).getD k.val 0)) := by
  apply PolyLE.mono (coordinate_degree_le n point.length)
  apply PolyLE.finset_prod
  intro k _
  have coordinate := PolyLE.coordinate point tail k.val
  cases left
  · exact coordinate.eqFactor_right (other k)
  · exact coordinate.eqFactor_left (other k)

/-- The bytecode multilinear is affine in each coordinate. -/
theorem PolyLE.bytecodeMle_affine (point tail : List E) :
    PolyLE 1 (fun r => setup.bytecodeMle (fun k => (point ++ r :: tail).getD k.val 0)) := by
  unfold Setup.bytecodeMle mle
  apply PolyLE.finset_sum
  intro i _
  have product := PolyLE.eqProduct setup.variables point tail (fun k => bit i.val k.val) true
  simp only [ite_true] at product
  have getD (r : E) (k : Fin setup.variables) :
      (List.ofFn fun k : Fin setup.variables => (point ++ r :: tail).getD k.val 0).getD k.val 0 =
        (point ++ r :: tail).getD k.val 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [Fin.is_lt]
    rfl
  simp only [getD]
  simpa only [Nat.zero_add] using (PolyLE.const _).mul product

/-- The batching weight is affine in each coordinate. -/
theorem PolyLE.weight_affine (inputs : List (Input setup)) (lambda : E) (point tail : List E) :
    PolyLE 1 (fun r => weight inputs lambda (point ++ r :: tail)) := by
  unfold Batch.weight
  apply PolyLE.list_sum
  intro claim _
  have product := PolyLE.eqProduct setup.variables point tail (fun k => claim.1.point k) false
  simp only [Bool.false_eq_true, ite_false] at product
  simpa only [Nat.zero_add] using (PolyLE.const _).mul product

/-- The round residual has degree at most two in the round challenge. -/
theorem PolyLE.residual_quadratic (inputs : List (Input setup)) (lambda : E) (point : List E) :
    PolyLE 2 (fun r => residual inputs lambda (point ++ [r])) := by
  have unfolded : (fun r => residual inputs lambda (point ++ [r])) = fun r =>
      cubeSum (setup.variables - (point.length + 1)) fun tail =>
        setup.bytecodeMle (fun k => (point ++ r :: tail).getD k.val 0) *
          weight inputs lambda (point ++ r :: tail) := by
    funext r
    simp only [Batch.residual, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [unfolded]
  unfold Batch.cubeSum
  refine PolyLE.finset_sum Finset.univ _ (fun i _ => ?_)
  exact (PolyLE.bytecodeMle_affine point _).mul (PolyLE.weight_affine inputs lambda point _)

/-- The compressed quadratic has degree at most two in its challenge. -/
theorem PolyLE.evaluate_quadratic (current : E) (message : Message) :
    PolyLE 2 (fun r => evaluate current message r) := by
  unfold Batch.evaluate
  refine ⟨C message.2 * X ^ 2 + C (current + message.1 + message.1 + message.2) * X +
    C (current + message.1), ?_, fun r => ?_⟩
  · compute_degree!
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

/-- A weighted sum over a cube distributes over a list sum. -/
theorem sum_mul_list_sum {α : Type} {m : ℕ} (t : Fin m → E) (l : List α) (g : Fin m → α → E) :
    ∑ i, t i * (l.map (g i)).sum = (l.map fun a => ∑ i, t i * g i a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

/-- The full residual sum batches the true bytecode values of the claims. -/
theorem residual_nil (inputs : List (Input setup)) (lambda : E) :
    residual inputs lambda [] =
      ((claims inputs).zipIdx.map fun (claim, index) => lambda ^ index * setup.bytecodeMle claim.point).sum := by
  unfold residual cubeSum weight
  simp only [List.length_nil, Nat.sub_zero, List.nil_append]
  have table (i : Fin (2 ^ setup.variables)) :
      setup.bytecodeMle (fun k => (List.ofFn fun k : Fin setup.variables => bit i.val k.val).getD k.val 0) =
        ofK (setup.bytecodeTable i.val) := by
    unfold Setup.bytecodeMle
    have list : (List.ofFn fun k : Fin setup.variables =>
        (List.ofFn fun k : Fin setup.variables => bit i.val k.val).getD k.val 0) =
          List.ofFn fun k : Fin setup.variables => bit i.val k.val := by
      apply congrArg List.ofFn
      funext k
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [Fin.is_lt]
      rfl
    rw [list, mle_bits]
  simp only [table]
  rw [sum_mul_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  obtain ⟨claim, index⟩ := pair
  simp only [Setup.bytecodeMle, mle, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have getD (k : Fin setup.variables) :
      (List.ofFn fun k : Fin setup.variables => bit i.val k.val).getD k.val 0 = bit i.val k.val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [Fin.is_lt]
    rfl
  have getD' (k : Fin setup.variables) : (List.ofFn claim.point).getD k.val 0 = claim.point k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [Fin.is_lt]
    rfl
  simp only [getD, getD']
  ring

/-- Coefficients of a list of monomials indexed from an offset. -/
theorem zipIdx_coeff {α : Type} (f : α → E) (l : List α) (n k : ℕ) :
    ((l.zipIdx n).map fun p : α × ℕ => C (f p.1) * X ^ p.2).sum.coeff k =
      if n ≤ k then (l[k - n]?.map f).getD 0 else 0 := by
  induction l generalizing n with
  | nil => split <;> simp
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, coeff_add, coeff_C_mul_X_pow, ih]
    by_cases kn : k = n
    · subst kn
      simp
    · by_cases le : n ≤ k
      · have succ : n + 1 ≤ k := by omega
        obtain ⟨j, hj⟩ : ∃ j, k - n = j + 1 := ⟨k - n - 1, by omega⟩
        simp only [kn, ↓reduceIte, succ, le, hj, List.getElem?_cons_succ, zero_add,
          show k - (n + 1) = j by omega]
      · simp only [kn, ↓reduceIte, show ¬ n + 1 ≤ k by omega, le, add_zero]

/-- A list of monomials indexed from an offset has degree below the offset plus the length. -/
theorem zipIdx_natDegree {α : Type} (f : α → E) (l : List α) (n : ℕ) :
    ((l.zipIdx n).map fun p : α × ℕ => C (f p.1) * X ^ p.2).sum.natDegree ≤ n + l.length - 1 := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
    refine (natDegree_add_le _ _).trans (max_le ?_ ((ih (n + 1)).trans (by omega)))
    exact natDegree_C_mul_X_pow_le _ _ |>.trans (by omega)

/-- A difference of mapped list sums is the sum of differences. -/
theorem list_sum_sub {α : Type} (l : List α) (f g : α → E) :
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

/-- The lambda draw over false inputs succeeds only at a root of a nonzero polynomial of degree
below the number of claims. -/
theorem lambda_bad_le (inputs : List (Input setup)) (false_input : ¬ AllTrue inputs) :
    Pr{let lambda ← ($ᵗ E : ProbComp E)}[target inputs lambda = residual inputs lambda []] ≤
      ((claims inputs).length - 1 : ℕ) / Fintype.card E := by
  classical
  let d : Claim setup → E := fun claim => claim.value - setup.bytecodeMle claim.point
  let Q : E[X] := (((claims inputs).zipIdx 0).map fun p => C (d p.1) * X ^ p.2).sum
  have eval (lambda : E) : Q.eval lambda = target inputs lambda - residual inputs lambda [] := by
    rw [residual_nil]
    unfold target
    rw [list_sum_sub]
    simp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro pair _
    simp only [d, Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  obtain ⟨claim, member, notTrue⟩ : ∃ claim ∈ claims inputs, ¬ claim.True := by
    by_contra all
    exact false_input fun claim member => by_contra fun notTrue => all ⟨claim, member, notTrue⟩
  obtain ⟨k, hk⟩ := List.getElem_of_mem member
  have nonzero : Q ≠ 0 := by
    intro zero
    have coefficient := zipIdx_coeff d (claims inputs) 0 k
    change Q.coeff k = _ at coefficient
    rw [zero, coeff_zero, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k)), Nat.sub_zero,
      List.getElem?_eq_getElem hk.1] at coefficient
    simp only [Option.map_some, Option.getD_some, d, hk.2] at coefficient
    exact notTrue (sub_eq_zero.mp coefficient.symm).symm
  have bound := Probability.prob_polynomial_eval_eq_le (q := (0 : E[X])) nonzero
    ((zipIdx_natDegree d (claims inputs) 0).trans_eq (by rw [Nat.zero_add])) (by simp)
  refine (prEvent_mono _ _ _ (fun lambda equal => ?_)).trans bound
  rw [eval, equal, sub_self, eval_zero]

/-- Every input contributes its fresh and carried claims. -/
theorem claims_length (inputs : List (Input setup)) : (claims inputs).length = 2 * inputs.length := by
  induction inputs with
  | nil => rfl
  | cons input inputs ih =>
    simp only [claims, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- The root predicate of the round labels is the running residual claim. -/
theorem roundLabels_input (inputs : List (Input setup)) (lambda : E) (n : ℕ) (point : List E)
    (current : E) (witness : PUnit) :
    Retained.input (roundLabels inputs lambda n point current) witness ↔
      current = residual inputs lambda point := by
  cases n <;> exact Iff.rfl

/-- Every sumcheck key draws a field element. -/
theorem roundsChallenge_eq : (n : ℕ) → (pre : Prefix PUnit (roundsCoin n)) → pre.Challenge = E
  | 0, ⟨_, pre⟩ => nomatch pre
  | _ + 1, ⟨_, .inl _⟩ => rfl
  | n + 1, ⟨_, .inr ⟨_, pre⟩⟩ => roundsChallenge_eq n pre

/-- A quadratic sumcheck key is bad only at a root of a degree-two discrepancy that is nonzero
somewhere, fixed by the strict prefix. -/
theorem rounds_bad (inputs : List (Input setup)) (lambda : E) : (n : ℕ) → (point : List E) →
    (current : E) → (pre : Prefix PUnit (roundsCoin n)) → (table : PrefixTable PUnit (roundsCoin n)) →
    ∃ f : E → E, PolyLE 2 f ∧ ∀ value : pre.Challenge,
      ¬ roundState inputs lambda n point current
          (CorrelationIntractable.prefixBefore (roundsCoin n) pre table) →
        roundState inputs lambda n point current
          (CorrelationIntractable.prefixAfter (roundsCoin n) pre table value) →
        (∃ r, f r ≠ 0) ∧ f (cast (roundsChallenge_eq n pre) value) = 0
  | 0, _, _, ⟨_, pre⟩, _ => nomatch pre
  | n + 1, point, current, ⟨message, .inl _⟩, _ => by
    refine ⟨fun r => evaluate current message r - residual inputs lambda (point ++ [r]),
      (PolyLE.evaluate_quadratic current message).sub (PolyLE.residual_quadratic inputs lambda point),
      fun value before after => ⟨?_, ?_⟩⟩
    · by_contra zero
      apply before
      refine ⟨PUnit.unit, rfl, fun r => ?_⟩
      by_contra ne
      exact zero ⟨r, sub_ne_zero.mpr ne⟩
    · obtain ⟨_, _, equal⟩ := after
      exact sub_eq_zero.mpr ((roundLabels_input inputs lambda n _ _ _).mp equal)
  | n + 1, point, current, ⟨message, .inr ⟨_, pre⟩⟩, table =>
    rounds_bad inputs lambda n (point ++ [(show E from table ⟨message, .inl PUnit.unit⟩)])
      (evaluate current message (show E from table ⟨message, .inl PUnit.unit⟩)) pre
      (fun q => table ⟨message, .inr ⟨PUnit.unit, q⟩⟩)

/-- The batching density at a key with `n` children is at most `2 max(1, n) / |E|`: the lambda draw
pays at most `2n - 1` roots and each sumcheck round at most two. -/
theorem density_le (key : Key setup) :
    density setup key ≤ ((2 * max 1 key.1.length : ℕ) : ℝ≥0∞) / Fintype.card E := by
  classical
  unfold density
  refine iSup_le fun table => ?_
  obtain ⟨inputs, pre⟩ := key
  have bound : ∀ (event : E → Prop) (d : ℕ), d ≤ 2 * max 1 inputs.length →
      Pr{let value ← ($ᵗ E : ProbComp E)}[event value] ≤ (d : ℝ≥0∞) / Fintype.card E →
      Pr{let value ← ($ᵗ E : ProbComp E)}[event value] ≤
        ((2 * max 1 inputs.length : ℕ) : ℝ≥0∞) / Fintype.card E :=
    fun _ d le h => h.trans (ENNReal.div_le_div_right (by exact_mod_cast le) _)
  match pre with
  | .inl _ =>
    by_cases allTrue : AllTrue inputs
    · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun value bad => ?_)) zero_le
      obtain ⟨_, -, before, -⟩ := bad
      exact before ⟨PUnit.unit, rfl, allTrue⟩
    · refine bound _ ((claims inputs).length - 1) ((Nat.sub_le _ _).trans (by rw [claims_length]; omega)) ?_
      refine (prEvent_mono _ _ _ fun value bad => ?_).trans (lambda_bad_le inputs allTrue)
      obtain ⟨_, -, -, ⟨_, _, equal⟩⟩ := bad
      exact equal
  | .inr ⟨_, sub⟩ =>
    let fibre := Table.fibre table inputs
    obtain ⟨f, degree, roots⟩ := rounds_bad inputs (fibre (.inl PUnit.unit)) setup.variables []
      (target inputs (fibre (.inl PUnit.unit))) sub (fun q => fibre (.inr ⟨PUnit.unit, q⟩))
    by_cases nonzero : ∃ r, f r ≠ 0
    · have zeros := degree.prob_zero_le nonzero
      rw [← SampleableType.prEvent_map_cast_uniformSample (roundsChallenge_eq setup.variables (sub : Prefix PUnit (roundsCoin setup.variables))), prEvent_map] at zeros
      refine (prEvent_mono _ _ _ (fun value bad => ?_)).trans
        (zeros.trans (ENNReal.div_le_div_right (by exact_mod_cast (show 2 ≤ 2 * max 1 inputs.length by omega)) _))
      obtain ⟨_, -, before, after⟩ := bad
      exact (roots value before after).2
    · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun value bad => ?_)) zero_le
      obtain ⟨_, -, before, after⟩ := bad
      exact nonzero (roots value before after).1

end Algebra

variable (setup : Setup)

/-- The child weight of a challenge call: its number of children, at least one. -/
def childWeight {setup : Setup} (key : Key setup) : ℝ≥0∞ := (max 1 key.1.length : ℕ)

variable [DecidableEq (Key setup)]

/-- With a lazily sampled challenge oracle, some listed batching transcript escapes with probability
at most `2 · children / 2^192`, where `children` bounds the summed child weights of the challenge
calls along every execution: at most the number of calls times the largest child count. -/
theorem escape_randomOracle_children (A : OracleComp (Spec setup) (List (Transcript setup)))
    (children : ℝ≥0∞)
    (bounded : WorstCaseCostBound (experiment setup A) ⟨childWeight⟩ children) :
    Pr{let result ← (simulateQ randomOracle (experiment setup A)).run' ∅}[
      ∃ transcript ∈ result.1, BatchEscape setup result.2 transcript] ≤ 2 * children / 2 ^ 192 := by
  have card : (Fintype.card E : ℝ≥0∞) = 2 ^ 192 := by
    rw [show Fintype.card E = 2 ^ 192 from BF64.card_ext3]
    norm_num
  have charge (key : Key setup) : density setup key ≤ (2 / 2 ^ 192) * childWeight key := by
    refine (density_le key).trans (le_of_eq ?_)
    rw [card, childWeight, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, Nat.cast_mul]
    push_cast
    ring
  have scaled := Compiled.worstCaseCostBound_scale _ _ _ (fun key => by simp [childWeight]) _ charge _ bounded
  refine (escape_randomOracle_le_weighted setup A _ scaled).trans (le_of_eq ?_)
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

end LeanVmSecurity.Recursion.Batch
