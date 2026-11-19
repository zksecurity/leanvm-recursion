/-
  Recursion.Count.Rel.Poly

  Counted polynomial evaluation computes CompPoly's, within its price.
-/

module

public import RecursionStatement.Count.Rel.Poly
public import Recursion.Count.Ops

/-!
# Polynomial evaluation: values and steps

`eval₂C` computes `CMvPolynomial.eval₂` within `polyPrice` (`eval₂C_val`, `eval₂C_steps_le`);
`evalMleValuesC` computes `evalMleValues` within `mlePrice` (`evalMleValuesC_val`,
`evalMleValuesC_steps_le`); `eval₂MleC` computes `eval₂Mle`.
-/

namespace Recursion.Steps

open CPoly CompPoly CompPoly.CMlPolynomialEval Recursion.Counted

@[expose] public section

variable {n : ℕ}

theorem foldl_steps_le_sum {α β : Type} (f : β → α → Counted β) (B : α → ℕ)
    (hB : ∀ b a, (f b a).steps ≤ B a) :
    ∀ (b : β) (l : List α), (Counted.foldl f b l).steps ≤ (l.map fun a ↦ B a + 1).sum + 1
  | b, [] => by simp [Counted.foldl]
  | b, a :: l => by
    have := foldl_steps_le_sum f B hB (f b a).val l
    have := hB b a
    simp only [Counted.foldl, bind_steps, tick_steps, List.map_cons, List.sum_cons]
    omega

theorem evalMonomialC_val {R : Type} [CommSemiring R] (vs : Fin n → R) (m : CMvMonomial n) :
    (evalMonomialC vs m).val = MonoR.evalMonomial vs m := by
  simp only [evalMonomialC, prodFin_val, bind_val, step_val, pow_val]
  rfl

theorem evalMonomialC_steps_le {R : Type} [CommSemiring R] (vs : Fin n → R) (m : CMvMonomial n) :
    (evalMonomialC vs m).steps ≤ monoPrice m := by
  show ∑ i, ((step (vs i) >>= fun a ↦ Counted.pow a (m.get i)).steps + 1) + 1 ≤ _
  unfold monoPrice
  have : ∀ i : Fin n, (step (vs i) >>= fun a ↦ Counted.pow a (m.get i)).steps + 1 ≤
      powPrice (m.get i) + 2 := fun i ↦ by
    simp only [bind_steps, step_steps, step_val]
    have := pow_steps_le (vs i) (m.get i)
    omega
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ this i
  omega

theorem eval₂C_val {R S : Type} [Semiring R] [CommSemiring S] (f : R →+* S) (vs : Fin n → S)
    (p : CMvPolynomial n R) : (eval₂C f vs p).val = CMvPolynomial.eval₂ f vs p := by
  simp only [eval₂C, foldl_val, bind_val, priced_val, evalMonomialC_val, CMvPolynomial.eval₂]
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]

theorem eval₂C_steps_le {R S : Type} [Semiring R] [CommSemiring S] (f : R →+* S) (vs : Fin n → S)
    (p : CMvPolynomial n R) : (eval₂C f vs p).steps ≤ polyPrice p := by
  refine (foldl_steps_le_sum _ (fun t ↦ monoPrice t.1 + 3) (fun s t ↦ ?_) 0 p.1.toList).trans ?_
  · simp only [bind_steps, priced_steps]
    have := evalMonomialC_steps_le vs t.1
    omega
  · unfold polyPrice
    simp only [Nat.add_assoc, le_refl]

theorem evalMleStepC_val {R : Type} [CommRing R] (values : Vector R (2 ^ (n + 1))) (x0 : R) :
    (evalMleStepC values x0).val = evalMleStep values x0 := rfl

theorem evalMleValuesC_val {R : Type} [CommRing R] :
    ∀ {n : ℕ} (values : Vector R (2 ^ n)) (x : Vector R n),
      (evalMleValuesC values x).val = evalMleValues values x
  | 0, _, _ => rfl
  | n + 1, values, x => by
    simp only [evalMleValuesC, bind_val, evalMleValuesC_val, evalMleStepC_val]
    rfl

theorem evalMleValuesC_steps_le {R : Type} [CommRing R] :
    ∀ {n : ℕ} (values : Vector R (2 ^ n)) (x : Vector R n),
      (evalMleValuesC values x).steps ≤ mlePrice n
  | 0, _, _ => by simp [evalMleValuesC, mlePrice]
  | n + 1, values, x => by
    have ih := evalMleValuesC_steps_le (evalMleStepC values x.head).val x.tail
    have hs : (evalMleStepC values x.head).steps ≤ 2 ^ n * (6 + 1) + 1 :=
      ofFn_steps_le fun _ ↦ le_refl _
    simp only [evalMleValuesC, bind_steps]
    unfold mlePrice at *
    rw [Nat.pow_succ]
    omega

theorem eval₂MleC_val {R S : Type} [CommRing R] [CommRing S] (p : CMlPolynomialEval R n)
    (f : R →+* S) (x : Vector S n) : (eval₂MleC p f x).val = eval₂Mle p f x := by
  simp only [eval₂MleC, bind_val, evalMleValuesC_val, ofFn_val, step_val, eval₂Mle, evalMle]
  congr 1
  apply Vector.ext
  intro i hi
  simp [CMlPolynomialEval.map, Vector.get]

theorem eval₂MleC_steps_le {R S : Type} [CommRing R] [CommRing S] (p : CMlPolynomialEval R n)
    (f : R →+* S) (x : Vector S n) : (eval₂MleC p f x).steps ≤ 2 * 2 ^ n + 1 + mlePrice n := by
  have h1 : (ofFn (2 ^ n) fun i ↦ step (f (p.get i))).steps ≤ 2 ^ n * (1 + 1) + 1 :=
    ofFn_steps_le fun _ ↦ le_refl _
  have := evalMleValuesC_steps_le (ofFn (2 ^ n) fun i ↦ step (f (p.get i))).val x
  simp only [eval₂MleC, bind_steps]
  omega

end
end Recursion.Steps
