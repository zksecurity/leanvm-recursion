/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compose.Certificate

/-! WHIR boundary batches and the accumulated terminal weight of all introduced claims. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

@[expose] public section
namespace LeanVmSecurity.Compose
open LeanVmSecurity.Field

/-- Prepending a claim leaves its coefficient one and shifts every later power by one. -/
theorem batch_cons {F : Type} [CommRing F] {n : ℕ} (claim : Whir.Claim F n) (claims : List (Whir.Claim F n)) (lam : F) :
    Whir.batch (claim :: claims) lam =
      ⟨fun u => claim.weight u + lam * (Whir.batch claims lam).weight u,
        claim.value + lam * (Whir.batch claims lam).value⟩ := by
  simp only [Whir.batch, List.zipIdx_cons', List.map_cons, List.map_map,
    Function.comp_def, Prod.map, id_eq, pow_zero, one_mul, List.sum_cons, pow_succ]
  congr 1
  · funext u
    rw [← List.sum_map_mul_left]
    apply congrArg (claim.weight u + ·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro pair _
    ring
  · rw [← List.sum_map_mul_left]
    apply congrArg (claim.value + ·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro pair _
    ring

/-- The query introduction batches the individual sampled column claims in query order. -/
def queryClaims {n queries : ℕ} (enc : Whir.Encoding K n)
    (xs : Fin queries → enc.Columns) (folded : enc.Columns → E) : List (Whir.Claim E n) :=
  List.ofFn fun q => ⟨fun u => (algebraMap K E) (enc.weight (xs q) u), folded (xs q)⟩

/-- The nonlast ideal batch is the residual plus lambda times OOD plus lambda squared times queries. -/
theorem batch_nextClaims {n queries : ℕ} (enc : Whir.Encoding K n)
    (residual : Whir.Claim E n) (z : Fin n → E) (answer : E)
    (xs : Fin queries → enc.Columns) (folded : enc.Columns → E) (lam : E) :
    Whir.batch (Whir.nextClaims enc (algebraMap K E) residual z answer xs folded) lam =
      ⟨fun u => residual.weight u + lam * Whir.eqWeight z u +
          lam ^ 2 * (Whir.batch (queryClaims enc xs folded) lam).weight u,
        residual.value + lam * answer +
          lam ^ 2 * (Whir.batch (queryClaims enc xs folded) lam).value⟩ := by
  rw [Whir.nextClaims, batch_cons, batch_cons]
  dsimp only [queryClaims]
  congr 1
  · funext u
    ring
  · ring

/-- MLE evaluation is linear in the Boolean table. -/
theorem mle_add {n : ℕ} (first second : Whir.Table E n) (point : Fin n → E) :
    Whir.mle (fun u => first u + second u) point =
      Whir.mle first point + Whir.mle second point := by
  simp only [Whir.mle, mul_add, Finset.sum_add_distrib]

/-- A scalar factor passes through MLE evaluation. -/
theorem mle_scale {n : ℕ} (scalar : E) (table : Whir.Table E n) (point : Fin n → E) :
    Whir.mle (fun u => scalar * table u) point = scalar * Whir.mle table point := by
  simp only [Whir.mle, ← Finset.mul_sum, mul_left_comm]

/-- Restricting a prefix evaluates the same MLE at the concatenated point. -/
theorem mle_restrict {folds tail : ℕ} (table : Whir.Table E (folds + tail))
    (first : Fin folds → E) (rest : Fin tail → E) :
    Whir.mle (Whir.restrict table first) rest = Whir.mle table (Fin.append first rest) := by
  unfold Whir.mle Whir.restrict
  rw [Whir.sum_cube_add]
  simp only [Whir.eqWeight_add, Fin.append_left, Fin.append_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- A sequence of folds and additive introductions, ending at the plaintext closing point. -/
inductive WeightEvolution : ℕ → Type
  /-- Evaluate the final weight at the closing challenges. -/
  | close {n : ℕ} (point : Fin n → E) : WeightEvolution n
  /-- Restrict existing weights and add this boundary's scaled OOD/query weights. -/
  | glue {folds tail : ℕ} (point : Fin folds → E) (extra : Whir.Table E tail)
      (next : WeightEvolution tail) : WeightEvolution (folds + tail)

/-- All fold and closing coordinates, in sumcheck order. -/
def WeightEvolution.point : {n : ℕ} → WeightEvolution n → (Fin n → E)
  | _, .close point => point
  | _, .glue point _ next => Fin.append point next.point

/-- The nested ideal weight, restricting every accumulated claim before each new introduction. -/
def WeightEvolution.evaluate : {n : ℕ} → WeightEvolution n → Whir.Table E n → E
  | _, .close point, weight => Whir.mle weight point
  | _, .glue point extra next, weight =>
      next.evaluate (fun u => Whir.restrict weight point u + extra u)

/-- Production's sum of glued weights, each evaluated only on the suffix after its introduction. -/
def WeightEvolution.introduced : {n : ℕ} → WeightEvolution n → E
  | _, .close _ => 0
  | _, .glue _ extra next => Whir.mle extra next.point + next.introduced

/-- Every accumulated ideal weight is the initial weight at the full point plus production's suffix-local glues. -/
theorem WeightEvolution.accumulated {n : ℕ} (trace : WeightEvolution n) (weight : Whir.Table E n) :
    trace.evaluate weight = Whir.mle weight trace.point + trace.introduced := by
  induction trace with
  | close => exact (add_zero _).symm
  | glue point extra next ih =>
      rw [WeightEvolution.evaluate, ih, mle_add, mle_restrict]
      exact add_assoc _ _ _

/-- The nonlast boundary's exact extra weight in the production glued list. -/
def boundaryWeight {n queries : ℕ} (enc : Whir.Encoding K n)
    (z : Fin n → E) (xs : Fin queries → enc.Columns) (lam : E) : Whir.Table E n :=
  fun u => lam * Whir.eqWeight z u +
    lam ^ 2 * (Whir.batch (queryClaims enc xs (fun _ => 0)) lam).weight u

/-- Query weights depend on positions and lambda, independently of the claimed oracle answers. -/
theorem queryClaims_weight {n queries : ℕ} (enc : Whir.Encoding K n)
    (xs : Fin queries → enc.Columns) (first second : enc.Columns → E) (lam : E) :
    (Whir.batch (queryClaims enc xs first) lam).weight =
      (Whir.batch (queryClaims enc xs second) lam).weight := by
  funext u
  simp only [Whir.batch, queryClaims, Whir.zipIdx_eq_ofFn, List.length_ofFn,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, Fin.getElem_fin, List.getElem_ofFn]
  rfl

/-- The ideal nonlast batch adds precisely the scaled introductions to the restricted old weight. -/
theorem boundaryWeight_agrees {n queries : ℕ} (enc : Whir.Encoding K n)
    (residual : Whir.Claim E n) (z : Fin n → E) (answer : E)
    (xs : Fin queries → enc.Columns) (folded : enc.Columns → E) (lam : E) :
    (Whir.batch (Whir.nextClaims enc (algebraMap K E) residual z answer xs folded) lam).weight =
      fun u => residual.weight u + boundaryWeight enc z xs lam u := by
  rw [batch_nextClaims, queryClaims_weight enc xs folded (fun _ => 0)]
  funext u
  exact add_assoc _ _ _

end LeanVmSecurity.Compose
