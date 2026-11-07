/-
Copyright (c) 2026 zkSecurity.
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregor Mitscha-Baude
-/
module

public import LeanVmSecurity.Pcs.Verifier
public import ArkLib.ProofSystem.Whir.Algebra

/-! Multilinear weight evaluators carry their specification without materializing its table. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000

@[expose] public section
namespace LeanVmSecurity.Pcs
open LeanVmSecurity.Field

/-- Multiply a list with the certified six-product word kernel. -/
def productNative (values : List E) : E := values.foldr sparseMul 1

/-- Word accumulation is exactly the field's list product. -/
theorem productNative_eq (values : List E) : productNative values = values.prod := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [productNative, List.foldr_cons, sparseMul_eq, List.prod_cons] at *
    rw [ih]

/-- Binary exponentiation through the certified extension-word carrier. -/
def powerNative (a : E) (n : Nat) : E :=
  BF64.WordExt3.toField (BF64.WordExt3.powWord (BF64.WordExt3.ofField a) n)

/-- Word powers agree with the specification at every natural exponent. -/
theorem powerNative_eq (a : E) (n : Nat) : powerNative a n = a ^ n := by
  rw [powerNative, BF64.WordExt3.toField_powWord, BF64.WordExt3.toField_ofField]

/-- A table and a certified evaluator of its multilinear extension. -/
structure EvaluatedWeight (n : Nat) where
  /-- Boolean values used by the protocol specification. -/
  table : Whir.Table E n
  /-- Evaluation at an arbitrary extension-field point. -/
  evaluate : (Fin n → E) → E
  /-- Evaluation agrees with the protocol's exact equality-kernel sum. -/
  evaluate_eq : ∀ point, evaluate point = Whir.mle table point

/-- A protocol claim with a certified weight evaluator. -/
structure EvaluatedClaim (n : Nat) where
  /-- Weight and its multilinear evaluator. -/
  weight : EvaluatedWeight n
  /-- Transmitted value of the weighted opening. -/
  value : E

/-- Forget the evaluator, retaining the exact WHIR claim. -/
def EvaluatedClaim.claim {n : Nat} (c : EvaluatedClaim n) : Whir.Claim E n :=
  ⟨c.weight.table, c.value⟩

/-- Dimension transport commutes with erasing an evaluator. -/
theorem EvaluatedClaim.cast_claim {n m : Nat} (h : n = m) (claim : EvaluatedClaim n) :
    (h ▸ claim).claim = h ▸ claim.claim := by
  cases h
  rfl

/-- Erasing a transported family commutes with applying it to an input. -/
theorem EvaluatedClaim.cast_apply_claim {A : Type} {n m : Nat} (h : n = m)
    (claims : A → EvaluatedClaim n) (a : A) :
    ((h ▸ claims) a).claim = (h ▸ (fun x => (claims x).claim)) a := by
  cases h
  rfl

/-- Multilinear evaluation of a factored tensor is a product of scalar evaluations. -/
theorem mle_factors {n : Nat} (factors : Fin n → E × E) (point : Fin n → E) :
    Whir.mle (fun u => ∏ i, if u i then (factors i).2 else (factors i).1) point =
      ∏ i, ((1 - point i) * (factors i).1 + point i * (factors i).2) := by
  have expansion := Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (if b then point i else 1 - point i) *
      (if b then (factors i).2 else (factors i).1))
  simpa only [Whir.mle, Whir.eqWeight, ← Finset.prod_mul_distrib,
    Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, add_comm] using expansion.symm

/-- Build a tensor evaluator whose cost is linear in the number of coordinates. -/
def EvaluatedWeight.factors {n : Nat} (factors : Fin n → E × E) : EvaluatedWeight n where
  table u := ∏ i, if u i then (factors i).2 else (factors i).1
  evaluate point := productNative (List.ofFn fun i =>
    sparseAdd (sparseMul (1 - point i) (factors i).1) (sparseMul (point i) (factors i).2))
  evaluate_eq point := by
    simp only [productNative_eq, Fin.prod_ofFn, sparseAdd_eq, sparseMul_eq]
    exact (mle_factors factors point).symm

/-- An equality kernel retains just its two scalar factors per coordinate. -/
def EvaluatedWeight.eq {n : Nat} (point : Fin n → E) : EvaluatedWeight n :=
  .factors (fun i => (1 - point i, point i))

/-- The factored equality evaluator specifies the exact WHIR equality table. -/
@[simp] theorem EvaluatedWeight.eq_table {n : Nat} (point : Fin n → E) :
    (EvaluatedWeight.eq point).table = Whir.eqWeight point := rfl

/-- Multilinear evaluation commutes with finite scalar combinations. -/
theorem mle_combination {R : Type} [CommRing R] {n : Nat}
    (terms : List (R × Whir.Table R n)) (point : Fin n → R) :
    Whir.mle (fun u => (terms.map fun t => t.1 * t.2 u).sum) point =
      (terms.map fun t => t.1 * Whir.mle t.2 point).sum := by
  induction terms with
  | nil => simp only [List.map_nil, List.sum_nil, Whir.mle, mul_zero, Finset.sum_const_zero]
  | cons term terms ih =>
    simp only [List.map_cons, List.sum_cons, Whir.mle, mul_add, Finset.sum_add_distrib] at *
    rw [← ih, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    ac_rfl

/-- Multilinear evaluation of a restriction concatenates the two evaluation points. -/
theorem mle_restriction {R : Type} [CommRing R] {count tail : Nat}
    (table : Whir.Table R (count + tail)) (front : Fin count → R) (point : Fin tail → R) :
    Whir.mle (Whir.restrict table front) point = Whir.mle table (Fin.addCases front point) := by
  unfold Whir.mle Whir.restrict
  rw [Whir.sum_cube_add (n := count) (m := tail)]
  simp only [Whir.eqWeight_add, Fin.addCases_left, Fin.addCases_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ac_rfl

/-- A linear combination evaluates its terms without forming any dense image. -/
def EvaluatedWeight.combine {n : Nat} (terms : List (E × EvaluatedWeight n)) :
    EvaluatedWeight n where
  table u := (terms.map fun term => term.1 * term.2.table u).sum
  evaluate point := sparseSum (terms.map fun term => sparseMul term.1 (term.2.evaluate point))
  evaluate_eq point := by
    have law := mle_combination (terms.map fun t => (t.1, t.2.table)) point
    simpa only [sparseSum_eq, sparseMul_eq, List.map_map, Function.comp_def,
      EvaluatedWeight.evaluate_eq] using law.symm

/-- A weight restriction extends the evaluation point instead of allocating a folded table. -/
def EvaluatedWeight.restrict {count tail : Nat} (weight : EvaluatedWeight (count + tail))
    (front : Fin count → E) : EvaluatedWeight tail where
  table := Whir.restrict (count := count) (tail := tail) weight.table front
  evaluate point := weight.evaluate (Fin.addCases front point)
  evaluate_eq point := by
    change weight.evaluate (Fin.addCases front point) =
      Whir.mle (Whir.restrict (count := count) (tail := tail) weight.table front) point
    rw [weight.evaluate_eq]
    exact (mle_restriction (count := count) (tail := tail) weight.table front point).symm

/-- Batch opening values and evaluators in the protocol's exact power order. -/
def batchEvaluated {n : Nat} (claims : List (EvaluatedClaim n)) (r : E) : EvaluatedClaim n :=
  let terms := claims.zipIdx.map fun (claim, index) => (powerNative r index, claim)
  ⟨.combine (terms.map fun term => (term.1, term.2.weight)),
    sparseSum (terms.map fun term => sparseMul term.1 term.2.value)⟩

/-- Factored batching retains the exact protocol weight and value. -/
theorem batchEvaluated_claim {n : Nat} (claims : List (EvaluatedClaim n)) (r : E) :
    (batchEvaluated claims r).claim = Whir.batch (claims.map EvaluatedClaim.claim) r := by
  simp only [batchEvaluated, EvaluatedClaim.claim, EvaluatedWeight.combine, sparseSum_eq,
    sparseMul_eq, powerNative_eq, Whir.batch, List.map_map, Function.comp_def, List.zipIdx_map, Prod.map, EvaluatedClaim.claim, id_eq]

end LeanVmSecurity.Pcs

namespace LeanVmSecurity.Pcs
open LeanVmSecurity.Field

/-- An additive encoder with certified multilinear evaluations of its query weights. -/
structure EvaluatedEncoding (n : Nat) where
  /-- The exact protocol encoder and domain. -/
  encoding : Whir.Encoding K n
  /-- Factored query weights on the extension field. -/
  query : encoding.Columns → EvaluatedWeight n
  /-- Each query evaluator represents the scalar-extended protocol weight. -/
  query_table : ∀ x, (query x).table = fun u => ofK (encoding.weight x u)

/-- Shared recurrence constants and denominator inverse for one normalized basis factor. -/
def normalizedFactorPlan (i : Fin 64) : Array K × K :=
  let constants := AdditiveNTT.subspacePolynomialConstantsArray (β := basis) (ℓ := 0) (R_rate := 0) i
  (constants, (AdditiveNTT.evalWAtCachedConstants constants (basis i))⁻¹)

/-- Evaluate a prepared normalized factor with the certified base-word product. -/
def evaluateFactorPlan (plan : Array K × K) (x : K) : K :=
  mulNative (AdditiveNTT.evalWAtCachedConstants plan.1 x) plan.2

/-- Preparing constants and the denominator inverse preserves the exact normalized value. -/
theorem evaluateFactorPlan_eq (i : Fin 64) (x : K) :
    evaluateFactorPlan (normalizedFactorPlan i) x = normalizedValueFast i x := by
  simp only [evaluateFactorPlan, normalizedFactorPlan, normalizedValueFast, mulNative_eq,
    div_eq_mul_inv]

/-- Normalized-novel query weights share their plans and retain only tensor factors per query. -/
def evaluatedEncoding (vars rate : Nat) (h : vars + rate ≤ 64) : EvaluatedEncoding vars :=
  let plans := Vector.ofFn fun i : Fin vars => normalizedFactorPlan ⟨i.val, by omega⟩
  { encoding := encoding vars rate h
    query := fun x =>
      let point := domain h x
      let factors := Vector.ofFn fun i : Fin vars => (1, ofK (evaluateFactorPlan plans[i] point))
      .factors (fun i => factors[i])
    query_table := fun x => by
      funext u
      simp only [plans, EvaluatedWeight.factors, Fin.getElem_fin, Vector.getElem_ofFn]
      change (∏ i, if u i then ofK (evaluateFactorPlan
        (normalizedFactorPlan ⟨i.val, by omega⟩) (domain h x)) else 1) =
        (algebraMap K E) (∏ i : Fin vars, if u i then
          Whir.normalizedSubspaceValue basis ⟨i.val, by omega⟩ (domain h x) else 1)
      rw [map_prod]
      simp only [evaluateFactorPlan_eq, normalizedValueFast_eq]
      apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> rfl }

/-- A production folding ladder retaining the query-weight evaluators at every level. -/
inductive EvaluatedSchedule : Nat → Type
  /-- The final encoded level folds into the transmitted plaintext table. -/
  | last (lanes tail : Nat) (encoding : EvaluatedEncoding tail) (queries : Nat) :
      EvaluatedSchedule (lanes + tail)
  /-- A boundary introduces the next encoded word, its OOD answer and sampled queries. -/
  | more {tail : Nat} (lanes : Nat) (encoding : EvaluatedEncoding tail) (queries : Nat)
      (rest : EvaluatedSchedule tail) : EvaluatedSchedule (lanes + tail)

/-- Erase evaluators without changing any protocol shape or query count. -/
def EvaluatedSchedule.schedule : {n : Nat} → (schedule : EvaluatedSchedule n) → Whir.Schedule K n
  | _, .last lanes tail enc queries => .last lanes tail enc.encoding queries
  | _, .more lanes enc queries rest => .more lanes enc.encoding queries (EvaluatedSchedule.schedule rest)
termination_by structural _ schedule => schedule

/-- Fold authenticated columns against one shared prefix equality tensor. -/
@[macro_inline] def foldWordEvaluated {lanes columns : Nat} (word : Whir.Word E lanes columns)
    (point : Fin lanes → E) : Fin columns → E :=
  let weights := cachedEqWeight point
  fun column => innerProduct weights (word column)

/-- Shared prefix weights retain the exact sampled-column fold. -/
theorem foldWordEvaluated_eq {lanes columns : Nat} (word : Whir.Word E lanes columns)
    (point : Fin lanes → E) : foldWordEvaluated word point = Whir.foldWord word point := by
  funext column
  simp only [foldWordEvaluated, innerProduct_eq, cachedEqWeight_eq, Whir.foldWord, Whir.mle]

/-- Verify WHIR using multilinear evaluators and point concatenation for residuals. -/
def acceptsEvaluated : {n : Nat} → (schedule : EvaluatedSchedule n) →
    Whir.oracleMessage E schedule.schedule → List (EvaluatedClaim n) →
    (Whir.opening E schedule.schedule).tree.ExecutionPath → Bool
  | _, .last lanes tail enc queries, word, claims, path =>
      let batched := batchEvaluated claims path.1
      let round := Whir.readRounds (Whir.transition E (.last lanes tail enc.encoding queries))
        lanes batched.value path.2
      let residual : EvaluatedClaim tail := ⟨batched.weight.restrict round.2.1, round.1⟩
      let finalTable := round.2.2.2.1
      let xs := round.2.2.2.2.1
      let folded := foldWordEvaluated word round.2.1
      let finalClaims := residual :: List.ofFn (fun q : Fin queries =>
        (⟨enc.query (xs q), folded (xs q)⟩ : EvaluatedClaim tail))
      let finalBatch := batchEvaluated finalClaims round.2.2.2.2.2.1
      let closing := Whir.readRounds .done tail finalBatch.value round.2.2.2.2.2.2
      round.2.2.1 && closing.2.2.1 &&
        decide (sparseMul (finalBatch.weight.evaluate closing.2.1)
          (mleCached finalTable closing.2.1) = closing.1)
  | _, .more lanes enc queries rest, word, claims, path =>
      let batched := batchEvaluated claims path.1
      let round := Whir.readRounds (Whir.transition E (.more lanes enc.encoding queries rest.schedule))
        lanes batched.value path.2
      let residual := ⟨batched.weight.restrict round.2.1, round.1⟩
      let after := round.2.2.2
      let folded := foldWordEvaluated word round.2.1
      let claims' := residual :: (⟨.eq after.2.1, after.2.2.1⟩ : EvaluatedClaim _) ::
        List.ofFn (fun q : Fin queries =>
          (⟨enc.query (after.2.2.2.1 q), folded (after.2.2.2.1 q)⟩ : EvaluatedClaim _))
      round.2.2.1 && acceptsEvaluated rest after.1 claims' after.2.2.2.2

/-- Erasing a batch commutes with taking its weight. -/
theorem batchEvaluated_weight {n : Nat} (claims : List (EvaluatedClaim n)) (r : E) :
    (batchEvaluated claims r).weight.table = (Whir.batch (claims.map EvaluatedClaim.claim) r).weight :=
  congrArg Whir.Claim.weight (batchEvaluated_claim claims r)

/-- Erasing a batch commutes with taking its value. -/
theorem batchEvaluated_value {n : Nat} (claims : List (EvaluatedClaim n)) (r : E) :
    (batchEvaluated claims r).value = (Whir.batch (claims.map EvaluatedClaim.claim) r).value :=
  congrArg Whir.Claim.value (batchEvaluated_claim claims r)

/-- Every factored WHIR decision is equal to the original verifier's decision. -/
theorem acceptsEvaluated_eq {n : Nat} (schedule : EvaluatedSchedule n)
    (word : Whir.oracleMessage E schedule.schedule) (claims : List (EvaluatedClaim n))
    (path : (Whir.opening E schedule.schedule).tree.ExecutionPath) :
    acceptsEvaluated schedule word claims path =
      Whir.accepts (algebraMap K E) schedule.schedule word (claims.map EvaluatedClaim.claim) path := by
  induction schedule with
  | last lanes tail enc queries =>
    change acceptsEvaluated (.last lanes tail enc queries) word claims path =
      Whir.accepts (algebraMap K E) (.last lanes tail enc.encoding queries) word
        (claims.map EvaluatedClaim.claim) path
    rw [acceptsEvaluated, Whir.accepts]
    simp only [foldWordEvaluated_eq, batchEvaluated_value, sparseMul_eq, mleCached_eq, EvaluatedWeight.evaluate_eq,
      batchEvaluated_weight, List.map_cons, List.map_ofFn, Function.comp_def,
      EvaluatedClaim.claim, EvaluatedWeight.restrict, enc.query_table]
    rfl
  | more lanes enc queries rest ih =>
    change acceptsEvaluated (.more lanes enc queries rest) word claims path =
      Whir.accepts (algebraMap K E) (.more lanes enc.encoding queries rest.schedule) word
        (claims.map EvaluatedClaim.claim) path
    rw [acceptsEvaluated, ih, Whir.accepts]
    simp only [foldWordEvaluated_eq, batchEvaluated_value, Whir.nextClaims, List.map_cons, List.map_ofFn, Function.comp_def,
      EvaluatedClaim.claim, EvaluatedWeight.restrict, EvaluatedWeight.eq_table,
      batchEvaluated_weight, enc.query_table]
    rfl

end LeanVmSecurity.Pcs
