/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.Scalar
public import LeanVmSecurity.Protocol.Model

/-! Sparse expression compilation for fingerprints and quadratic table forms. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization

/-- Scalar addition refines extension-field addition. -/
@[simp] theorem add_toField (a b : Scalar) : (add a b).toField = a.toField + b.toField :=
  BF64.WordExt3.toField_add a b

/-- Scalar multiplication refines extension-field multiplication. -/
@[simp] theorem mul_toField (a b : Scalar) : (mul a b).toField = a.toField * b.toField :=
  BF64.WordExt3.toField_mul a b

/-- A coefficient and the logical columns in one monomial. -/
abbrev Term := Scalar × List Nat

/-- Sparse monomial lists retain the source expression's coefficient order. -/
abbrev Form := List Term

/-- Evaluate a monomial in word scalars. -/
def monomial (v : Nat → Scalar) : List Nat → Scalar
  | [] => one
  | c :: cs => mul (v c) (monomial v cs)

/-- Evaluate a sparse form. -/
def eval (terms : Form) (v : Nat → Scalar) : Scalar :=
  match terms with
  | [] => zero
  | (coefficient, columns) :: rest =>
      add (mul coefficient (monomial v columns)) (eval rest v)

/-- Scale all terms of a sparse form by the same extension coefficient. -/
def scale (weight : Scalar) (terms : Form) : Form :=
  terms.map fun (coefficient, columns) => (mul weight coefficient, columns)

/-- Distribute a product without changing column identities. -/
def multiply (a b : Form) : Form :=
  a.flatMap fun (x, xs) => b.map fun (y, ys) => (mul x y, xs ++ ys)

/-- Compile the actual Clean AIR syntax to sparse monomials. -/
def compile : Expression K → Form
  | .var x => [(one, [x.index])]
  | .const k => [(BF64.WordExt3.ofField (ofK k), [])]
  | .add a b => compile a ++ compile b
  | .mul a b => multiply (compile a) (compile b)

/-- Monomial evaluation commutes with concatenation. -/
theorem monomial_append (v : Nat → Scalar) (a b : List Nat) :
    (monomial v (a ++ b)).toField = (monomial v a).toField * (monomial v b).toField := by
  induction a with
  | nil => simp only [monomial, List.nil_append, one_toField, one_mul]
  | cons c cs ih =>
    simp only [List.cons_append, monomial, mul_toField, ih, mul_assoc]

/-- Sparse concatenation is addition in the specification field. -/
theorem eval_append (a b : Form) (v : Nat → Scalar) :
    (eval (a ++ b) v).toField = (eval a v).toField + (eval b v).toField := by
  induction a with
  | nil => simp only [List.nil_append, eval, zero_toField, zero_add]
  | cons t ts ih =>
    rcases t with ⟨c, cs⟩
    simp only [List.cons_append, eval, add_toField, ih, add_assoc]

/-- Scaling a form is scalar multiplication of its value. -/
theorem eval_scale (weight : Scalar) (terms : Form) (v : Nat → Scalar) :
    (eval (scale weight terms) v).toField = weight.toField * (eval terms v).toField := by
  induction terms with
  | nil => simp only [scale, List.map_nil, eval, zero_toField, mul_zero]
  | cons t ts ih =>
    rcases t with ⟨c, cs⟩
    unfold scale at ih
    simp only [scale, List.map_cons, eval, add_toField, mul_toField, ih, mul_add, mul_assoc]

/-- Multiplying by one term preserves the exact polynomial value. -/
theorem eval_term_product (x : Scalar) (xs : List Nat) (b : Form) (v : Nat → Scalar) :
    (eval (b.map fun (y, ys) => (mul x y, xs ++ ys)) v).toField =
      x.toField * (monomial v xs).toField * (eval b v).toField := by
  induction b with
  | nil => simp only [List.map_nil, eval, zero_toField, mul_zero]
  | cons t ts ih =>
    rcases t with ⟨y, ys⟩
    simp only [List.map_cons, eval, add_toField, mul_toField, monomial_append, ih]
    ring

/-- Distribution of sparse forms agrees with specification multiplication. -/
theorem eval_multiply (a b : Form) (v : Nat → Scalar) :
    (eval (multiply a b) v).toField = (eval a v).toField * (eval b v).toField := by
  induction a with
  | nil => simp only [multiply, List.flatMap_nil, eval, zero_toField, zero_mul]
  | cons t ts ih =>
    rcases t with ⟨x, xs⟩
    unfold multiply at ih
    simp only [multiply, List.flatMap_cons, eval_append, eval_term_product, ih, eval, add_toField, mul_toField, add_mul]

/-- Compiled forms evaluate to the protocol's original row expression. -/
theorem compile_refines (t : Fin 6) (e : Expression K) (v : Nat → Scalar) :
    (eval (compile e) v).toField = rowEval t (fun c => (v c).toField) e := by
  induction e with
  | var x =>
    simp only [compile, eval, monomial, mul_toField, add_toField, one_toField, zero_toField, one_mul, mul_one, add_zero, rowEval]
  | const k =>
    simp only [compile, eval, monomial, mul_toField, add_toField, one_toField, zero_toField, BF64.WordExt3.toField_ofField,
      mul_one, add_zero, rowEval]
  | add a b ha hb => simp only [compile, eval_append, ha, hb, rowEval]
  | mul a b ha hb => simp only [compile, eval_multiply, ha, hb, rowEval]

/-- A row-local source form in the exact fingerprint convention. -/
def sourceForm (weights : Array Scalar) (beta : Scalar) : Source → Form
  | .table _ f =>
    [(beta, []), (BF64.WordExt3.mulScalar weights[0]! (.ofField (channelSep f.channel)), [])] ++
      ((List.finRange 15).flatMap fun i =>
        scale weights[i.val + 1]! (compile (f.msg.toList.getD i.val (.const 0))))
  | .count _ c => [(one, [c])]
  | _ => []

/-- A base-field row monomial, retaining base arithmetic until its final mixed product. -/
@[specialize] def baseMonomial (v : Nat → BF64.Word) : List Nat → BF64.Word
  | [] => ⟨1⟩
  | [c] => v c
  | c :: cs => BF64.Word.mulMasked (v c) (baseMonomial v cs)

/-- Boolean selector factors short-circuit a base-row monomial before general word multiplication. -/
@[specialize] def baseMonomialFast (v : Nat → BF64.Word) : List Nat → BF64.Word
  | [] => ⟨1⟩
  | [c] => v c
  | c :: cs =>
    let a := v c
    if a.val = 0 then ⟨0⟩
    else
      let b := baseMonomialFast v cs
      if a.val = 1 then b
      else if b.val = 0 then ⟨0⟩
      else if b.val = 1 then a
      else BF64.Word.mulMasked a b

/-- Selector dispatch preserves the complete base monomial. -/
theorem baseMonomialFast_eq (v : Nat → BF64.Word) (columns : List Nat) :
    baseMonomialFast v columns = baseMonomial v columns := by
  induction columns with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      simp only [baseMonomialFast, ih, baseMonomial]
      split_ifs with ha ha hb hb
      all_goals
        apply BF64.Word.toField_injective
        rw [BF64.Word.toField_mulMasked]
      · have h : v c = ⟨0⟩ := by simpa only using congrArg BF64.Word.mk ha
        rw [h]
        exact (zero_mul _).symm
      · have h : v c = ⟨1⟩ := by simpa only using congrArg BF64.Word.mk ha
        rw [h]
        exact (one_mul _).symm
      · have h : baseMonomial v (d :: ds) = ⟨0⟩ := by
          simpa only using congrArg BF64.Word.mk hb
        rw [h]
        exact (mul_zero _).symm
      · have h : baseMonomial v (d :: ds) = ⟨1⟩ := by
          simpa only using congrArg BF64.Word.mk hb
        rw [h]
        exact (mul_one _).symm

/-- Native base-row monomials use the certified Boolean-selector dispatch. -/
@[csimp] theorem baseMonomial_code : @baseMonomial = @baseMonomialFast := by
  funext v columns
  exact (baseMonomialFast_eq v columns).symm

/-- Evaluate a form directly on a base-field row. -/
def evalBase (terms : Form) (v : Nat → BF64.Word) : Scalar :=
  match terms with
  | [] => zero
  | (weight, columns) :: rest =>
    add (if columns.isEmpty then weight else BF64.WordExt3.mulScalar weight (baseMonomial v columns))
      (evalBase rest v)

/-- Mixed word multiplication agrees with multiplication by the base-field embedding. -/
theorem mixed_toField (a : Scalar) (b : BF64.Word) :
    (BF64.WordExt3.mulScalar a b).toField = a.toField * (base b).toField := by
  rw [BF64.WordExt3.toField_mulScalar, Algebra.smul_def, mul_comm]
  rfl

/-- A base monomial agrees with the same monomial in the extension-field row. -/
theorem baseMonomial_refines (v : Nat → BF64.Word) (columns : List Nat) :
    (base (baseMonomial v columns)).toField = (monomial (fun c => base (v c)) columns).toField := by
  induction columns with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp only [baseMonomial, monomial, mul_toField, one_toField, mul_one]
    | cons d ds =>
      simp only [baseMonomial, base_toField, BF64.Word.toField_mulMasked, ofK_mul,
        monomial, mul_toField, base_toField] at ih ⊢
      rw [ih]

/-- The native base-row evaluator is exactly the protocol expression evaluator after compilation. -/
theorem evalBase_refines (terms : Form) (v : Nat → BF64.Word) :
    (evalBase terms v).toField = (eval terms (fun c => base (v c))).toField := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨weight, columns⟩
    cases columns with
    | nil => simp only [evalBase, List.isEmpty_nil, ↓reduceIte, eval, monomial,
        add_toField, mul_toField, one_toField, mul_one, ih]
    | cons c cs => simp only [evalBase, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        eval, add_toField, mul_toField, mixed_toField, baseMonomial_refines, ih]

end LeanVmSecurity.Prover.Bus
