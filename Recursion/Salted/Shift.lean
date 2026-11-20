/-
  Recursion.Salted.Shift

  A program shifted into a larger one runs as it does alone, its closures' indices shifted.
-/

module

public import RecursionStatement.Salted.Statement
public import LeanVM.Cost.Spec

/-!
# Shifted programs

Let `Q` hold the program `P` shifted by `k` (`Holds k P Q`: `Q`'s function `f + k` is `P`'s
function `f` shifted). Then a run of `P` is a run of `Q`, at the same price, on the shifted
environment, with the shifted value (`runsBody_shift`). The primitive operations commute with the
shift (`apply_shift`): none reads a closure's index.
-/

namespace Recursion.Salted

open LeanVM LeanVM.Cost

@[expose] public section

/-! ## Shifted values -/

theorem shiftList_eq_map (k : ℕ) :
    ∀ l : List MachineValue, MachineValue.shiftList k l = l.map (MachineValue.shift k)
  | [] => rfl
  | v :: vs => by simp only [MachineValue.shiftList, shiftList_eq_map k vs, List.map_cons]

theorem termShiftList_eq_map (k : ℕ) : ∀ l : List Term, Term.shiftList k l = l.map (Term.shift k)
  | [] => rfl
  | t :: ts => by simp only [Term.shiftList, termShiftList_eq_map k ts, List.map_cons]

theorem shift_nat (k n : ℕ) : MachineValue.shift k (.nat n) = .nat n := rfl

theorem shift_constructor (k tag : ℕ) (fs : List MachineValue) :
    MachineValue.shift k (.constructor tag fs) = .constructor tag (fs.map (MachineValue.shift k)) := by
  rw [MachineValue.shift, shiftList_eq_map]

theorem shift_array (k : ℕ) (xs : Array MachineValue) :
    MachineValue.shift k (.array xs) = .array (xs.map (MachineValue.shift k)) := by
  rw [MachineValue.shift, shiftList_eq_map]
  congr 1
  exact Array.ext' (by simp)

theorem shift_closure (k f : ℕ) (us : List MachineValue) :
    MachineValue.shift k (.closure f us) = .closure (f + k) (us.map (MachineValue.shift k)) := by
  rw [MachineValue.shift, shiftList_eq_map]

theorem shift_ofBool (k : ℕ) (b : Bool) :
    MachineValue.shift k (MachineValue.ofBool b) = MachineValue.ofBool b := by
  cases b <;> rfl

theorem shift_ofList (k : ℕ) :
    ∀ l : List MachineValue, MachineValue.shift k (MachineValue.ofList l) =
      MachineValue.ofList (l.map (MachineValue.shift k))
  | [] => rfl
  | v :: vs => by
    simp only [MachineValue.ofList, shift_constructor, List.map_cons, List.map_nil,
      shift_ofList k vs]

theorem toList?_shift (k : ℕ) :
    ∀ v : MachineValue, (MachineValue.shift k v).toList? =
      v.toList?.map (List.map (MachineValue.shift k))
  | .nat _ => rfl
  | .array _ => by rw [shift_array]; rfl
  | .closure _ _ => by rw [shift_closure]; rfl
  | .constructor 0 [] => rfl
  | .constructor 0 (_ :: _) => by rw [shift_constructor]; rfl
  | .constructor 1 [] => by rw [shift_constructor]; rfl
  | .constructor 1 [_] => by rw [shift_constructor]; rfl
  | .constructor 1 [x, xs] => by
    rw [shift_constructor]
    simp only [List.map_cons, List.map_nil, MachineValue.toList?, toList?_shift k xs,
      Option.map_map]
    rfl
  | .constructor 1 (_ :: _ :: _ :: _) => by rw [shift_constructor]; rfl
  | .constructor (_ + 2) _ => by rw [shift_constructor]; rfl

theorem getD_map {α β : Type} (f : α → β) (xs : Array α) (i : ℕ) (d : α) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Option.getD_map]

/-- The case split of a primitive operation's arguments, for `apply_shift`. -/
macro "shift_apply_cases" vs:ident : tactic => `(tactic|
  (rcases $vs:ident with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;>
    (try cases a) <;> (try cases b) <;> (try cases c) <;>
    simp [PrimitiveOperation.apply, shift_nat, shift_array, shift_constructor, shift_closure,
      shift_ofBool, shift_ofList, linearlyPricedResult, quadraticallyPricedResult, toList?_shift,
      getD_map, Function.comp_def]))

theorem apply_shift_bitwiseAnd (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.bitwiseAnd.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.bitwiseAnd.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_bitwiseOr (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.bitwiseOr.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.bitwiseOr.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_bitwiseXor (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.bitwiseXor.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.bitwiseXor.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_shiftLeft (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.shiftLeft.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.shiftLeft.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_shiftRight (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.shiftRight.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.shiftRight.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_add (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.add.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.add.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_truncatedSubtract (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.truncatedSubtract.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.truncatedSubtract.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_equal (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.equal.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.equal.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_lessThan (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.lessThan.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.lessThan.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_multiply (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.multiply.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.multiply.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_divide (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.divide.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.divide.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_modulo (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.modulo.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.modulo.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_carrylessMultiply (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.carrylessMultiply.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.carrylessMultiply.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_arraySize (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.arraySize.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.arraySize.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_arrayGet (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.arrayGet.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.arrayGet.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
    simp [PrimitiveOperation.apply, shift_nat, shift_array, shift_constructor, shift_closure,
      Option.getD_map]

theorem apply_shift_arraySet (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.arraySet.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.arraySet.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_arrayPush (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.arrayPush.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.arrayPush.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_arrayOfList (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.arrayOfList.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.arrayOfList.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;>
    simp [PrimitiveOperation.apply, toList?_shift, Option.map_map, Function.comp_def, shift_array,
      List.map_toArray]

theorem apply_shift_arrayToList (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.arrayToList.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.arrayToList.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_arrayAppend (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.arrayAppend.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.arrayAppend.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_arrayExtract (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.arrayExtract.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.arrayExtract.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

theorem apply_shift_arrayReplicate (k : ℕ) (vs : List MachineValue) :
    PrimitiveOperation.arrayReplicate.apply (vs.map (MachineValue.shift k)) =
      (PrimitiveOperation.arrayReplicate.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  shift_apply_cases vs

/-- **The primitive operations commute with the shift**: none reads a closure's index. -/
theorem apply_shift (k : ℕ) (o : PrimitiveOperation) (vs : List MachineValue) :
    o.apply (vs.map (MachineValue.shift k)) =
      (o.apply vs).map fun r ↦ (MachineValue.shift k r.1, r.2) := by
  cases o
  · exact apply_shift_bitwiseAnd k vs
  · exact apply_shift_bitwiseOr k vs
  · exact apply_shift_bitwiseXor k vs
  · exact apply_shift_shiftLeft k vs
  · exact apply_shift_shiftRight k vs
  · exact apply_shift_add k vs
  · exact apply_shift_truncatedSubtract k vs
  · exact apply_shift_equal k vs
  · exact apply_shift_lessThan k vs
  · exact apply_shift_multiply k vs
  · exact apply_shift_divide k vs
  · exact apply_shift_modulo k vs
  · exact apply_shift_carrylessMultiply k vs
  · exact apply_shift_arraySize k vs
  · exact apply_shift_arrayGet k vs
  · exact apply_shift_arraySet k vs
  · exact apply_shift_arrayPush k vs
  · exact apply_shift_arrayOfList k vs
  · exact apply_shift_arrayToList k vs
  · exact apply_shift_arrayAppend k vs
  · exact apply_shift_arrayExtract k vs
  · exact apply_shift_arrayReplicate k vs

/-! ## Runs of a shifted program -/

/-- **`Q` holds `P` shifted by `k`**: `Q`'s function `f + k` is `P`'s function `f`, shifted. -/
def HoldsShifted (k : ℕ) (P Q : MachineProgram) : Prop :=
  ∀ f b, P[f]? = some b → Q[f + k]? = some (Term.shift k b)

section Sim

variable {k : ℕ} {P Q : MachineProgram}

/-- **A run of `P` is a run of `Q`** at the same price, its environment and value shifted. -/
theorem eval_shift (hQ : HoldsShifted k P Q) :
    (∀ n env t v c, evaluateTerm P n env t = some (v, c) →
      evaluateTerm Q n (env.map (MachineValue.shift k)) (Term.shift k t) =
        some (MachineValue.shift k v, c)) ∧
    (∀ n env ts vs c, evaluateTerms P n env ts = some (vs, c) →
      evaluateTerms Q n (env.map (MachineValue.shift k)) (ts.map (Term.shift k)) =
        some (vs.map (MachineValue.shift k), c)) ∧
    (∀ n f vs v c, evaluateFunctionBody P n f vs = some (v, c) →
      evaluateFunctionBody Q n (f + k) (vs.map (MachineValue.shift k)) =
        some (MachineValue.shift k v, c)) := by
  have h := evaluateTerm.mutual_induct P
    (fun n env t ↦ ∀ v c, evaluateTerm P n env t = some (v, c) →
      evaluateTerm Q n (env.map (MachineValue.shift k)) (Term.shift k t) =
        some (MachineValue.shift k v, c))
    (fun n f vs ↦ ∀ v c, evaluateFunctionBody P n f vs = some (v, c) →
      evaluateFunctionBody Q n (f + k) (vs.map (MachineValue.shift k)) =
        some (MachineValue.shift k v, c))
    (fun n env ts ↦ ∀ vs c, evaluateTerms P n env ts = some (vs, c) →
      evaluateTerms Q n (env.map (MachineValue.shift k)) (ts.map (Term.shift k)) =
        some (vs.map (MachineValue.shift k), c))
    (fun n env i v c h ↦ by
      simp only [evaluateTerm, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨w, hw, rfl, rfl⟩ := h
      simp [Term.shift, evaluateTerm, List.getElem?_map, hw])
    (fun n env w v c h ↦ by
      simp only [evaluateTerm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Term.shift, evaluateTerm])
    (fun n env o ts ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, ho, rfl, rfl⟩ := h
      simp [Term.shift, termShiftList_eq_map, evaluateTerm, ih _ _ hl, apply_shift, ho])
    (fun n env tag ts ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, rfl, rfl⟩ := h
      simp [Term.shift, termShiftList_eq_map, evaluateTerm, ih _ _ hl, shift_constructor])
    (fun n env i t ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨w, c₁, hl, h⟩ := h
      cases w with
      | constructor tag fs =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨x, hx, rfl, rfl⟩ := h
        simp [Term.shift, evaluateTerm, ih _ _ hl, shift_constructor, List.getElem?_map, hx]
      | _ => simp at h)
    (fun n env t alts ih iha v c h ↦ by
      rw [evaluateTerm_case] at h
      simp only [Term.shift, termShiftList_eq_map]
      rw [evaluateTerm_case]
      obtain ⟨⟨w, c₁⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
      rw [ih _ _ hl, Option.bind_some]
      cases w with
      | constructor tag fs =>
        simp only at h
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨w', d⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        have hs := iha tag fs a ha w' d hb
        rw [List.map_append] at hs
        simp [shift_constructor, List.getElem?_map, ha, hs]
      | _ => simp at h)
    (fun n env t b ih ihb v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v₁, c₁, h₁, w, d, h₂, rfl, rfl⟩ := h
      have hb := ihb v₁ w d h₂
      rw [List.map_cons] at hb
      simp [Term.shift, evaluateTerm, ih _ _ h₁, hb])
    (fun n env f ts ih ihb v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, hb, rfl, rfl⟩ := h
      simp [Term.shift, termShiftList_eq_map, evaluateTerm, ih _ _ hl, ihb vs w d hb])
    (fun n env f ts ih v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, rfl, rfl⟩ := h
      simp [Term.shift, termShiftList_eq_map, evaluateTerm, ih _ _ hl, shift_closure])
    (fun n env t ts ih ihl ihb v c h ↦ by
      simp only [evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨g, c₁, hg, vs, d, hl, h⟩ := h
      cases g with
      | closure f us =>
        simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨w, e, hb, rfl, rfl⟩ := h
        have hb' := ihb vs f us w e hb
        rw [List.map_append] at hb'
        simp [Term.shift, termShiftList_eq_map, evaluateTerm, ih _ _ hg, ihl _ _ hl, shift_closure,
          hb']
      | _ => simp at h)
    (fun _ _ v c h ↦ by simp [evaluateFunctionBody] at h)
    (fun n f vs b hb ih v c h ↦ by
      simp only [evaluateFunctionBody, hb] at h
      simp only [evaluateFunctionBody, hQ f b hb]
      exact ih _ _ h)
    (fun n f vs hb v c h ↦ by simp [evaluateFunctionBody, hb] at h)
    (fun _ env vs c h ↦ by
      simp only [evaluateTerms, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [evaluateTerms])
    (fun n env t ts ih ihl vs c h ↦ by
      simp only [evaluateTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, c₁, hv, ws, d, hl, rfl, rfl⟩ := h
      simp [evaluateTerms, ih _ _ hv, ihl _ _ hl])
  exact ⟨h.1, h.2.2, h.2.1⟩

/-- **A body's run in `P` is a run in `Q`**, at the shifted index. -/
theorem runsBody_shift (hQ : HoldsShifted k P Q) {f : ℕ} {vs : List MachineValue}
    {v : MachineValue} {c : ℕ} (h : RunsBody P f vs v c) :
    RunsBody Q (f + k) (vs.map (MachineValue.shift k)) (MachineValue.shift k v) c := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, (eval_shift hQ).2.2 _ _ _ _ _ h⟩

end Sim

end
end Recursion.Salted
