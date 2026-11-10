/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Static

/-! Exact scalar and buffer expression interpretation for compiler frame maps. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A symbolic source value preserves physical stack offsets and advised heap addresses. -/
inductive ValueTerm where
  /-- A scalar field expression. -/
  | scalar (term : Term)
  /-- An exact frame-relative stack run. -/
  | buffer (offset : K) (size : Nat)
  /-- A stack run retains an explicitly resolved saved-frame base. -/
  | bufferAt (frame : Term) (offset : K) (size : Nat)
  /-- An advised heap slice resolved only on access. -/
  | heapRun (base : Term) (size : Nat)
  /-- A top-level constant run. -/
  | array (values : List E)
  deriving DecidableEq

/-- Interpret a symbolic value without demanding the contents of unused runs. -/
def ValueTerm.eval (read : K → Option E) (fp : K) : ValueTerm → Option Value
  | .scalar term => (term.eval read fp).map Value.scalar
  | .buffer offset size => some (.buffer (fp * offset) size)
  | .bufferAt frame offset size => (Compiler.resolveFrame read fp frame).map fun parent => .buffer (parent * offset) size
  | .heapRun base size => (base.eval read fp).map (fun pointer => .heapRun pointer size)
  | .array values => some (.array values)

/-- Encode an exact compiler location as a symbolic source value. -/
def Compiler.Location.term : Compiler.Location → ValueTerm
  | .computed term => .scalar term
  | .scalar offset => .scalar (.local (gpow offset))
  | .stack offset size => .buffer (gpow offset) size
  | .constant limbs => .scalar (.constant (Dsl.constant limbs))
  | .address none exponent _ => .scalar (.constant (ofK (gpow exponent)))
  | .address (some offset) exponent _ =>
    .scalar (.mul (.local (gpow offset)) (.constant (ofK (gpow exponent))))

  | .anchoredScalar path offset => .scalar (.load (Compiler.frameTerm path) (gpow offset))
  | .anchoredStack path offset size => .bufferAt (Compiler.frameTerm path) (gpow offset) size
  | .anchoredAddress path offset exponent _ =>
    .scalar (.mul (.load (Compiler.frameTerm path) (gpow offset)) (.constant (ofK (gpow exponent))))

/-- Location encoding preserves the partial reader exactly, including unreadable scalar cells. -/
theorem Compiler.Location.term_sound (location : Compiler.Location) (read : K → Option E) (fp : K) :
    location.term.eval read fp = location.eval read fp := by
  cases location with
  | scalar | stack | constant | computed => rfl
  | address base exponent run =>
    cases base with
    | none => rfl
    | some offset =>
      simp only [Location.term, ValueTerm.eval, Term.eval, Location.eval]
      cases h : read (fp * gpow offset) <;> rfl

  | anchoredStack => rfl
  | anchoredScalar path offset =>
    exact congrArg (Option.map Value.scalar) (Compiler.load_resolveFrame read fp (Compiler.frameTerm path) (gpow offset))
  | anchoredAddress path offset exponent run =>
    change ((Term.load (Compiler.frameTerm path) (gpow offset)).eval read fp >>= fun value =>
      some (value * ofK (gpow exponent))).map Value.scalar = _
    rw [Compiler.load_resolveFrame]
    let advice := (Compiler.resolveFrame read fp (Compiler.frameTerm path)).bind
      (fun parent => read (parent * gpow offset))
    change (advice.bind (fun value => some (value * ofK (gpow exponent)))).map Value.scalar =
      advice.map (fun value => Value.scalar (value * ofK (gpow exponent)))
    cases advice <;> rfl

/-- Defined compiler locations evaluate as source variables in an exactly represented environment. -/
theorem FrameMap.Represents.variable {ast : Ast} {map : FrameMap} {env : Env}
    {read : K → Option E} {fp : K} (represents : map.Represents env read fp)
    (name : String) (binding : Compiler.FrameBinding) (value : Value)
    (located : map.lookup name = some binding)
    (defined : binding.location.term.eval read fp = some value) :
    Eval ast read env (.var name) value := by
  have found := represents name
  rw [located] at found
  have same := binding.total_value read fp value (binding.location.term_sound read fp ▸ defined)
  exact same ▸ Eval.var found

/-- Encode static scalar arithmetic and exact stack/heap indexing and slicing. -/
def FrameMap.encode (map : FrameMap) (ast : Ast) : Expr → Option ValueTerm
  | .lit n => if n < 2 ^ 128 then some (.scalar (.constant (literal n))) else none
  | .gen => some (.scalar (.constant (ofK g)))
  | .gpow n => some (.scalar (.constant (ofK (gpow n))))
  | .genPow e => do
    let n ← map.integer ast e
    guard (n < 2 ^ 32)
    pure (.scalar (.constant (ofK (gpow n))))
  | .var name =>
    match map.lookup name with
    | some binding => some binding.location.term
    | none => (ast.array name).map ValueTerm.array
  | .add a b => do
    let .scalar left ← map.encode ast a | none
    let .scalar right ← map.encode ast b | none
    pure (.scalar (.add left right))
  | .mul a b => do
    let .scalar left ← map.encode ast a | none
    let .scalar right ← map.encode ast b | none
    pure (.scalar (.mul left right))
  | .pow a b => do
    let .scalar base ← map.encode ast a | none
    let n ← map.integer ast b
    guard (n < 2 ^ 32)
    pure (.scalar (.pow base n))
  | e@(.sub ..) | e@(.div ..) | e@(.mod ..) => do
    pure (.scalar (.constant (literal (← map.integer ast e))))
  | .call name args =>
    if name = "const" then match args with
      | [e] => do pure (.scalar (.constant (literal (← map.integer ast e))))
      | _ => none
    else if name = "len" then match args with
      | [e] => do pure (.scalar (.constant (literal (← map.integer ast (.call "len" [e])))))
      | _ => none
    else if name = "addr" then match args with
      | [e] => do
        let .buffer offset _ ← map.encode ast e | none
        pure (.scalar (.frame offset))
      | _ => none
    else if name = "f192" then match args with
      | [.lit a, .lit b, .lit c] => do
        guard (a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ c < 2 ^ 64)
        pure (.scalar (.constant (constant (a, b, c))))
      | _ => none
    else none
  | .index base idx => do
    match ← map.encode ast base with
    | .buffer offset size =>
      let k ← map.integer ast idx
      guard (k < size)
      pure (.scalar (.local (offset * gpow k)))
    | .bufferAt frame offset size =>
      let k ← map.integer ast idx
      guard (k < size)
      pure (.scalar (.load frame (offset * gpow k)))
    | .array values =>
      let k ← map.integer ast idx
      pure (.scalar (.constant (← values[k]?)))
    | .scalar pointer =>
      let .scalar index ← map.encode ast idx | none
      pure (.scalar (.load (.mul pointer index) 1))
    | _ => none
  | .slice base lo hi => do
    let l ← map.integer ast lo
    let h ← map.integer ast hi
    guard (l ≤ h)
    match ← map.encode ast base with
    | .buffer offset size =>
      guard (h ≤ size)
      pure (.buffer (offset * gpow l) (h - l))
    | .bufferAt frame offset size =>
      guard (h ≤ size)
      pure (.bufferAt frame (offset * gpow l) (h - l))
    | .scalar pointer => pure (.heapRun (.mul pointer (.constant (ofK (gpow l)))) (h - l))
    | _ => none
  | _ => none

/-- A successful guard yields its predicate, without assumptions about failed computations. -/
theorem guard_some {p : Prop} [Decidable p] {α : Type} {value : α} {result : Option α}
    (accepted : ((guard p : Option Unit) >>= fun _ => result) = some value) : p ∧ result = some value := by
  by_cases h : p
  · simp only [guard, h, ↓reduceIte] at accepted
    exact ⟨h, accepted⟩
  · simp only [guard, h, ↓reduceIte] at accepted
    contradiction

/-- Symbolic expression checking supplies a source evaluation at the exact frame and pointer values. -/
theorem FrameMap.encode_sound (map : FrameMap) (ast : Ast) (env : Env) (read : K → Option E) (fp : K)
    (represents : map.Represents env read fp) (e : Expr) (term : ValueTerm) (value : Value)
    (encoded : map.encode ast e = some term) (evaluated : term.eval read fp = some value) :
    Eval ast read env e value := by
  cases e with
  | lit n =>
    have bound : n < 2 ^ 128 := by
      by_contra h
      simp only [FrameMap.encode, h, ↓reduceIte] at encoded
      contradiction
    simp only [FrameMap.encode, bound, ↓reduceIte] at encoded
    cases encoded
    cases evaluated
    exact .lit bound
  | gen => cases encoded; cases evaluated; exact .gen
  | gpow n => cases encoded; cases evaluated; exact .gpow
  | genPow e =>
    obtain ⟨n, hn, rest⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨bound, rest⟩ := guard_some rest
    cases rest
    cases evaluated
    exact .genPow ((map.integer_sound ast e env read fp represents) ▸ hn) bound
  | var name =>
    cases hl : map.lookup name with
    | some binding =>
      simp only [FrameMap.encode, hl] at encoded
      cases encoded
      exact represents.variable name binding value hl evaluated
    | none =>
      simp only [FrameMap.encode, hl] at encoded
      obtain ⟨values, ha, same⟩ := Option.map_eq_some_iff.mp encoded
      cases same
      cases evaluated
      have found := represents name
      rw [hl] at found
      exact .array found ha
  | add a b =>
    obtain ⟨left, ha, rest⟩ := Option.bind_eq_some_iff.mp encoded
    cases left with
    | scalar left =>
      obtain ⟨right, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
      cases right with
      | scalar right =>
        cases rest
        obtain ⟨x, hx, same⟩ := Option.map_eq_some_iff.mp evaluated
        cases same
        obtain ⟨va, hva, rest⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨vb, hvb, rest⟩ := Option.bind_eq_some_iff.mp rest
        cases rest
        exact .add (map.encode_sound ast env read fp represents a _ _ ha (congrArg (Option.map Value.scalar) hva))
          (map.encode_sound ast env read fp represents b _ _ hb (congrArg (Option.map Value.scalar) hvb))
      | buffer | bufferAt | heapRun | array => cases rest
    | buffer | bufferAt | heapRun | array => cases rest
  | mul a b =>
    obtain ⟨left, ha, rest⟩ := Option.bind_eq_some_iff.mp encoded
    cases left with
    | scalar left =>
      obtain ⟨right, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
      cases right with
      | scalar right =>
        cases rest
        obtain ⟨x, hx, same⟩ := Option.map_eq_some_iff.mp evaluated
        cases same
        obtain ⟨va, hva, rest⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨vb, hvb, rest⟩ := Option.bind_eq_some_iff.mp rest
        cases rest
        exact .mul (map.encode_sound ast env read fp represents a _ _ ha (congrArg (Option.map Value.scalar) hva))
          (map.encode_sound ast env read fp represents b _ _ hb (congrArg (Option.map Value.scalar) hvb))
      | buffer | bufferAt | heapRun | array => cases rest
    | buffer | bufferAt | heapRun | array => cases rest
  | pow a b =>
    obtain ⟨base, ha, rest⟩ := Option.bind_eq_some_iff.mp encoded
    cases base with
    | scalar base =>
      obtain ⟨n, hn, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨bound, rest⟩ := guard_some rest
      cases rest
      obtain ⟨x, hx, same⟩ := Option.map_eq_some_iff.mp evaluated
      cases same
      obtain ⟨y, hy, same⟩ := Option.map_eq_some_iff.mp hx
      cases same
      exact .pow (map.encode_sound ast env read fp represents a _ _ ha (congrArg (Option.map Value.scalar) hy))
        ((map.integer_sound ast b env read fp represents) ▸ hn) bound
    | buffer | bufferAt | heapRun | array => cases rest
  | sub a b | div a b | mod a b =>
    obtain ⟨n, hn, rest⟩ := Option.bind_eq_some_iff.mp encoded
    cases rest
    cases evaluated
    apply Eval.intOnly ((map.integer_sound ast _ env read fp represents) ▸ hn)
    exact ⟨a, b, by simp only [or_true, true_or]⟩
  | index base idx =>
    obtain ⟨baseTerm, hb, rest⟩ := Option.bind_eq_some_iff.mp encoded
    cases baseTerm with
    | buffer offset size =>
      obtain ⟨k, hk, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨bound, rest⟩ := guard_some rest
      cases rest
      obtain ⟨x, hx, same⟩ := Option.map_eq_some_iff.mp evaluated
      cases same
      apply Eval.stackIndex (map.encode_sound ast env read fp represents base _ _ hb rfl)
        ((map.integer_sound ast idx env read fp represents) ▸ hk) bound
      simpa only [Term.eval, mul_assoc] using hx
    | bufferAt frame offset size =>
      obtain ⟨k, hk, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨bound, rest⟩ := guard_some rest
      cases rest
      obtain ⟨x, hx, same⟩ := Option.map_eq_some_iff.mp evaluated
      cases same
      obtain ⟨pointer, pointerRead, remaining⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨inside, accessed⟩ := guard_some remaining
      have baseEval : (ValueTerm.bufferAt frame offset size).eval read fp =
          some (.buffer (pointer.limb 0 * offset) size) := by
        rw [ValueTerm.eval, Compiler.resolveFrame_of read fp frame pointer pointerRead inside]
        rfl
      apply Eval.stackIndex (map.encode_sound ast env read fp represents base _ _ hb baseEval)
        ((map.integer_sound ast idx env read fp represents) ▸ hk) bound
      simpa only [mul_assoc] using accessed
    | array values =>
      obtain ⟨k, hk, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp rest
      cases rest
      cases evaluated
      exact .arrayIndex (map.encode_sound ast env read fp represents base _ _ hb rfl)
        ((map.integer_sound ast idx env read fp represents) ▸ hk) hx
    | scalar pointer =>
      obtain ⟨indexTerm, hi, rest⟩ := Option.bind_eq_some_iff.mp rest
      cases indexTerm with
      | scalar index =>
        cases rest
        obtain ⟨x, hx, same⟩ := Option.map_eq_some_iff.mp evaluated
        cases same
        obtain ⟨product, hp, rest⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨inside, accessed⟩ := guard_some rest
        obtain ⟨p, hpointer, rest⟩ := Option.bind_eq_some_iff.mp hp
        obtain ⟨i, hindex, same⟩ := Option.bind_eq_some_iff.mp rest
        cases same
        apply Eval.heapIndex (map.encode_sound ast env read fp represents base _ _ hb (congrArg (Option.map Value.scalar) hpointer))
          (map.encode_sound ast env read fp represents idx _ _ hi (congrArg (Option.map Value.scalar) hindex)) inside
        simpa only [mul_one] using accessed
      | buffer | bufferAt | heapRun | array => cases rest
    | heapRun => cases rest
  | slice base lo hi =>
    obtain ⟨l, hl, rest⟩ := Option.bind_eq_some_iff.mp encoded
    obtain ⟨h, hh, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨order, rest⟩ := guard_some rest
    obtain ⟨baseTerm, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    have low := (map.integer_sound ast lo env read fp represents) ▸ hl
    have high := (map.integer_sound ast hi env read fp represents) ▸ hh
    cases baseTerm with
    | buffer offset size =>
      obtain ⟨bound, rest⟩ := guard_some rest
      cases rest
      cases evaluated
      simpa only [mul_assoc] using Eval.stackSlice
        (map.encode_sound ast env read fp represents base _ _ hb rfl) low high order bound
    | bufferAt frame offset size =>
      obtain ⟨bound, rest⟩ := guard_some rest
      cases rest
      obtain ⟨parent, parentRead, same⟩ := Option.map_eq_some_iff.mp evaluated
      cases same
      have baseEval : (ValueTerm.bufferAt frame offset size).eval read fp =
          some (.buffer (parent * offset) size) := by
        simp only [ValueTerm.eval, parentRead]
        rfl
      simpa only [mul_assoc] using Eval.stackSlice
        (map.encode_sound ast env read fp represents base _ _ hb baseEval) low high order bound
    | scalar pointer =>
      cases rest
      obtain ⟨p, hp, same⟩ := Option.map_eq_some_iff.mp evaluated
      cases same
      obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp hp
      cases rest
      exact .heapSlice (map.encode_sound ast env read fp represents base _ _ hb (congrArg (Option.map Value.scalar) hv)) low high order
    | heapRun | array => cases rest
  | call name args =>
    unfold FrameMap.encode at encoded
    by_cases hc : name = "const"
    · subst name
      simp only [↓reduceIte] at encoded
      cases args with
      | nil => cases encoded
      | cons e rest =>
        cases rest with
        | cons => cases encoded
        | nil =>
          obtain ⟨n, hn, rest⟩ := Option.bind_eq_some_iff.mp encoded
          cases rest
          cases evaluated
          exact .const ((map.integer_sound ast e env read fp represents) ▸ hn)
    · by_cases hl : name = "len"
      · subst name
        simp only [hc, ↓reduceIte] at encoded
        cases args with
        | nil => cases encoded
        | cons e rest =>
          cases rest with
          | cons => cases encoded
          | nil =>
            obtain ⟨n, hn, rest⟩ := Option.bind_eq_some_iff.mp encoded
            cases rest
            cases evaluated
            exact .len ((map.integer_sound ast _ env read fp represents) ▸ hn)
      · by_cases ha : name = "addr"
        · subst name
          simp only [hc, hl, ↓reduceIte] at encoded
          cases args with
          | nil => cases encoded
          | cons e rest =>
            cases rest with
            | cons => cases encoded
            | nil =>
              obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp encoded
              cases v with
              | buffer offset size =>
                cases rest
                cases evaluated
                exact .addr (map.encode_sound ast env read fp represents e _ _ hv rfl)
              | scalar | bufferAt | heapRun | array => cases rest
        · by_cases hf : name = "f192"
          · subst name
            simp only [hc, hl, ha, ↓reduceIte] at encoded
            split at encoded <;> try contradiction
            rename_i a b c
            obtain ⟨bound, rest⟩ := guard_some encoded
            cases rest
            cases evaluated
            exact .f192 bound.1 bound.2.1 bound.2.2
          · simp only [hc, hl, ha, hf, ↓reduceIte] at encoded
            contradiction
  | fieldDiv | heapBuf | heapBufDyn | stackBuf | listLit | listComp => cases encoded
termination_by e

end LeanVmSecurity.Recursion.Translation.Dsl
