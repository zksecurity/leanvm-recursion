/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.MainStatement

/-! Main's final assertions bind the actual statement-hash result to its public-input cells. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MainOutput
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A fallthrough execution factors at each original source boundary. -/
private theorem split (read : K → Option E) (env final : Env) (first rest : List Stmt)
    (source : Block Pinned.source read env (first ++ rest) (.next final)) :
    ∃ middle, Block Pinned.source read env first (.next middle) ∧
      Block Pinned.source read middle rest (.next final) := by
  induction first generalizing env with
  | nil => exact ⟨env, .nil, source⟩
  | cons stmt first ih =>
    cases source with
    | next step tail =>
      obtain ⟨middle, front, back⟩ := ih _ tail
      exact ⟨middle, .next step front, back⟩

/-- A variable evaluates to the complete value in its actual binding. -/
private theorem variable_value (read : K → Option E) (env : Env) (name : String)
    (binding : Binding) (value : Value) (found : lookup env name = some binding)
    (evaluated : Eval Pinned.source read env (.var name) value) : value = binding.value := by
  cases evaluated with
  | var selected => exact congrArg Binding.value (Option.some.inj (selected.symm.trans found))
  | array missing _ => rw [found] at missing; cases missing
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A generator literal has its exact scalar interpretation. -/
private theorem gpow_value (read : K → Option E) (env : Env) (n : Nat) (value : Value)
    (evaluated : Eval Pinned.source read env (.gpow n) value) : value = .scalar (ofK (gpow n)) := by
  cases evaluated with
  | gpow => rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Tuple assignment with the two actual output names binds exactly two result values. -/
private theorem pair_bindings (read : K → Option E) (env final : Env) (values : List Value)
    (bindings : Bindings Pinned.source read env ["own_0", "own_1"] values final) :
    ∃ first second, values = [first, second] ∧
      final = bind (bind env "own_0" first none) "own_1" second none := by
  cases bindings with
  | cons bindings =>
    cases bindings with
    | cons bindings => cases bindings; exact ⟨_, _, rfl, rfl⟩

/-- The newest binding supplies its exact declared value. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- Binding a different name preserves the queried value. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- The public-input literal offset has value one. -/
private theorem one_value (read : K → Option E) (env : Env) (value : E)
    (evaluated : Eval Pinned.source read env (.lit 1) (.scalar value)) : value = ofK (1 : K) := by
  cases evaluated with
  | lit => rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The source generator has its exact base-field interpretation. -/
private theorem gen_value (read : K → Option E) (env : Env) (value : E)
    (evaluated : Eval Pinned.source read env .gen (.scalar value)) : value = ofK g := by
  cases evaluated with
  | gen => rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A public-input index read uses the exact scalar pointer and actual index value. -/
private theorem public_read (read : K → Option E) (env : Env) (index : Expr) (offset : K) (value : E)
    (pointer : lookup env "pub_ptr" = some ⟨.scalar (ofK (gpow 0)), none⟩)
    (indexValue : ∀ v, Eval Pinned.source read env index (.scalar v) → v = ofK offset)
    (evaluated : Eval Pinned.source read env (.index (.var "pub_ptr") index) (.scalar value)) :
    read offset = some value := by
  cases evaluated with
  | stackIndex selected _ _ _ | arrayIndex selected _ _ =>
    have impossible := variable_value read env "pub_ptr" _ _ pointer selected
    cases impossible
  | heapIndex selected actual _ accessed =>
    have same := Value.scalar.inj (variable_value read env "pub_ptr" _ _ pointer selected)
    have offsetSame := indexValue _ actual
    subst_vars
    simpa only [gpow, pow_zero, CompPoly.Extension.Ext.ofBase_one, one_mul, limb_ofK, Fin.val_zero, ↓reduceIte] using accessed
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The last four original source statements contain the actual statement hash and both public assertions. -/
def finalStatements : List Stmt := MainStatement.statements.drop 57

/-- Successful execution of main's final statements fixes the exact statement-digest output pair. -/
theorem tail_output (read : K → Option E) (input : PublicInput) (env final : Env)
    (first : read (gpow 0) = some input.word0) (second : read (gpow 1) = some input.word1)
    (source : Block Pinned.source read env finalStatements (.next final)) :
    Invoke Pinned.source read env "statement_digest"
      (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther)
      [.scalar input.word0, .scalar input.word1] ∧
      final = bind (bind (bind env "own_0" (.scalar input.word0) none)
        "own_1" (.scalar input.word1) none) "pub_ptr" (.scalar (ofK (gpow 0))) none := by
  change Block Pinned.source read env
    [.letTuple 4578 ["own_0", "own_1"] "statement_digest"
      (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther),
     .let_ 4579 "pub_ptr" (.gpow 0),
     .assertEq 4580 (.index (.var "pub_ptr") (.lit 1)) (.var "own_0"),
     .assertEq 4581 (.index (.var "pub_ptr") .gen) (.var "own_1")] (.next final) at source
  cases source with
  | next call rest =>
    cases call with
    | tuple invoked _ bindings =>
      obtain ⟨value0, value1, same, rfl⟩ := pair_bindings read _ _ _ bindings
      cases rest with
      | next allocated rest =>
        cases allocated with
        | let_ _ evaluated =>
          have samePointer := gpow_value read _ 0 _ evaluated
          cases samePointer
          simp only [bindingInteger, integer] at rest
          have pointer := lookup_self (bind (bind env "own_0" value0 none) "own_1" value1 none)
            "pub_ptr" (.scalar (ofK (gpow 0))) none
          have own0 : lookup (bind (bind (bind env "own_0" value0 none) "own_1" value1 none)
              "pub_ptr" (.scalar (ofK (gpow 0))) none) "own_0" = some ⟨value0, none⟩ :=
            (lookup_other _ "pub_ptr" "own_0" _ _ (by decide)).trans
              ((lookup_other _ "own_1" "own_0" _ _ (by decide)).trans (lookup_self ..))
          have own1 : lookup (bind (bind (bind env "own_0" value0 none) "own_1" value1 none)
              "pub_ptr" (.scalar (ofK (gpow 0))) none) "own_1" = some ⟨value1, none⟩ :=
            (lookup_other _ "pub_ptr" "own_1" _ _ (by decide)).trans (lookup_self ..)
          cases rest with
          | next check0 rest =>
            cases check0 with
            | assertEq public0 output0 equality0 =>
              cases equality0
              have actual0 := variable_value read _ "own_0" _ _ own0 output0
              have read0 := public_read read _ (.lit 1) 1 _ pointer (one_value read _) public0
              have first0 : read 1 = some input.word0 := by simpa only [gpow, pow_zero] using first
              have value0Same : value0 = .scalar input.word0 :=
                actual0.symm.trans (congrArg Value.scalar (Option.some.inj (read0.symm.trans first0)))
              cases rest with
              | next check1 rest =>
                cases check1 with
                | assertEq public1 output1 equality1 =>
                  cases equality1
                  have actual1 := variable_value read _ "own_1" _ _ own1 output1
                  have read1 := public_read read _ .gen g _ pointer (gen_value read _) public1
                  have second1 : read g = some input.word1 := by simpa only [gpow, pow_one] using second
                  have value1Same : value1 = .scalar input.word1 :=
                    actual1.symm.trans (congrArg Value.scalar (Option.some.inj (read1.symm.trans second1)))
                  rw [same, value0Same, value1Same] at invoked
                  cases rest
                  rw [value0Same, value1Same]
                  exact ⟨invoked, rfl⟩

/-- Main's complete original execution reaches the statement digest fixed by its actual public input. -/
theorem block_output (read : K → Option E) (input : PublicInput) (final : Env)
    (first : read (gpow 0) = some input.word0) (second : read (gpow 1) = some input.word1)
    (source : Block Pinned.source read [] MainStatement.statements (.next final)) :
    ∃ caller, Invoke Pinned.source read caller "statement_digest"
      (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther)
      [.scalar input.word0, .scalar input.word1] := by
  rw [← List.take_append_drop 57 MainStatement.statements] at source
  obtain ⟨caller, _, suffix⟩ := split read [] final _ _ source
  exact ⟨caller, (tail_output read input caller final first second suffix).1⟩

/-- The same final source environment retains every input of its actual statement-hash invocation. -/
theorem caller_output (read : K → Option E) (input : PublicInput) (final : Env)
    (first : read (gpow 0) = some input.word0) (second : read (gpow 1) = some input.word1)
    (source : Block Pinned.source read [] MainStatement.statements (.next final)) :
    ∃ caller, Invoke Pinned.source read caller "statement_digest"
      (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther)
      [.scalar input.word0, .scalar input.word1] ∧
      ∀ name, name ≠ "pub_ptr" → name ≠ "own_1" → name ≠ "own_0" →
        lookup caller name = lookup final name := by
  rw [← List.take_append_drop 57 MainStatement.statements] at source
  obtain ⟨caller, _, suffix⟩ := split read [] final _ _ source
  obtain ⟨invoked, finalSame⟩ := tail_output read input caller final first second suffix
  refine ⟨caller, invoked, ?_⟩
  intro name notPointer notSecond notFirst
  rw [finalSame, lookup_other _ _ _ _ _ notPointer.symm,
    lookup_other _ _ _ _ _ notSecond.symm, lookup_other _ _ _ _ _ notFirst.symm]

/-- Checked main execution binds the public result and the final allocation map to the same actual hash call. -/
theorem of_bound (read : K → Option E) (input : PublicInput) (map : FrameMap)
    (bound : ProgramValidation.BoundMain Pinned.source read input map) :
    ∃ final caller, map.Represents final read 1 ∧
      Invoke Pinned.source read caller "statement_digest"
        (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther)
        [.scalar input.word0, .scalar input.word1] ∧
      ∀ name, name ≠ "pub_ptr" → name ≠ "own_1" → name ≠ "own_0" →
        lookup caller name = lookup final name := by
  obtain ⟨main, body, line, final, found, _, _, sourceBody, source, represented, first, second⟩ := bound
  have expected : Pinned.source.function "main" = some Pinned.function118 := by rfl
  have mainSame := Option.some.inj (found.symm.trans expected)
  have exactBody := (congrArg Func.body mainSame).symm.trans sourceBody
  have same := List.append_inj_left' (exactBody.symm.trans MainStatement.main_body) (by rfl)
  rw [same] at source
  obtain ⟨caller, invoked, preserved⟩ := caller_output read input final first second source
  exact ⟨final, caller, represented, invoked, preserved⟩

end LeanVmSecurity.Recursion.GuestReader.MainOutput
