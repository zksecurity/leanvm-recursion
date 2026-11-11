/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Placement
public import LeanVmSecurity.Recursion.Guest.LogCeil
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots

/-! The actual opening-size source fragment certifies every structural column exponent below twenty-nine. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.OpeningBounds
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The four actual source statements from placement through the opening-size selector assertion. -/
def fragment : List Stmt := (Dsl.Pinned.function77.body.drop 61).take 4

/-- The pinned source fragment calls placement and logarithm before checking its seven-way size selector. -/
theorem prefix_eq : fragment =
    [.letTuple 3491 ["g_total", "col_offsets"] "certify_placement" [.var "kappa_base", .var "g_squares"],
     .let_ 3495 "gmv" (.call "log2_ceil_in_the_exponent" [.var "g_total", .var "g_squares", .lit 15, .lit 34]),
     .let_ 3496 "size_sel" (.mul (.var "gmv") (.lit 8198552432976855044)),
     .assertLt 3497 (.var "size_sel") (.const 7)] := by rfl

/-- The most recent binding supplies its exact scalar or buffer value. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- A source let exposes the actual evaluated value and continuation. -/
private theorem let_tail (read : K → Option E) (env : Env) (line : Nat)
    (name : String) (expr : Expr) (rest : List Stmt) (out : Outcome)
    (notList : ∀ es, expr ≠ .listLit es)
    (checked : Block Dsl.Pinned.source read env (.let_ line name expr :: rest) out) :
    ∃ value, Eval Dsl.Pinned.source read env expr value ∧
      Block Dsl.Pinned.source read (bind env name value (integer Dsl.Pinned.source env expr)) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated => exact ⟨_, evaluated, tail⟩
    | letList => exact (notList _ rfl).elim

/-- The logarithm name selects an ordinary source invocation rather than a similarly shaped intrinsic. -/
private theorem logarithm_invocation (read : K → Option E) (env : Env) (name : String)
    (args : List Expr) (value : Value)
    (evaluated : Eval Dsl.Pinned.source read env (.call name args) value)
    (named : name = "log2_ceil_in_the_exponent") :
    Invoke Dsl.Pinned.source read env name args [value] := by
  cases evaluated with
  | call invoked => exact invoked
  | const => exact ((by decide : "const" ≠ "log2_ceil_in_the_exponent") named).elim
  | len => exact ((by decide : "len" ≠ "log2_ceil_in_the_exponent") named).elim
  | f192 => exact ((by decide : "f192" ≠ "log2_ceil_in_the_exponent") named).elim
  | addr => exact ((by decide : "addr" ≠ "log2_ceil_in_the_exponent") named).elim
  | hintLog => exact ((by decide : "hint_log2_ceil" ≠ "log2_ceil_in_the_exponent") named).elim
  | keyword member _ =>
    rw [named] at member
    exact ((by decide : ¬ "log2_ceil_in_the_exponent" ∈
      ["__kw_tail", "__kw_len", "__kw_cap", "__kw_state", "__kw_final"]) member).elim
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The original logarithm expression returns the actual bounded power-of-two cover of the placement total. -/
private theorem logarithm (read : K → Option E) (env : Env) (squares : E) (T : Nat) (value : Value)
    (totalBound : T < 99 * 2 ^ 34)
    (totalBinding : lookup env "g_total" = some ⟨.scalar (ofK (gpow T)), none⟩)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (shares : SmallPower.Shares read squares)
    (evaluated : Eval Dsl.Pinned.source read env
      (.call "log2_ceil_in_the_exponent" [.var "g_total", .var "g_squares", .lit 15, .lit 34]) value) :
    ∃ log < 34, value = .scalar (ofK (gpow log)) ∧ T ≤ 2 ^ log := by
  have squareFacts : ∀ eq ∈ RankTable.squares (.constant squares), eq.Holds read 1 := by
    intro eq member
    apply table eq
    simp only [RankTable.equations, List.mem_append, member, true_or]
  have invoked := logarithm_invocation read env _ _ value evaluated rfl
  obtain ⟨log, bound, same, upper⟩ := LogCeil.invoke_upper read env (.var "g_total") (.var "g_squares")
    squares T 15 34 [value] totalBound
    (fun _ evaluated => variable_value _ _ _ _ _ _ totalBinding evaluated)
    (fun _ evaluated => variable_value _ _ _ _ _ _ squareBinding evaluated) squareFacts shares invoked
  exact ⟨log, bound, (List.cons.inj same).1, upper⟩

/-- The source selector literal embeds its low base-field limb exactly. -/
private theorem literal_selector : literal 8198552432976855044 = ofK (K.ofBits 8198552432976855044) := by rfl

/-- The source selector expression multiplies the actual logarithm by its fixed cancellation factor. -/
private theorem selector_eval (read : K → Option E) (env : Env) (log : Nat) (n : Option Nat) (value : Value)
    (found : lookup env "gmv" = some ⟨.scalar (ofK (gpow log)), n⟩)
    (evaluated : Eval Dsl.Pinned.source read env (.mul (.var "gmv") (.lit 8198552432976855044)) value) :
    value = .scalar (ofK (gpow log) * ofK (K.ofBits 8198552432976855044)) := by
  cases evaluated with
  | mul left right =>
    have leftSame := Value.scalar.inj (variable_value _ _ _ _ _ _ found left)
    cases right with
    | lit _ => exact congrArg Value.scalar (by rw [leftSame, literal_selector])
    | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Successful execution of the exact opening-size prefix falls through and bounds all nine actual structural kappas below twenty-nine. -/
theorem prefix_bounds (read : K → Option E) (env : Env) (kappaBase squares : E) (out : Outcome)
    (kappaBinding : lookup env "kappa_base" = some ⟨.scalar kappaBase, none⟩)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (shares : SmallPower.Shares read squares)
    (checked : Block Dsl.Pinned.source read env fragment out) :
    ∃ (after : Env) (ks : Fin 9 → Fin 29), out = .next after ∧
      (∀ j, (Placement.kappa kappaBase j).eval read 1 = some (ofK (gpow (ks j).val))) ∧
      lookup after "kappa_base" = some ⟨.scalar kappaBase, none⟩ ∧
      lookup after "g_squares" = some ⟨.scalar squares, none⟩ := by
  rw [prefix_eq] at checked
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | tuple invoked _ bindings =>
      obtain ⟨T, offsets, ks, _, _, totalBound, resultSame, dimensions, _, contributions, _⟩ :=
        Placement.invoke_bounds read env kappaBase squares _ kappaBinding squareBinding table invoked
      rw [resultSame] at bindings
      cases bindings with
      | cons bindings =>
        cases bindings with
        | cons bindings =>
          cases bindings
          let placedEnv := bind (bind env "g_total" (.scalar (ofK (gpow T))) none) "col_offsets" (.scalar offsets) none
          have placedTotal : lookup placedEnv "g_total" = some ⟨.scalar (ofK (gpow T)), none⟩ := by rfl
          have placedSquares : lookup placedEnv "g_squares" = some ⟨.scalar squares, none⟩ := squareBinding
          obtain ⟨logValue, logEval, tail⟩ := let_tail _ _ 3495 "gmv" _ _ _ (by intro es h; cases h) tail
          obtain ⟨log, logBound, logSame, upper⟩ := logarithm read placedEnv squares T logValue totalBound
            placedTotal placedSquares table shares logEval
          cases logSame
          let logEnv := bind placedEnv "gmv" (.scalar (ofK (gpow log))) none
          have logFound : lookup logEnv "gmv" = some ⟨.scalar (ofK (gpow log)), none⟩ := lookup_self ..
          change Block Dsl.Pinned.source read logEnv _ out at tail
          obtain ⟨selector, selectorEval, tail⟩ := let_tail _ _ 3496 "size_sel" _ _ _ (by intro es h; cases h) tail
          have selectorSame := selector_eval read logEnv log none selector logFound selectorEval
          cases selectorSame
          cases tail with
          | returned statement => cases statement
          | next statement tail =>
            cases tail
            cases statement with
            | assertLt evaluated selectorBound =>
              have encoded := (Value.scalar.inj (variable_value _ _ _ _ _ _ (lookup_self ..) evaluated)).symm
              have logEq := OpeningSize.log_of_selector log _ logBound selectorBound encoded
              have columnBound (j : Fin 9) : (ks j).val < 29 :=
                OpeningSize.column_bound _ T log (contributions j) upper (by omega)
              exact ⟨_, (fun j => ⟨(ks j).val, columnBound j⟩), rfl, dimensions, kappaBinding, squareBinding⟩

/-- The exact source prefix supplies finite-root equations at the checker's actual symbolic pointer and frame. -/
theorem prefix_roots (read : K → Option E) (env : Env) (kappaBase squares : E) (out : Outcome)
    (kappaBinding : lookup env "kappa_base" = some ⟨.scalar kappaBase, none⟩)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (shares : SmallPower.Shares read squares)
    (checked : Block Dsl.Pinned.source read env fragment out)
    (pointer : Term) (fp : K) (pointerValue : pointer.eval read fp = some kappaBase) :
    ∃ after, out = .next after ∧ ∀ j : Fin 9,
      (Equation.mk (FiniteRoots.term
        (.mul (.load pointer (gpow (Placement.sourceIndex j))) (.constant (ofK (gpow (Placement.adjustment j)))))
        0 29) (.constant 0)).Holds read fp := by
  obtain ⟨after, ks, same, dimensions, _, _⟩ := prefix_bounds read env kappaBase squares out
    kappaBinding squareBinding table shares checked
  refine ⟨after, same, fun j => ⟨0, ?_, rfl⟩⟩
  have accessed : (Term.mul (.load pointer (gpow (Placement.sourceIndex j)))
      (.constant (ofK (gpow (Placement.adjustment j))))).eval read fp = some (ofK (gpow (ks j).val)) := by
    simpa only [Placement.kappa, Term.eval, pointerValue] using dimensions j
  have evaluated := FiniteRoots.eval _ read fp _ accessed 0 29
  have zero := FiniteRoots.zero (ofK (gpow (ks j).val)) 0 29 (ks j).val (Nat.zero_le _) (ks j).isLt rfl
  simpa only [zero] using evaluated

end LeanVmSecurity.Recursion.GuestReader.OpeningBounds
