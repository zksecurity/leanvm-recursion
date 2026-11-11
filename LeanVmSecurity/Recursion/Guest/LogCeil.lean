/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.SmallPower
public import LeanVmSecurity.Recursion.Guest.OpeningSize
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RankTable

/-! The actual logarithm helper bounds the ordinary exponent of its input by its returned power of two. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.LogCeil
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The exact logarithm body after its two Const parameters are substituted. -/
def body (floor nbits : Nat) : List Stmt :=
  substituteBlock "nbits" (.lit nbits) (substituteBlock "floor" (.lit floor) Dsl.Pinned.function18.body)

/-- A distinct lexical binding preserves an existing input. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- The most recent lexical binding supplies its exact value and integer metadata. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- An ordinary let exposes its actual source evaluation and continuation. -/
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

/-- A call leaves the lexical environment unchanged and cannot return from its caller. -/
private theorem call_tail (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (args : List Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.call line name args :: rest) out) :
    Dsl.Statement Dsl.Pinned.source read env (.call line name args) (.next env) ∧
      Block Dsl.Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | call called => exact ⟨.call called, tail⟩
    | intrinsic args relation => exact ⟨.intrinsic args relation, tail⟩

/-- A bounded exponent assertion supplies its exact natural witness. -/
private theorem assert_tail (read : K → Option E) (env : Env) (line bound : Nat)
    (expr : Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.assertLt line expr (.const bound) :: rest) out) :
    ∃ n, n < bound ∧ Eval Dsl.Pinned.source read env expr (.scalar (ofK (gpow n))) ∧
      Block Dsl.Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | assertLt evaluated bound => exact ⟨_, bound, evaluated, tail⟩

/-- The table lookup used in the quotient is the exact initialized square of the selected exponent. -/
private theorem square_eval (read : K → Option E) (env : Env) (squares : E) (log : Fin 34)
    (n : Option Nat) (value : E)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (logBinding : lookup env "g_log" = some ⟨.scalar (ofK (gpow log.val)), n⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (evaluated : Eval Dsl.Pinned.source read env (.index (.var "g_squares") (.var "g_log")) (.scalar value)) :
    value = ofK (gpow (2 ^ log.val)) := by
  have member : (⟨.load (.constant squares) (gpow log.val), .constant (ofK (gpow (2 ^ log.val)))⟩ : Equation)
      ∈ RankTable.equations (.constant squares) := by
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨log.val, List.mem_range.mpr log.isLt, rfl⟩
  obtain ⟨expected, accessed, literal⟩ := table _ member
  have expectedSame := Option.some.inj literal
  change ((guard (IsInK squares) : Option Unit) >>= fun _ =>
    read (squares.limb 0 * gpow log.val)) = some expected at accessed
  have inside : IsInK squares := by
    by_contra absent
    simp only [guard, absent, ↓reduceIte] at accessed
    contradiction
  obtain ⟨base, rfl⟩ := (isInK_iff squares).mp inside
  have guardEq : (guard (IsInK (ofK base)) : Option Unit) = some () := by
    simp only [guard, inside, ↓reduceIte, pure]
  rw [guardEq] at accessed
  change read (base * gpow log.val) = some expected at accessed
  cases evaluated with
  | heapIndex selected offset _ actual =>
    have selectedSame := Value.scalar.inj (variable_value _ _ _ _ _ _ squareBinding selected)
    have offsetSame := Value.scalar.inj (variable_value _ _ _ _ _ _ logBinding offset)
    rw [selectedSame, offsetSame, ← ofK_mul] at actual
    exact (Option.some.inj (actual.symm.trans accessed)).trans expectedSame.symm
  | stackIndex selected _ _ _ | arrayIndex selected _ _ =>
    have impossible := variable_value _ _ _ _ _ _ squareBinding selected
    cases impossible
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The original upper-quotient source expression has exactly the square-to-total ratio. -/
private theorem quotient_eval (read : K → Option E) (env : Env) (squares : E) (T : Nat) (log : Fin 34)
    (n : Option Nat) (value : Value)
    (original : lookup env "g_N" = some ⟨.scalar (ofK (gpow T)), none⟩)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (logBinding : lookup env "g_log" = some ⟨.scalar (ofK (gpow log.val)), n⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (evaluated : Eval Dsl.Pinned.source read env
      (.fieldDiv (.index (.var "g_squares") (.var "g_log")) (.var "g_N")) value) :
    value = .scalar (ofK (gpow (2 ^ log.val)) / ofK (gpow T)) := by
  cases evaluated with
  | fieldDiv left right _ =>
    have leftSame := square_eval read env squares log n _ squareBinding logBinding table left
    have rightSame := Value.scalar.inj (variable_value _ _ _ _ _ _ original right)
    exact congrArg Value.scalar (by rw [leftSame, rightSame])
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The actual upper-quotient call proves the ordinary natural upper bound on the input exponent. -/
private theorem upper_call (read : K → Option E) (env : Env) (squares : E) (T : Nat) (log : Fin 34)
    (n : Option Nat) (totalBound : T < 99 * 2 ^ 34)
    (original : lookup env "g_N" = some ⟨.scalar (ofK (gpow T)), none⟩)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (logBinding : lookup env "g_log" = some ⟨.scalar (ofK (gpow log.val)), n⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (shares : SmallPower.Shares read squares)
    (checked : Dsl.Statement Dsl.Pinned.source read env (.call 768 "assert_small_g_power"
      [.fieldDiv (.index (.var "g_squares") (.var "g_log")) (.var "g_N"), .var "g_squares"]) (.next env)) :
    T ≤ 2 ^ log.val := by
  cases checked with
  | call invoked =>
    obtain ⟨d, bound, equal⟩ := SmallPower.invoke_bound read env _ _
      (ofK (gpow (2 ^ log.val)) / ofK (gpow T)) squares
      (fun value evaluated => quotient_eval read env squares T log n value original squareBinding logBinding table evaluated)
      (fun _ evaluated => variable_value _ _ _ _ _ _ squareBinding evaluated) shares _ invoked
    exact OpeningSize.upper_of_quotient T log.val d totalBound log.isLt bound equal
  | intrinsic _ relation =>
    simp only [Intrinsic, KeccakCall] at relation
    contradiction

/-- The optional lower-bound call falls through without rebinding the returned logarithm. -/
private theorem lower_if (read : K → Option E) (env : Env) (a b : Expr) (args : List Expr) (out : Outcome)
    (checked : Dsl.Statement Dsl.Pinned.source read env
      (.if_ 769 false a b [.call 770 "assert_small_g_power" args] [] false) out) : out = .next env := by
  have callOut (result : Outcome) (block : Block Dsl.Pinned.source read env [.call 770 "assert_small_g_power" args] result) :
      result = .next env := by
    obtain ⟨_, tail⟩ := call_tail _ _ _ _ _ _ _ block
    cases tail
    rfl
  cases checked with
  | ifRuntime => rfl
  | ifConst _ _ arm =>
    split at arm
    · exact callOut _ arm
    · cases arm; rfl
  | ifReturn _ _ _ arm =>
    split at arm
    · have impossible := callOut _ arm; cases impossible
    · cases arm

/-- The exact specialized logarithm body returns a bounded logarithm whose power of two covers its input exponent. -/
theorem body_upper (read : K → Option E) (env : Env) (squares : E) (T floor nbits : Nat) (result : List Value)
    (totalBound : T < 99 * 2 ^ 34)
    (original : lookup env "g_N" = some ⟨.scalar (ofK (gpow T)), none⟩)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (shares : SmallPower.Shares read squares)
    (checked : Block Dsl.Pinned.source read env (body floor nbits) (.returned result)) :
    ∃ log < 34, result = [.scalar (ofK (gpow log))] ∧ T ≤ 2 ^ log := by
  simp only [body, Dsl.Pinned.function18, substituteBlock, Stmt.substitute, Stmt.binds,
    Expr.substitute, Bound.substitute, List.map_cons, List.map_nil] at checked
  dsimp at checked
  simp only [substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute, Bound.substitute,
    List.map_cons, List.map_nil] at checked
  dsimp at checked
  obtain ⟨bits, _, tail⟩ := let_tail _ _ 763 "bits" _ _ _ (by intro es h; cases h) checked
  obtain ⟨_, tail⟩ := call_tail _ _ 764 _ _ _ _ tail
  obtain ⟨logValue, _, tail⟩ := let_tail _ _ 765 "g_log" _ _ _ (by intro es h; cases h) tail
  obtain ⟨log, logBound, asserted, tail⟩ := assert_tail _ _ 766 34 _ _ _ tail
  have logSame := variable_value _ _ _ _ _ _ (lookup_self ..) asserted
  cases logSame
  let current := bind (bind env "bits" bits none) "g_log" (.scalar (ofK (gpow log))) none
  change Block Dsl.Pinned.source read current _ (.returned result) at tail
  have currentOriginal : lookup current "g_N" = some ⟨.scalar (ofK (gpow T)), none⟩ := original
  have currentSquares : lookup current "g_squares" = some ⟨.scalar squares, none⟩ := squareBinding
  have currentLog : lookup current "g_log" = some ⟨.scalar (ofK (gpow log)), none⟩ := lookup_self ..
  obtain ⟨_, _, _, tail⟩ := assert_tail _ _ 767 34 _ _ _ tail
  obtain ⟨called, tail⟩ := call_tail _ _ 768 _ _ _ _ tail
  have upper := upper_call read current squares T ⟨log, logBound⟩ none totalBound currentOriginal
    currentSquares currentLog table shares called
  cases tail with
  | returned statement => have impossible := lower_if _ _ _ _ _ _ statement; cases impossible
  | next statement tail =>
    have same := lower_if _ _ _ _ _ _ statement
    cases same
    cases tail with
    | next statement _ => cases statement
    | returned statement =>
      cases statement with
      | return_ args =>
        cases args with
        | cons evaluated args =>
          cases args
          have resultSame := variable_value _ _ _ _ _ _ currentLog evaluated
          cases resultSame
          exact ⟨log, logBound, rfl, upper⟩


/-- Successful specialization of the two literal Const arguments selects the exact logarithm body. -/
private theorem specialized_body (caller : Env) (xExpr squaresExpr : Expr) (floor nbits : Nat)
    (specialized : List Stmt)
    (checked : specializeBody Dsl.Pinned.source caller Dsl.Pinned.function18.params
      [xExpr, squaresExpr, .lit floor, .lit nbits] Dsl.Pinned.function18.body = some specialized) :
    specialized = body floor nbits := by
  by_cases floorBound : floor < 2 ^ 128 <;> by_cases bitsBound : nbits < 2 ^ 128
  all_goals simp only [Dsl.Pinned.function18, specializeBody, constArgument,
    floorBound, bitsBound, ↓reduceIte] at checked
  · exact (Option.some.inj checked).symm
  all_goals cases checked

/-- Scalar ABI transfer preserves the complete field value. -/
private theorem transfer_scalar (read : K → Option E) (actual : E) (formal : Value)
    (checked : Transfer read .scalar (.scalar actual) formal) : formal = .scalar actual := by
  cases formal with
  | scalar value => exact congrArg Value.scalar checked.symm
  | buffer | heapRun | array | keyword => cases checked

/-- The original logarithm invocation bounds the input exponent by the power of two selected by its actual scalar result. -/
theorem invoke_upper (read : K → Option E) (caller : Env) (xExpr squaresExpr : Expr)
    (squares : E) (T floor nbits : Nat) (result : List Value)
    (totalBound : T < 99 * 2 ^ 34)
    (xValue : ∀ value, Eval Dsl.Pinned.source read caller xExpr value → value = .scalar (ofK (gpow T)))
    (squaresValue : ∀ value, Eval Dsl.Pinned.source read caller squaresExpr value → value = .scalar squares)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (shares : SmallPower.Shares read squares)
    (checked : Invoke Dsl.Pinned.source read caller "log2_ceil_in_the_exponent"
      [xExpr, squaresExpr, .lit floor, .lit nbits] result) :
    ∃ log < 34, result = [.scalar (ofK (gpow log))] ∧ T ≤ 2 ^ log := by
  have expected : Dsl.Pinned.source.function "log2_ceil_in_the_exponent" = some Dsl.Pinned.function18 := by rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found params specialized source transfer _ resultLength =>
    cases Option.some.inj (found.symm.trans expected)
    rw [specialized_body caller xExpr squaresExpr floor nbits _ specialized] at source
    cases params with
    | runtime evaluated inputTransfer rest =>
      rw [xValue _ evaluated] at inputTransfer
      cases transfer_scalar read _ _ inputTransfer
      cases rest with
      | runtime evaluated inputTransfer rest =>
        rw [squaresValue _ evaluated] at inputTransfer
        cases transfer_scalar read _ _ inputTransfer
        obtain ⟨log, logBound, actualSame, upper⟩ := body_upper read _ squares T floor nbits _ totalBound
          (lookup_self ..)
          ((lookup_other _ "g_N" "g_squares" _ _ (by decide)).trans (lookup_self ..)) table shares source
        cases result with
        | nil => cases resultLength
        | cons value result =>
          cases result with
          | cons => cases resultLength
          | nil =>
            rw [actualSame] at transfer
            change List.Forall₂ _ [Shape.scalar] [(Value.scalar (ofK (gpow log)), value)] at transfer
            cases transfer with
            | cons first _ =>
              cases transfer_scalar read _ _ first
              exact ⟨log, logBound, rfl, upper⟩

end LeanVmSecurity.Recursion.GuestReader.LogCeil
