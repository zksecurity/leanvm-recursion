/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Counts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! The small-power helper reconstructs nine bounded hexadecimal digits from its actual table reads. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.SmallPower
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Every digit share has the value written by the exponent-table constructor at its exact offset. -/
def Shares (read : K → Option E) (squares : E) : Prop :=
  ∃ base : K, squares = ofK base ∧ ∀ j < 9, ∀ digit < 16,
    read (base * gpow (34 + 16 * j + digit)) = some (ofK (gpow (digit * 16 ^ j)))

/-- A different scalar binding preserves an original source local. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (integer : Option Nat)
    (different : name ≠ key) : lookup (bind env name value integer) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- A concrete scalar lookup fixes every evaluation of that variable. -/
private theorem scalar_value (ast : Ast) (read : K → Option E) (env : Env) (name : String)
    (value actual : E) (integer : Option Nat) (found : lookup env name = some ⟨.scalar value, integer⟩)
    (checked : Eval ast read env (.var name) (.scalar actual)) : actual = value := by
  exact Value.scalar.inj (variable_value ast read env name _ _ found checked)

/-- An actual indexed digit-share read agrees with the exact constructor table cell. -/
theorem share_read (read : K → Option E) (env : Env) (squares : E) (j digit : Nat)
    (tables : Shares read squares) (position : j < 9) (bounded : digit < 16)
    (found : lookup env "shares" = some ⟨.scalar (squares * ofK (gpow 34)), none⟩)
    (index : Expr) (offset : ∀ actual, Eval Pinned.source read env index (.scalar actual) →
      actual = ofK (gpow (16 * j + digit)))
    (value : E) (checked : Eval Pinned.source read env (.index (.var "shares") index) (.scalar value)) :
    value = ofK (gpow (digit * 16 ^ j)) := by
  obtain ⟨base, rfl, cells⟩ := tables
  cases checked with
  | stackIndex selected _ _ _ | arrayIndex selected _ _ =>
    have impossible := variable_value Pinned.source read env "shares" _ _ found selected
    cases impossible
  | heapIndex selected actual _ accessed =>
    have pointer := scalar_value Pinned.source read env "shares" _ _ none found selected
    subst pointer
    have sameIndex := offset _ actual
    cases sameIndex
    have address : ((ofK base * ofK (gpow 34)) * ofK (gpow (16 * j + digit))).limb 0 =
        base * gpow (34 + 16 * j + digit) := by
      rw [← ofK_mul, ← ofK_mul, limb_ofK]
      rw [mul_assoc, ← pow_add]
      exact congrArg (fun exponent : Nat => base * gpow exponent) (Nat.add_assoc 34 (16 * j) digit).symm
    rw [address] at accessed
    exact Option.some.inj (accessed.symm.trans (cells j position digit bounded))
  | intOnly _ shape =>
    obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- A digit's actual generator index is fixed by its checked local and literal nibble position. -/
theorem digit_index (read : K → Option E) (env : Env) (j digit : Nat) (position : j < 9)
    (found : lookup env "d" = some ⟨.scalar (ofK (gpow digit)), none⟩)
    (actual : E)
    (checked : Eval Pinned.source read env
      (.mul (.genPow (.mul (.lit 16) (.lit j))) (.var "d")) (.scalar actual)) :
    actual = ofK (gpow (16 * j + digit)) := by
  cases checked with
  | mul power selected =>
    have selectedSame := scalar_value Pinned.source read env "d" _ _ none found selected
    cases selectedSame
    cases power with
    | genPow computed _ =>
      have smallJ : j < 2 ^ 128 := by omega
      have smallProduct : 16 * j < 2 ^ 128 := by omega
      simp only [Dsl.integer, Dsl.bounded, show (16 : Nat) < 2 ^ 128 by decide, smallJ,
        ↓reduceIte] at computed
      change (if 16 * j < 2 ^ 128 then some (16 * j) else none) = some _ at computed
      rw [ite_eq_left smallProduct, Option.some.injEq] at computed
      cases computed
      rw [← ofK_mul, ← pow_add]
    | intOnly _ shape =>
      obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape
  | intOnly _ shape =>
    obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- The exact source digit body after substituting its static nibble position. -/
def iterationBody (j : Nat) : List Stmt :=
  [.let_ 746 "d" (.index (.var "digits") (.lit j)),
   .assertLt 747 (.var "d") (.const 16),
   .if_ 748 true (.lit j) (.lit 0)
     [.let_ 749 "rebuilt" (.index (.var "shares") (.var "d"))]
     [.let_ 751 "rebuilt" (.mul (.var "rebuilt")
       (.index (.var "shares") (.mul (.genPow (.mul (.lit 16) (.lit j))) (.var "d"))))] true]

/-- The decoded source unroll retains exactly the three original digit statements. -/
theorem iteration_body (j : Nat) :
    substituteBlock "j" (.lit j)
      (match Pinned.function17.body[3]? with | Option.some (Stmt.unroll _ _ _ _ body) => body | _ => []) =
      iterationBody j := by
  simp only [Pinned.function17, List.getElem?_cons_succ, List.getElem?_cons_zero,
    substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute, Bound.substitute,
    iterationBody]
  rfl

/-- A one-binding digit arm supplies its actual scalar evaluation and exact fall-through environment. -/
private theorem binding_result (read : K → Option E) (env : Env) (line : Nat) (expression : Expr)
    (notList : ∀ values, expression ≠ .listLit values) (out : Outcome)
    (checked : Block Pinned.source read env [.let_ line "rebuilt" expression] out) :
    ∃ value, Eval Pinned.source read env expression value ∧
      out = .next (Dsl.bind env "rebuilt" value (bindingInteger Pinned.source env expression)) := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases tail
    cases statement with
    | let_ _ evaluated => exact ⟨_, evaluated, rfl⟩
    | letList _ _ => exact False.elim (notList _ rfl)

/-- A checked scalar digit binding retains its value and every other source local. -/
private theorem scalar_binding (read : K → Option E) (env : Env) (line : Nat) (expression : Expr)
    (notList : ∀ values, expression ≠ .listLit values) (value : E)
    (evaluations : ∀ actual, Eval Pinned.source read env expression actual → actual = .scalar value)
    (out : Outcome) (checked : Block Pinned.source read env [.let_ line "rebuilt" expression] out) :
    ∃ after integer, out = .next after ∧ lookup after "rebuilt" = some ⟨.scalar value, integer⟩ ∧
      ∀ name, name ≠ "rebuilt" → lookup after name = lookup env name := by
  obtain ⟨actual, evaluated, outcome⟩ := binding_result read env line expression notList out checked
  have same := evaluations actual evaluated
  subst actual
  refine ⟨_, bindingInteger Pinned.source env expression, outcome, ?_, ?_⟩
  · simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
  · intro name different
    exact lookup_other env "rebuilt" name _ _ different.symm

/-- The first actual digit initializes the reconstructed exponent at its exact table value. -/
theorem first_digit (read : K → Option E) (env : Env) (squares : E) (digit : Nat)
    (tables : Shares read squares) (bounded : digit < 16)
    (shares : lookup env "shares" = some ⟨.scalar (squares * ofK (gpow 34)), none⟩)
    (found : lookup env "d" = some ⟨.scalar (ofK (gpow digit)), none⟩)
    (out : Outcome) (checked : Block Pinned.source read env
      [.let_ 749 "rebuilt" (.index (.var "shares") (.var "d"))] out) :
    ∃ after integer, out = .next after ∧ lookup after "rebuilt" = some ⟨.scalar (ofK (gpow digit)), integer⟩ ∧
      ∀ name, name ≠ "rebuilt" → lookup after name = lookup env name := by
  apply scalar_binding read env 749 _ (by intro values h; cases h) _ ?_ out checked
  intro value evaluated
  have scalar : ∃ actual, value = .scalar actual := by cases evaluated <;> exact ⟨_, rfl⟩
  obtain ⟨actual, rfl⟩ := scalar
  have same := share_read read env squares 0 digit tables (by decide) bounded shares (.var "d")
    (fun actual evaluated => by
      simpa only [Nat.mul_zero, Nat.zero_add] using scalar_value Pinned.source read env "d" _ actual none found evaluated)
    actual evaluated
  simpa only [Nat.pow_zero, Nat.mul_one] using congrArg Value.scalar same

/-- Each subsequent actual digit adds its bounded positional contribution to the reconstructed exponent. -/
theorem next_digit (read : K → Option E) (env : Env) (squares : E) (j digit total : Nat)
    (tables : Shares read squares) (position : j < 9) (bounded : digit < 16)
    (shares : lookup env "shares" = some ⟨.scalar (squares * ofK (gpow 34)), none⟩)
    (found : lookup env "d" = some ⟨.scalar (ofK (gpow digit)), none⟩)
    (integer : Option Nat) (previous : lookup env "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩)
    (out : Outcome) (checked : Block Pinned.source read env
      [.let_ 751 "rebuilt" (.mul (.var "rebuilt")
        (.index (.var "shares") (.mul (.genPow (.mul (.lit 16) (.lit j))) (.var "d"))))] out) :
    ∃ after integer, out = .next after ∧
      lookup after "rebuilt" = some ⟨.scalar (ofK (gpow (total + digit * 16 ^ j))), integer⟩ ∧
      ∀ name, name ≠ "rebuilt" → lookup after name = lookup env name := by
  apply scalar_binding read env 751 _ (by intro values h; cases h) _ ?_ out checked
  intro value evaluated
  cases evaluated with
  | mul old selected =>
    have oldSame := scalar_value Pinned.source read env "rebuilt" _ _ integer previous old
    have selectedSame := share_read read env squares j digit tables position bounded shares _
      (digit_index read env j digit position found) _ selected
    rw [oldSame, selectedSame, ← ofK_mul, ← pow_add]
  | intOnly _ shape =>
    obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- Literal loop positions retain their exact compile-time natural reading. -/
private theorem literal_integer (ast : Ast) (env : Env) (n : Nat) (small : n < 2 ^ 128) :
    Dsl.integer ast env (.lit n) = some n := by
  change (if n < 2 ^ 128 then some n else none) = some n
  exact ite_eq_left small

/-- The selected original digit arm establishes one more bounded positional digit. -/
theorem rebuild_branch (read : K → Option E) (env : Env) (squares : E) (j digit : Nat)
    (tables : Shares read squares) (position : j < 9) (bounded : digit < 16)
    (shares : lookup env "shares" = some ⟨.scalar (squares * ofK (gpow 34)), none⟩)
    (found : lookup env "d" = some ⟨.scalar (ofK (gpow digit)), none⟩)
    (previous : j ≠ 0 → ∃ total integer, total < 16 ^ j ∧
      lookup env "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩)
    (out : Outcome)
    (checked : Dsl.Statement Pinned.source read env
      (.if_ 748 true (.lit j) (.lit 0)
        [.let_ 749 "rebuilt" (.index (.var "shares") (.var "d"))]
        [.let_ 751 "rebuilt" (.mul (.var "rebuilt")
          (.index (.var "shares") (.mul (.genPow (.mul (.lit 16) (.lit j))) (.var "d"))))] true) out) :
    ∃ after total integer, total < 16 ^ (j + 1) ∧ out = .next after ∧
      lookup after "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩ ∧
      ∀ name, name ≠ "rebuilt" → lookup after name = lookup env name := by
  have jInteger := literal_integer Pinned.source env j (by omega)
  have zeroInteger := literal_integer Pinned.source env 0 (by decide)
  cases checked with
  | ifConst left right selected =>
    have leftSame := Option.some.inj (jInteger.symm.trans left)
    have rightSame := Option.some.inj (zeroInteger.symm.trans right)
    cases leftSame
    cases rightSame
    by_cases first : j = 0
    · subst j
      change Block Pinned.source read env [.let_ 749 "rebuilt" (.index (.var "shares") (.var "d"))] out at selected
      obtain ⟨after, integer, outcome, result, preserved⟩ := first_digit read env squares digit tables bounded shares found out selected
      exact ⟨after, digit, integer, by simpa only [Nat.zero_add, Nat.pow_one] using bounded,
        outcome, result, preserved⟩
    · have different : (j == 0) = false := beq_eq_false_iff_ne.mpr first
      simp only [different] at selected
      obtain ⟨total, integer, totalBound, result⟩ := previous first
      obtain ⟨after, nextInteger, outcome, result, preserved⟩ :=
        next_digit read env squares j digit total tables position bounded shares found integer result out selected
      have contribution := Nat.mul_le_mul_right (16 ^ j) (show digit ≤ 15 by omega)
      refine ⟨after, total + digit * 16 ^ j, nextInteger, ?_, outcome, result, preserved⟩
      rw [pow_succ]
      omega
  | ifFieldConst absent _ _ _ =>
    rcases absent with absent | absent
    · rw [jInteger] at absent; cases absent
    · rw [zeroInteger] at absent; cases absent

/-- A single source statement has exactly the outcome of its one-statement block. -/
private theorem single_statement (ast : Ast) (read : K → Option E) (env : Env) (statement : Stmt)
    (out : Outcome) (checked : Block ast read env [statement] out) : Dsl.Statement ast read env statement out := by
  cases checked with
  | returned statement => exact statement
  | next statement tail => cases tail; exact statement

/-- One original unroll iteration checks its digit and advances the bounded reconstruction invariant. -/
theorem iteration (read : K → Option E) (env : Env) (squares : E) (j : Nat)
    (tables : Shares read squares) (position : j < 9)
    (shares : lookup env "shares" = some ⟨.scalar (squares * ofK (gpow 34)), none⟩)
    (previous : j ≠ 0 → ∃ total integer, total < 16 ^ j ∧
      lookup env "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩)
    (out : Outcome) (checked : Block Pinned.source read env (iterationBody j) out) :
    ∃ after total integer, total < 16 ^ (j + 1) ∧ out = .next after ∧
      lookup after "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩ ∧
      ∀ name, name ≠ "rebuilt" → name ≠ "d" → lookup after name = lookup env name := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | @let_ _ _ _ _ value _ evaluated =>
      have digitInteger : bindingInteger Pinned.source env (.index (.var "digits") (.lit j)) = none := by
        simp only [bindingInteger, Dsl.integer, Dsl.bounded, show j < 2 ^ 128 by omega, ↓reduceIte]
        rfl
      rw [digitInteger] at tail
      cases tail with
      | returned assertion => cases assertion
      | next assertion tail =>
        cases assertion with
        | assertLt evaluated bounded =>
          rename_i digit
          have found : lookup (Dsl.bind env "d" value none) "d" = some ⟨value, none⟩ := by
            simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
          have same := variable_value Pinned.source read _ "d" _ _ found evaluated
          cases same
          have sharesNow : lookup (Dsl.bind env "d" (.scalar (ofK (gpow digit))) none) "shares" =
              some ⟨.scalar (squares * ofK (gpow 34)), none⟩ :=
            (lookup_other env "d" "shares" _ _ (by decide)).trans shares
          have previousNow : j ≠ 0 → ∃ total integer, total < 16 ^ j ∧
              lookup (Dsl.bind env "d" (.scalar (ofK (gpow digit))) none) "rebuilt" =
                some ⟨.scalar (ofK (gpow total)), integer⟩ := by
            intro nonzero
            obtain ⟨total, integer, bound, accessed⟩ := previous nonzero
            exact ⟨total, integer, bound, (lookup_other env "d" "rebuilt" _ _ (by decide)).trans accessed⟩
          obtain ⟨after, total, integer, bound, outcome, result, preserved⟩ :=
            rebuild_branch read _ squares j digit tables position bounded sharesNow found previousNow out
              (single_statement _ _ _ _ _ tail)
          refine ⟨after, total, integer, bound, outcome, result, ?_⟩
          intro name notRebuilt notDigit
          exact (preserved name notRebuilt).trans (lookup_other env "d" name _ _ notDigit.symm)

/-- The original helper's unroll body before substituting a digit position. -/
def digitBody : List Stmt :=
  match Pinned.function17.body[3]? with
  | Option.some (Stmt.unroll _ _ _ _ body) => body
  | _ => []

/-- All actual unroll steps preserve unrelated locals and reconstruct an exponent below two to the thirty-sixth. -/
theorem unroll_bound (read : K → Option E) (squares : E) (tables : Shares read squares)
    (env : Env) (lo : Nat) (position : lo ≤ 9)
    (shares : lookup env "shares" = some ⟨.scalar (squares * ofK (gpow 34)), none⟩)
    (previous : lo ≠ 0 → ∃ total integer, total < 16 ^ lo ∧
      lookup env "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩)
    (out : Outcome) (checked : Unroll Pinned.source read env "j" digitBody lo 9 out) :
    ∃ after total integer, total < 2 ^ 36 ∧ out = .next after ∧
      lookup after "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩ ∧
      ∀ name, name ≠ "rebuilt" → name ≠ "d" → lookup after name = lookup env name := by
  suffices bounded : ∀ count lo env out, 9 - lo = count → lo ≤ 9 →
      lookup env "shares" = some ⟨.scalar (squares * ofK (gpow 34)), none⟩ →
      (lo ≠ 0 → ∃ total integer, total < 16 ^ lo ∧
        lookup env "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩) →
      Unroll Pinned.source read env "j" digitBody lo 9 out →
      ∃ after total integer, total < 2 ^ 36 ∧ out = .next after ∧
        lookup after "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩ ∧
        ∀ name, name ≠ "rebuilt" → name ≠ "d" → lookup after name = lookup env name by
    exact bounded (9 - lo) lo env out rfl position shares previous checked
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro lo env out gap inside shares previous checked
    cases checked with
    | done =>
      obtain ⟨total, integer, bound, result⟩ := previous (by decide)
      exact ⟨env, total, integer, bound, rfl, result, fun _ _ _ => rfl⟩
    | step active body tail =>
      simp only [digitBody, iteration_body] at body
      obtain ⟨middle, total, integer, bound, outcome, result, preserved⟩ :=
        iteration read env squares lo tables active shares previous _ body
      cases outcome.symm
      have nextShares := (preserved "shares" (by decide) (by decide)).trans shares
      obtain ⟨after, total, integer, bound, outcome, result, tailPreserved⟩ :=
        ih (9 - (lo + 1)) (by omega) (lo + 1) _ out rfl (by omega) nextShares
          (fun _ => ⟨total, integer, bound, result⟩) tail
      exact ⟨after, total, integer, bound, outcome, result,
        fun name notRebuilt notDigit => (tailPreserved name notRebuilt notDigit).trans (preserved name notRebuilt notDigit)⟩
    | returned active body =>
      simp only [digitBody, iteration_body] at body
      obtain ⟨_, _, _, _, impossible, _, _⟩ :=
        iteration read env squares lo tables active shares previous _ body
      cases impossible

/-- The helper's exact zero-to-nine source unroll establishes its final bounded reconstruction. -/
theorem actual_unroll (read : K → Option E) (squares : E) (tables : Shares read squares)
    (env : Env) (shares : lookup env "shares" = some ⟨.scalar (squares * ofK (gpow 34)), none⟩)
    (out : Outcome) (checked : Dsl.Statement Pinned.source read env
      (.unroll 745 "j" (.lit 0) (.lit 9) digitBody) out) :
    ∃ after total integer, total < 2 ^ 36 ∧ out = .next after ∧
      lookup after "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩ ∧
      ∀ name, name ≠ "rebuilt" → name ≠ "d" → lookup after name = lookup env name := by
  cases checked with
  | unroll lo hi _ iterations =>
    change some 0 = some _ at lo
    change some 9 = some _ at hi
    cases lo
    cases hi
    exact unroll_bound read squares tables env 0 (by decide) shares (fun h => False.elim (h rfl)) out iterations

/-- A source advice call leaves its enclosing source environment intact. -/
private theorem call_tail (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (args : List Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block Pinned.source read env (.call line name args :: rest) out) :
    Block Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail => cases statement <;> exact tail

/-- A checked scalar initializer supplies its exact binding to the rest of the original source block. -/
private theorem scalar_let_tail (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (expression : Expr) (notList : ∀ values, expression ≠ .listLit values) (value : E)
    (evaluations : ∀ actual, Eval Pinned.source read env expression actual → actual = .scalar value)
    (integer : bindingInteger Pinned.source env expression = none) (rest : List Stmt) (out : Outcome)
    (checked : Block Pinned.source read env (.let_ line name expression :: rest) out) :
    Block Pinned.source read (Dsl.bind env name (.scalar value) none) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      have same := evaluations _ evaluated
      cases same
      rw [integer] at tail
      exact tail
    | letList _ _ => exact False.elim (notList _ rfl)

/-- The final source equality identifies the bounded reconstruction with the original input word. -/
private theorem finish_bound (read : K → Option E) (env : Env) (x : E) (total : Nat) (integer : Option Nat)
    (bounded : total < 2 ^ 36)
    (original : lookup env "x" = some ⟨.scalar x, none⟩)
    (rebuilt : lookup env "rebuilt" = some ⟨.scalar (ofK (gpow total)), integer⟩)
    (rest : List Stmt) (out : Outcome)
    (checked : Block Pinned.source read env (.assertEq 752 (.var "rebuilt") (.var "x") :: rest) out) :
    ∃ total, total < 2 ^ 36 ∧ x = ofK (gpow total) := by
  cases checked with
  | returned statement => cases statement
  | next statement _ =>
    cases statement with
    | assertEq left right same =>
      have leftSame := scalar_value Pinned.source read env "rebuilt" _ _ integer rebuilt left
      have rightSame := scalar_value Pinned.source read env "x" _ _ none original right
      exact ⟨total, bounded, rightSame.symm.trans (same.symm.trans leftSame)⟩

/-- Every actual complete small-power body proves its input is a generator power below two to the thirty-sixth. -/
theorem body_bound (read : K → Option E) (env : Env) (x squares : E)
    (original : lookup env "x" = some ⟨.scalar x, none⟩)
    (squaresRead : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (tables : Shares read squares) (out : Outcome)
    (checked : Block Pinned.source read env Pinned.function17.body out) :
    ∃ total, total < 2 ^ 36 ∧ x = ofK (gpow total) := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ allocated =>
      cases allocated with
      | stack =>
        rename_i digits
        let digitsEnv := Dsl.bind env "digits" (.buffer digits 9) none
        have originalDigits : lookup digitsEnv "x" = some ⟨.scalar x, none⟩ :=
          (lookup_other env "digits" "x" _ _ (by decide)).trans original
        have squaresDigits : lookup digitsEnv "g_squares" = some ⟨.scalar squares, none⟩ :=
          (lookup_other env "digits" "g_squares" _ _ (by decide)).trans squaresRead
        have hinted := call_tail read digitsEnv 743 _ _ _ out tail
        have evaluations : ∀ actual, Eval Pinned.source read digitsEnv
            (.mul (.var "g_squares") (.gpow 34)) actual → actual = .scalar (squares * ofK (gpow 34)) := by
          intro actual evaluated
          cases evaluated with
          | mul selected power =>
            have selectedSame := scalar_value Pinned.source read digitsEnv "g_squares" _ _ none squaresDigits selected
            cases power with
            | gpow => exact congrArg Value.scalar (congrArg (· * ofK (gpow 34)) selectedSame)
            | intOnly _ shape =>
              obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape
          | intOnly _ shape =>
            obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape
        have integer : bindingInteger Pinned.source digitsEnv (.mul (.var "g_squares") (.gpow 34)) = none := by
          simp only [bindingInteger, Dsl.integer, squaresDigits]
          rfl
        have unrolled := scalar_let_tail read digitsEnv 744 "shares" _ (by intro values h; cases h) _
          evaluations integer _ out hinted
        let sharesEnv := Dsl.bind digitsEnv "shares" (.scalar (squares * ofK (gpow 34))) none
        have shares : lookup sharesEnv "shares" = some ⟨.scalar (squares * ofK (gpow 34)), none⟩ := by
          simp only [sharesEnv, Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
        have originalShares : lookup sharesEnv "x" = some ⟨.scalar x, none⟩ :=
          (lookup_other digitsEnv "shares" "x" _ _ (by decide)).trans originalDigits
        cases unrolled with
        | returned statement =>
          obtain ⟨_, _, _, _, impossible, _, _⟩ := actual_unroll read squares tables sharesEnv shares _ statement
          cases impossible
        | next statement tail =>
          obtain ⟨after, total, integer, bounded, outcome, rebuilt, preserved⟩ :=
            actual_unroll read squares tables sharesEnv shares _ statement
          cases outcome.symm
          exact finish_bound read _ x total integer bounded
            ((preserved "x" (by decide) (by decide)).trans originalShares) rebuilt _ out tail
      | intOnly _ shape =>
        obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- Scalar ABI transfer retains the whole extension-field input without a pointer or canonicality assumption. -/
private theorem transfer_scalar (read : K → Option E) (actual : E) (formal : Value)
    (checked : Transfer read .scalar (.scalar actual) formal) : formal = .scalar actual := by
  cases formal with
  | scalar value => exact congrArg Value.scalar checked.symm
  | buffer | heapRun | array | keyword => cases checked

/-- The original small-power invocation enforces the reconstruction bound on its actual input argument. -/
theorem invoke_bound (read : K → Option E) (caller : Env) (xExpr squaresExpr : Expr) (x squares : E)
    (xValue : ∀ value, Eval Pinned.source read caller xExpr value → value = .scalar x)
    (squaresValue : ∀ value, Eval Pinned.source read caller squaresExpr value → value = .scalar squares)
    (tables : Shares read squares) (result : List Value)
    (checked : Invoke Pinned.source read caller "assert_small_g_power" [xExpr, squaresExpr] result) :
    ∃ total, total < 2 ^ 36 ∧ x = ofK (gpow total) := by
  have expected : Pinned.source.function "assert_small_g_power" = some Pinned.function17 := by rfl
  cases checked with
  | body found params specialized source _ _ _ | fallthrough found _ params specialized source =>
    have same := Option.some.inj (found.symm.trans expected)
    cases same
    change some Pinned.function17.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | runtime evaluated transfer rest =>
      rw [xValue _ evaluated] at transfer
      cases transfer_scalar read x _ transfer
      cases rest with
      | runtime evaluated transfer rest =>
        rw [squaresValue _ evaluated] at transfer
        cases transfer_scalar read squares _ transfer
        apply body_bound read _ x squares ?_ ?_ tables _ source
        · simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
        · rw [lookup_other _ "x" "g_squares" _ _ (by decide)]
          simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

end LeanVmSecurity.Recursion.GuestReader.SmallPower
