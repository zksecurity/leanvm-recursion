/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.SmallPower
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RankTable

/-! Digit-share contents follow from the original exponent-table stores on the identical source memory. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.DigitShares
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A constructor store fixes the complete address and value consumed by one digit lookup. -/
def Cell (read : K → Option E) (squares : E) (j digit : Nat) : Prop :=
  IsInK (squares * ofK (gpow (34 + 16 * j + digit))) ∧
  read ((squares * ofK (gpow (34 + 16 * j + digit))).limb 0) =
    some (ofK (gpow (digit * 16 ^ j)))

/-- Distinct constructor bindings preserve an existing lexical value. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (integer : Option Nat)
    (different : name ≠ key) : lookup (bind env name value integer) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- An original scalar variable has exactly its recorded source value. -/
private theorem scalar_value (read : K → Option E) (env : Env) (name : String)
    (value actual : E) (integer : Option Nat) (found : lookup env name = some ⟨.scalar value, integer⟩)
    (checked : Eval Pinned.source read env (.var name) (.scalar actual)) : actual = value := by
  exact Value.scalar.inj (variable_value Pinned.source read env name _ _ found checked)

/-- A successful static unroll composes its actual invariant transitions and every per-position fact. -/
private theorem collect (read : K → Option E) (counter : String) (body : List Stmt)
    (lo hi : Nat) (invariant : Nat → Env → Prop) (fact : Nat → Prop)
    (step : ∀ j, lo ≤ j → j < hi → ∀ env out, invariant j env →
      Block Pinned.source read env (substituteBlock counter (.lit j) body) out →
      ∃ after, out = .next after ∧ invariant (j + 1) after ∧ fact j)
    (env : Env) (initial : invariant lo env) (out : Outcome)
    (checked : Unroll Pinned.source read env counter body lo hi out) :
    ∃ after, out = .next after ∧ invariant hi after ∧ ∀ j, lo ≤ j → j < hi → fact j := by
  suffices general : ∀ count start env out, hi - start = count → lo ≤ start →
      invariant start env → Unroll Pinned.source read env counter body start hi out →
      ∃ after, out = .next after ∧ invariant hi after ∧ ∀ j, start ≤ j → j < hi → fact j by
    exact general (hi - lo) lo env out rfl (Nat.le_refl _) initial checked
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro start env out gap lower current checked
    cases checked with
    | done => exact ⟨_, rfl, current, fun j h h' => by omega⟩
    | returned active body =>
      obtain ⟨_, impossible, _⟩ := step start lower active env _ current body
      cases impossible
    | step active body tail =>
      obtain ⟨middle, same, advanced, first⟩ := step start lower active env _ current body
      cases same
      obtain ⟨after, outcome, final, facts⟩ := ih (hi - (start + 1)) (by omega)
        (start + 1) _ out rfl (by omega) advanced tail
      refine ⟨after, outcome, final, ?_⟩
      intro j bound inside
      by_cases same : j = start
      · simpa only [same] using first
      · exact facts j (by omega) inside

/-- The inner constructor loop retains its exact source store and share multiplication. -/
def innerBody (j : Nat) : List Stmt :=
  [.store 716 (.var "g_squares")
     (.genPow (.add (.add (.lit 34) (.mul (.lit 16) (.lit j))) (.var "u"))) (.var "share"),
   .let_ 717 "share" (.mul (.var "share") (.var "base"))]

/-- The original inner source loop has exactly the selected fixed-position body. -/
theorem inner_body (j : Nat) :
    substituteBlock "j" (.lit j)
      (match Pinned.function15.body[6]? with
      | some (Stmt.unroll _ _ _ _ [.let_ _ _ _, .unroll _ _ _ _ body, .let_ _ _ _]) => body
      | _ => []) = innerBody j := by
  simp only [Pinned.function15, List.getElem?_cons_succ, List.getElem?_cons_zero,
    substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute, innerBody]
  rfl

/-- Integer arithmetic in the exact constructor index computes its ordinary bounded exponent. -/
private theorem index_integer (env : Env) (j digit : Nat) (position : j < 9) (bounded : digit < 16) :
    integer Pinned.source env (.add (.add (.lit 34) (.mul (.lit 16) (.lit j))) (.lit digit)) =
      some (34 + 16 * j + digit) := by
  have jSmall : j < 2 ^ 128 := by omega
  have digitSmall : digit < 2 ^ 128 := by omega
  have productSmall : 16 * j < 2 ^ 128 := by omega
  have sumSmall : 34 + 16 * j < 2 ^ 128 := by omega
  have allSmall : 34 + 16 * j + digit < 2 ^ 128 := by omega
  simp only [integer, Dsl.bounded, show (34 : Nat) < 2 ^ 128 by decide,
    show (16 : Nat) < 2 ^ 128 by decide, jSmall, digitSmall, ↓reduceIte]
  change (((if 16 * j < 2 ^ 128 then some (16 * j) else none) >>= fun product =>
    if 34 + product < 2 ^ 128 then some (34 + product) else none) >>= fun first =>
    if first + digit < 2 ^ 128 then some (first + digit) else none) = some (34 + 16 * j + digit)
  rw [ite_eq_left productSmall]
  change ((if 34 + 16 * j < 2 ^ 128 then some (34 + 16 * j) else none) >>= fun first =>
    if first + digit < 2 ^ 128 then some (first + digit) else none) = some (34 + 16 * j + digit)
  rw [ite_eq_left sumSmall]
  change (if 34 + 16 * j + digit < 2 ^ 128 then some (34 + 16 * j + digit) else none) =
    some (34 + 16 * j + digit)
  rw [ite_eq_left allSmall]


/-- A constructor step writes the exact digit value before advancing its running share. -/
theorem inner_step (read : K → Option E) (env : Env) (squares : E) (j digit : Nat)
    (position : j < 9) (bounded : digit < 16)
    (pointer : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (base : lookup env "base" = some ⟨.scalar (ofK (gpow (16 ^ j))), none⟩)
    (share : lookup env "share" = some ⟨.scalar (ofK (gpow (digit * 16 ^ j))), none⟩)
    (out : Outcome)
    (checked : Block Pinned.source read env (substituteBlock "u" (.lit digit) (innerBody j)) out) :
    ∃ after, out = .next after ∧
      lookup after "g_squares" = some ⟨.scalar squares, none⟩ ∧
      lookup after "base" = some ⟨.scalar (ofK (gpow (16 ^ j))), none⟩ ∧
      lookup after "share" = some ⟨.scalar (ofK (gpow ((digit + 1) * 16 ^ j))), none⟩ ∧
      Cell read squares j digit := by
  have computed := index_integer env j digit position bounded
  simp only [innerBody, substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute] at checked
  change Block Pinned.source read env
    [.store 716 (.var "g_squares")
      (.genPow (.add (.add (.lit 34) (.mul (.lit 16) (.lit j))) (.lit digit))) (.var "share"),
     .let_ 717 "share" (.mul (.var "share") (.var "base"))] out at checked
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | storeStack _ selected _ _ _ =>
      have impossible := variable_value Pinned.source read env "g_squares" _ _ pointer selected
      cases impossible
    | storeHeap value selected offset inside accessed =>
      have pointerSame := scalar_value read env "g_squares" _ _ none pointer selected
      have valueSame := scalar_value read env "share" _ _ none share value
      cases pointerSame
      cases valueSame
      cases offset with
      | genPow actual _ =>
        have same := Option.some.inj (computed.symm.trans actual)
        cases same
        have cell : Cell read squares j digit := ⟨inside, accessed⟩
        cases tail with
        | returned statement => cases statement
        | next statement tail =>
          cases tail
          cases statement with
          | let_ _ evaluated =>
            cases evaluated with
            | mul left right =>
              have leftSame := scalar_value read env "share" _ _ none share left
              have rightSame := scalar_value read env "base" _ _ none base right
              cases leftSame
              cases rightSame
              have next : ofK (gpow (digit * 16 ^ j)) * ofK (gpow (16 ^ j)) =
                  ofK (gpow ((digit + 1) * 16 ^ j)) := by
                rw [← ofK_mul, ← pow_add, Nat.add_mul, Nat.one_mul]
              have noInteger : bindingInteger Pinned.source env (.mul (.var "share") (.var "base")) = none := by
                simp only [bindingInteger, integer, share, base]
                rfl
              rw [next, noInteger]
              refine ⟨_, rfl, ?_, ?_, ?_, cell⟩
              · exact (lookup_other env "share" "g_squares" _ _ (by decide)).trans pointer
              · exact (lookup_other env "share" "base" _ _ (by decide)).trans base
              · simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
            | intOnly _ shape =>
              obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape
      | intOnly _ shape =>
        obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- The complete sixteen-digit constructor unroll fixes every cell and its final running share. -/
theorem inner (read : K → Option E) (env : Env) (squares : E) (j : Nat) (position : j < 9)
    (pointer : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (base : lookup env "base" = some ⟨.scalar (ofK (gpow (16 ^ j))), none⟩)
    (share : lookup env "share" = some ⟨.scalar (ofK (gpow 0)), none⟩)
    (out : Outcome) (checked : Unroll Pinned.source read env "u" (innerBody j) 0 16 out) :
    ∃ after, out = .next after ∧
      lookup after "g_squares" = some ⟨.scalar squares, none⟩ ∧
      lookup after "base" = some ⟨.scalar (ofK (gpow (16 ^ j))), none⟩ ∧
      lookup after "share" = some ⟨.scalar (ofK (gpow (16 ^ (j + 1)))), none⟩ ∧
      ∀ digit < 16, Cell read squares j digit := by
  let invariant (digit : Nat) (env : Env) :=
    lookup env "g_squares" = some ⟨.scalar squares, none⟩ ∧
    lookup env "base" = some ⟨.scalar (ofK (gpow (16 ^ j))), none⟩ ∧
    lookup env "share" = some ⟨.scalar (ofK (gpow (digit * 16 ^ j))), none⟩
  have initial : invariant 0 env := ⟨pointer, base, by simpa only [Nat.zero_mul] using share⟩
  obtain ⟨after, outcome, final, facts⟩ := collect read "u" (innerBody j) 0 16 invariant
    (Cell read squares j) (fun digit _ bounded env out current source => by
      obtain ⟨after, outcome, pointer, base, share, fact⟩ :=
        inner_step read env squares j digit position bounded current.1 current.2.1 current.2.2 out source
      exact ⟨after, outcome, ⟨pointer, base, share⟩, fact⟩) env initial out checked
  refine ⟨after, outcome, final.1, final.2.1, ?_, fun digit bounded => facts digit (Nat.zero_le _) bounded⟩
  simpa only [pow_succ, Nat.mul_comm] using final.2.2

/-- The outer constructor unroll initializes one running share, writes its sixteen cells and advances the positional base. -/
def outerBody : List Stmt :=
  match Pinned.function15.body[6]? with
  | some (Stmt.unroll _ _ _ _ body) => body
  | _ => []

/-- The current original outer body has exactly its selected inner loop and final base copy. -/
theorem outer_body (j : Nat) : substituteBlock "j" (.lit j) outerBody =
    [.let_ 714 "share" (.gpow 0), .unroll 715 "u" (.lit 0) (.lit 16) (innerBody j),
     .let_ 718 "base" (.var "share")] := by
  simp only [outerBody, Pinned.function15, List.getElem?_cons_succ, List.getElem?_cons_zero,
    substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute, innerBody]
  rfl

/-- Each actual outer iteration establishes all sixteen original cells for its exact position. -/
theorem outer_step (read : K → Option E) (env : Env) (squares : E) (j : Nat) (position : j < 9)
    (pointer : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (base : lookup env "base" = some ⟨.scalar (ofK (gpow (16 ^ j))), none⟩)
    (out : Outcome) (checked : Block Pinned.source read env (substituteBlock "j" (.lit j) outerBody) out) :
    ∃ after, out = .next after ∧
      lookup after "g_squares" = some ⟨.scalar squares, none⟩ ∧
      lookup after "base" = some ⟨.scalar (ofK (gpow (16 ^ (j + 1)))), none⟩ ∧
      ∀ digit < 16, Cell read squares j digit := by
  rw [outer_body] at checked
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases evaluated with
      | gpow =>
        have noInteger : bindingInteger Pinned.source env (.gpow 0) = none := by rfl
        rw [noInteger] at tail
        let current := bind env "share" (.scalar (ofK (gpow 0))) none
        have pointerNow : lookup current "g_squares" = some ⟨.scalar squares, none⟩ :=
          (lookup_other env "share" "g_squares" _ _ (by decide)).trans pointer
        have baseNow : lookup current "base" = some ⟨.scalar (ofK (gpow (16 ^ j))), none⟩ :=
          (lookup_other env "share" "base" _ _ (by decide)).trans base
        have shareNow : lookup current "share" = some ⟨.scalar (ofK (gpow 0)), none⟩ := by
          simp only [current, Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
        have unrolled : ∀ out, Dsl.Statement Pinned.source read current
            (.unroll 715 "u" (.lit 0) (.lit 16) (innerBody j)) out →
            ∃ after, out = .next after ∧
              lookup after "g_squares" = some ⟨.scalar squares, none⟩ ∧
              lookup after "base" = some ⟨.scalar (ofK (gpow (16 ^ j))), none⟩ ∧
              lookup after "share" = some ⟨.scalar (ofK (gpow (16 ^ (j + 1)))), none⟩ ∧
              ∀ digit < 16, Cell read squares j digit := by
          intro out statement
          cases statement with
          | unroll lo hi _ source =>
            change some 0 = some _ at lo
            change some 16 = some _ at hi
            cases lo
            cases hi
            exact inner read current squares j position pointerNow baseNow shareNow out source
        cases tail with
        | returned statement =>
          obtain ⟨_, impossible, _⟩ := unrolled _ statement
          cases impossible
        | next statement tail =>
          obtain ⟨middle, same, pointer, _, share, cells⟩ := unrolled _ statement
          cases same
          cases tail with
          | returned statement => cases statement
          | next statement tail =>
            cases tail
            cases statement with
            | let_ _ evaluated =>
              have same := variable_value Pinned.source read _ "share" _ _ share evaluated
              cases same
              simp only [bindingInteger, integer, share]
              refine ⟨_, rfl, ?_, ?_, cells⟩
              · exact (lookup_other _ "base" "g_squares" _ _ (by decide)).trans pointer
              · simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
                rfl
      | intOnly _ shape =>
        obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- All nine actual constructor iterations establish every digit-share cell and preserve the same table pointer. -/
theorem outer (read : K → Option E) (env : Env) (squares : E)
    (pointer : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (base : lookup env "base" = some ⟨.scalar (ofK g), none⟩)
    (out : Outcome) (checked : Unroll Pinned.source read env "j" outerBody 0 9 out) :
    ∃ after, out = .next after ∧ lookup after "g_squares" = some ⟨.scalar squares, none⟩ ∧
      ∀ j < 9, ∀ digit < 16, Cell read squares j digit := by
  let invariant (j : Nat) (env : Env) :=
    lookup env "g_squares" = some ⟨.scalar squares, none⟩ ∧
    lookup env "base" = some ⟨.scalar (ofK (gpow (16 ^ j))), none⟩
  have initial : invariant 0 env := ⟨pointer, by simpa only [pow_zero, pow_one] using base⟩
  obtain ⟨after, outcome, final, facts⟩ := collect read "j" outerBody 0 9 invariant
    (fun j => ∀ digit < 16, Cell read squares j digit)
    (fun j _ position env out current source => by
      obtain ⟨after, outcome, pointer, base, facts⟩ :=
        outer_step read env squares j position current.1 current.2 out source
      exact ⟨after, outcome, ⟨pointer, base⟩, facts⟩) env initial out checked
  exact ⟨after, outcome, final.1, fun j bounded => facts j (Nat.zero_le _) bounded⟩

/-- Successful constructor writes give the complete share-table premise, including the actual base-field pointer. -/
theorem shares_of_cells (read : K → Option E) (squares : E)
    (cells : ∀ j < 9, ∀ digit < 16, Cell read squares j digit) : SmallPower.Shares read squares := by
  have inside := (cells 0 (by decide) 0 (by decide)).1
  simp only [Nat.mul_zero, Nat.add_zero] at inside
  obtain ⟨address, scaled⟩ := (isInK_iff _).mp inside
  have nonzero : ofK (gpow 34) ≠ 0 := by
    intro zero
    exact gpow_ne_zero 34 (ofK_injective zero)
  have quotient : ofK (address / gpow 34) * ofK (gpow 34) = ofK address := by
    rw [← ofK_mul, div_mul_cancel₀ _ (gpow_ne_zero 34)]
  have same : squares = ofK (address / gpow 34) := mul_right_cancel₀ nonzero (scaled.trans quotient.symm)
  refine ⟨address / gpow 34, same, ?_⟩
  intro j position digit bounded
  have accessed := (cells j position digit bounded).2
  rw [same, ← ofK_mul] at accessed
  change read (address / gpow 34 * gpow (34 + 16 * j + digit)) = _ at accessed
  exact accessed

/-- An actual source store falls through without changing the lexical environment. -/
private theorem store_block (read : K → Option E) (env : Env) (line : Nat) (a i e : Expr)
    (out : Outcome) (checked : Block Pinned.source read env [.store line a i e] out) : out = .next env := by
  cases checked with
  | returned statement => cases statement
  | next statement tail => cases statement <;> cases tail <;> rfl

/-- A static loop consisting only of stores leaves every lexical binding unchanged. -/
private theorem store_loop (read : K → Option E) (env : Env) (line : Nat) (counter : String)
    (lo hi : Expr) (storeLine : Nat) (a i e : Expr) (out : Outcome)
    (checked : Dsl.Statement Pinned.source read env
      (.unroll line counter lo hi [.store storeLine a i e]) out) : out = .next env := by
  cases checked with
  | @unroll _ _ _ _ _ l h _ _ _ _ _ source =>
    obtain ⟨after, outcome, same, _⟩ := collect read counter [.store storeLine a i e] l h
      (fun _ current => current = env) (fun _ => True) (fun j _ _ current result same checked => by
        simp only [substituteBlock, Stmt.substitute, Stmt.binds] at checked
        exact ⟨current, store_block read current _ _ _ _ _ checked, by simp only [same], True.intro⟩)
      env rfl out source
    exact outcome.trans (congrArg Outcome.next same)

/-- A one-binding initializer cannot return and preserves a differently named table pointer. -/
private theorem let_preserves (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (expression : Expr) (different : name ≠ "g_squares") (out : Outcome)
    (checked : Dsl.Statement Pinned.source read env (.let_ line name expression) out) :
    ∃ after, out = .next after ∧ lookup after "g_squares" = lookup env "g_squares" := by
  cases checked with
  | let_ => exact ⟨_, rfl, lookup_other env name "g_squares" _ _ different⟩
  | letList => exact ⟨_, rfl, lookup_other env name "g_squares" _ _ different⟩

/-- The first squaring unroll changes only its running value and retains the same table pointer. -/
private theorem square_loop (read : K → Option E) (env : Env) (out : Outcome)
    (checked : Dsl.Statement Pinned.source read env Pinned.function15.body[2] out) :
    ∃ after, out = .next after ∧ lookup after "g_squares" = lookup env "g_squares" := by
  change Dsl.Statement Pinned.source read env
    (.unroll 702 "j" (.lit 0) (.lit 34)
      [.store 703 (.var "g_squares") (.genPow (.var "j")) (.var "sq_run"),
       .let_ 704 "sq_run" (.mul (.var "sq_run") (.var "sq_run"))]) out at checked
  cases checked with
  | @unroll _ _ _ _ _ l h _ _ _ _ _ source =>
    obtain ⟨after, outcome, final, _⟩ := collect read "j"
      [.store 703 (.var "g_squares") (.genPow (.var "j")) (.var "sq_run"),
       .let_ 704 "sq_run" (.mul (.var "sq_run") (.var "sq_run"))] l h
      (fun _ current => lookup current "g_squares" = lookup env "g_squares") (fun _ => True)
      (fun j _ _ current out same checked => by
        simp only [substituteBlock, Stmt.substitute, Stmt.binds] at checked
        cases checked with
        | returned statement => cases statement
        | next statement tail =>
          cases statement <;>
            cases tail with
            | returned statement =>
              obtain ⟨_, impossible, _⟩ := let_preserves read current _ "sq_run" _ (by decide) _ statement
              cases impossible
            | next statement tail =>
              obtain ⟨after, outcome, kept⟩ := let_preserves read current _ "sq_run" _ (by decide) _ statement
              cases outcome
              cases tail
              exact ⟨_, rfl, kept.trans same, True.intro⟩)
      env rfl out source
    exact ⟨after, outcome, final⟩

/-- The side-label nested unroll performs only stores and retains the same table pointer. -/
private theorem side_loop (read : K → Option E) (env : Env) (out : Outcome)
    (checked : Dsl.Statement Pinned.source read env Pinned.function15.body[4] out) : out = .next env := by
  change Dsl.Statement Pinned.source read env
    (.unroll 709 "s" (.lit 0) (.lit 3)
      [.unroll 710 "gi" (.index (.var "SIDE_GROUP_START") (.var "s"))
        (.index (.var "SIDE_GROUP_START") (.add (.var "s") (.lit 1)))
        [.store 711 (.var "g_squares") (.genPow (.add (.lit 212) (.var "gi"))) (.var "s")]]) out at checked
  cases checked with
  | @unroll _ _ _ _ _ l h _ _ _ _ _ source =>
    obtain ⟨after, outcome, same, _⟩ := collect read "s"
      [.unroll 710 "gi" (.index (.var "SIDE_GROUP_START") (.var "s"))
        (.index (.var "SIDE_GROUP_START") (.add (.var "s") (.lit 1)))
        [.store 711 (.var "g_squares") (.genPow (.add (.lit 212) (.var "gi"))) (.var "s")]] l h
      (fun _ current => current = env) (fun _ => True) (fun j _ _ current out same checked => by
        simp only [substituteBlock, Stmt.substitute, Stmt.binds] at checked
        cases checked with
        | returned statement =>
          have impossible := store_loop read current _ _ _ _ _ _ _ _ _ statement
          cases impossible
        | next statement tail =>
          have outcome := store_loop read current _ _ _ _ _ _ _ _ _ statement
          cases outcome
          cases tail
          exact ⟨_, rfl, same, True.intro⟩) env rfl out source
    exact outcome.trans (congrArg Outcome.next same)

/-- A nonreturning original prefix statement exposes its actual continuation without any successful-decoding premise. -/
private theorem prefix_tail (read : K → Option E) (env : Env) (statement : Stmt) (rest : List Stmt)
    (out : Outcome)
    (falls : ∀ out, Dsl.Statement Pinned.source read env statement out →
      ∃ after, out = .next after ∧ lookup after "g_squares" = lookup env "g_squares")
    (checked : Block Pinned.source read env (statement :: rest) out) :
    ∃ after, lookup after "g_squares" = lookup env "g_squares" ∧ Block Pinned.source read after rest out := by
  cases checked with
  | returned statement =>
    obtain ⟨_, impossible, _⟩ := falls _ statement
    cases impossible
  | next statement tail =>
    obtain ⟨after, outcome, same⟩ := falls _ statement
    cases outcome
    exact ⟨_, same, tail⟩

/-- The exact original constructor prefix reaches the digit unroll with its actual scalar table pointer. -/
private theorem constructor_prefix (read : K → Option E) (env : Env) (out : Outcome)
    (checked : Block Pinned.source read env Pinned.function15.body out) :
    ∃ squares after, lookup after "g_squares" = some ⟨.scalar squares, none⟩ ∧
      Block Pinned.source read after (Pinned.function15.body.drop 5) out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases evaluated with
      | heap =>
        rename_i squares
        have noInteger : bindingInteger Pinned.source env (.heapBuf 236) = none := by rfl
        rw [noInteger] at tail
        have pointer : lookup (bind env "g_squares" (.scalar squares) none) "g_squares" =
            some ⟨.scalar squares, none⟩ := by
          simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
        obtain ⟨after, same, tail⟩ := prefix_tail read _ _ _ out
          (fun out statement => let_preserves read _ 701 "sq_run" .gen (by decide) out statement) tail
        have pointer := same.trans pointer
        obtain ⟨after, same, tail⟩ := prefix_tail read after _ _ out
          (fun out statement => square_loop read _ out statement) tail
        have pointer := same.trans pointer
        obtain ⟨after, same, tail⟩ := prefix_tail read after _ _ out
          (fun out statement => ⟨_, store_loop read _ _ _ _ _ _ _ _ _ out statement, rfl⟩) tail
        have pointer := same.trans pointer
        obtain ⟨after, same, tail⟩ := prefix_tail read after _ _ out
          (fun out statement => ⟨_, side_loop read _ out statement, rfl⟩) tail
        exact ⟨squares, after, same.trans pointer, tail⟩
      | intOnly _ shape =>
        obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- The complete original exponent-table body returns the identical pointer whose 144 digit cells it actually writes. -/
theorem body_shares (read : K → Option E) (env : Env) (out : Outcome)
    (checked : Block Pinned.source read env Pinned.function15.body out) :
    ∃ squares, out = .returned [.scalar squares] ∧ SmallPower.Shares read squares := by
  obtain ⟨squares, env, pointer, source⟩ := constructor_prefix read env out checked
  change Block Pinned.source read env
    [.let_ 712 "base" .gen, .unroll 713 "j" (.lit 0) (.lit 9) outerBody,
     .return_ 719 [.var "g_squares"]] out at source
  cases source with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases evaluated with
      | gen =>
        have noInteger : bindingInteger Pinned.source env .gen = none := by rfl
        rw [noInteger] at tail
        let current := bind env "base" (.scalar (ofK g)) none
        have pointerNow : lookup current "g_squares" = some ⟨.scalar squares, none⟩ :=
          (lookup_other env "base" "g_squares" _ _ (by decide)).trans pointer
        have baseNow : lookup current "base" = some ⟨.scalar (ofK g), none⟩ := by
          simp only [current, Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
        have unrolled : ∀ out, Dsl.Statement Pinned.source read current
            (.unroll 713 "j" (.lit 0) (.lit 9) outerBody) out →
            ∃ after, out = .next after ∧ lookup after "g_squares" = some ⟨.scalar squares, none⟩ ∧
              SmallPower.Shares read squares := by
          intro out statement
          cases statement with
          | unroll lo hi _ source =>
            change some 0 = some _ at lo
            change some 9 = some _ at hi
            cases lo
            cases hi
            obtain ⟨after, outcome, pointer, cells⟩ := outer read current squares pointerNow baseNow out source
            exact ⟨after, outcome, pointer, shares_of_cells read squares cells⟩
        cases tail with
        | returned statement =>
          obtain ⟨_, impossible, _⟩ := unrolled _ statement
          cases impossible
        | next statement tail =>
          obtain ⟨after, same, pointer, cells⟩ := unrolled _ statement
          cases same
          cases tail with
          | next statement _ => cases statement
          | returned statement =>
            cases statement with
            | return_ args =>
              cases args with
              | cons selected rest =>
                cases rest
                have same := variable_value Pinned.source read _ "g_squares" _ _ pointer selected
                cases same
                exact ⟨squares, rfl, cells⟩
      | intOnly _ shape =>
        obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- A scalar return transfer preserves the constructor's exact advised pointer. -/
private theorem transfer_scalar (read : K → Option E) (actual : E) (formal : Value)
    (checked : Transfer read .scalar (.scalar actual) formal) : formal = .scalar actual := by
  cases formal with
  | scalar value => exact congrArg Value.scalar checked.symm
  | buffer | heapRun | array | keyword => cases checked

/-- An actual invocation of the original constructor establishes the share contents at its exact returned pointer. -/
theorem invoke_shares (read : K → Option E) (caller : Env) (result : List Value)
    (checked : Invoke Pinned.source read caller "exponent_tables" [] result) :
    ∃ squares, result = [.scalar squares] ∧ SmallPower.Shares read squares := by
  have expected : Pinned.source.function "exponent_tables" = some Pinned.function15 := by rfl
  cases checked with
  | fallthrough found empty _ specialized source =>
    have same := Option.some.inj (found.symm.trans expected)
    cases same
    cases empty
  | body found params specialized source transfer _ resultLength =>
    have same := Option.some.inj (found.symm.trans expected)
    cases same
    change some Pinned.function15.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    obtain ⟨squares, same, cells⟩ := body_shares read _ _ source
    cases same
    change result.length = 1 at resultLength
    cases result with
    | nil => cases resultLength
    | cons value rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa only [List.length_cons] using Nat.succ.inj resultLength)
      subst rest
      change List.Forall₂ (fun shape values => Transfer read shape values.1 values.2)
        [.scalar] [(.scalar squares, value)] at transfer
      cases transfer with
      | cons checked _ =>
        have same := transfer_scalar read squares value checked
        cases same
        exact ⟨squares, rfl, cells⟩

/-- Exact shared-table contract equations establish the same table premise as the original constructor writes. -/
theorem shares_of_equations (read : K → Option E) (squares : E)
    (tables : ∀ equation ∈ RankTable.equations (.constant squares), equation.Holds read 1) :
    SmallPower.Shares read squares := by
  have access : ∀ j < 9, ∀ digit < 16,
      (Term.load (.constant squares) (gpow (34 + 16 * j + digit))).eval read 1 =
        some (ofK (gpow (digit * 16 ^ j))) := by
    intro j position digit bounded
    obtain ⟨value, accessed, literal⟩ := tables _ (RankTable.share_mem _ j digit position bounded)
    have same := Option.some.inj literal
    exact same ▸ accessed
  have first := access 0 (by decide) 0 (by decide)
  change ((guard (IsInK squares) : Option Unit) >>= fun _ =>
    read (squares.limb 0 * gpow (34 + 16 * 0 + 0))) = _ at first
  have inside : IsInK squares := by
    by_contra absent
    simp only [guard, absent, ↓reduceIte] at first
    contradiction
  obtain ⟨base, rfl⟩ := (isInK_iff _).mp inside
  refine ⟨base, rfl, ?_⟩
  intro j position digit bounded
  have accessed := access j position digit bounded
  have allowed : (guard (IsInK (ofK base)) : Option Unit) = some () := by
    simp only [guard, inside, ↓reduceIte, pure]
  change ((guard (IsInK (ofK base)) : Option Unit) >>= fun _ =>
    read ((ofK base).limb 0 * gpow (34 + 16 * j + digit))) = _ at accessed
  rw [allowed] at accessed
  change read (base * gpow (34 + 16 * j + digit)) = _ at accessed
  exact accessed

end LeanVmSecurity.Recursion.GuestReader.DigitShares
