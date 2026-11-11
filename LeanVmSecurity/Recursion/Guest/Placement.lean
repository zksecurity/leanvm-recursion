/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Counts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RankTable
public import Mathlib.Algebra.BigOperators.Fin

/-! The placement helper's fixed-memory stores certify a permutation and its positive column sizes. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.Placement
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl
open scoped BigOperators

/-- The source kappa cell used by each of the nine structural column groups. -/
def sourceIndex : Fin 9 → Nat := ![1, 0, 7, 2, 3, 4, 5, 6, 7]

/-- The fixed exponent adjustment for each structural column group. -/
def adjustment : Fin 9 → Nat := ![0, 19, 6, 0, 0, 0, 0, 0, 0]

/-- The number of columns in each structural group. -/
def width : Fin 9 → Nat := ![4, 1, 1, 15, 15, 8, 15, 14, 26]

/-- Every structural group contributes at least one column and at most twenty-six. -/
theorem width_bounds (j : Fin 9) : 0 < width j ∧ width j ≤ 26 := by
  fin_cases j <;> decide

/-- The nine structural groups contain exactly ninety-nine columns. -/
theorem sum_width : ∑ j, width j = 99 := by decide

/-- The complete column size, counted in ordinary natural exponents. -/
def total (ks : Fin 9 → Fin 34) : Nat := ∑ j, width j * 2 ^ (ks j).val

/-- Each structural column fits in the total, which is strictly below ninety-nine times the dimension bound. -/
theorem total_bounds (ks : Fin 9 → Fin 34) :
    total ks < 99 * 2 ^ 34 ∧ ∀ j, 2 ^ (ks j).val ≤ total ks := by
  have termBound (j : Fin 9) : width j * 2 ^ (ks j).val < width j * 2 ^ 34 :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (ks j).isLt) (width_bounds j).1
  constructor
  · have bound := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      Finset.univ_nonempty (fun j _ => termBound j)
    simpa only [total, ← Finset.sum_mul, sum_width] using bound
  · intro j
    exact (Nat.le_mul_of_pos_left _ (width_bounds j).1).trans
      (Finset.single_le_sum (f := fun j => width j * 2 ^ (ks j).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

/-- Running totals use the actual advised order, even before its distinctness is proved. -/
def prefixTotal (ks : Fin 9 → Fin 34) (order : Fin 9 → Fin 9) (n : Nat) : Nat :=
  ∑ r ∈ Finset.range n, width (order ⟨r % 9, Nat.mod_lt _ (by decide)⟩) *
    2 ^ (ks (order ⟨r % 9, Nat.mod_lt _ (by decide)⟩)).val

/-- Every short advised prefix is too small to wrap around the generator order. -/
theorem prefix_bound (ks : Fin 9 → Fin 34) (order : Fin 9 → Fin 9) (n : Nat) (bound : n ≤ 9) :
    prefixTotal ks order n < 2 ^ 64 - 1 := by
  have terms (r : Nat) : width (order ⟨r % 9, Nat.mod_lt _ (by decide)⟩) *
      2 ^ (ks (order ⟨r % 9, Nat.mod_lt _ (by decide)⟩)).val ≤ 26 * 2 ^ 33 :=
    Nat.mul_le_mul (width_bounds _).2 (Nat.pow_le_pow_right (by decide) (by omega))
  have sumBound := Finset.sum_le_sum (s := Finset.range n) (fun r _ => terms r)
  simp only [prefixTotal, Finset.sum_const, Finset.card_range, smul_eq_mul] at sumBound ⊢
  have scaled := Nat.mul_le_mul_right (26 * 2 ^ 33) bound
  omega

/-- Positive group sizes make all running totals strictly increasing. -/
theorem prefix_strict (ks : Fin 9 → Fin 34) (order : Fin 9 → Fin 9) :
    StrictMono (prefixTotal ks order) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [prefixTotal, Finset.sum_range_succ]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (width_bounds _).1 (Nat.two_pow_pos _))

/-- Two stores to one fixed group-base cell force equal ranks, because their bounded totals cannot coincide. -/
theorem order_injective (read : K → Option E) (base : E)
    (ks : Fin 9 → Fin 34) (order : Fin 9 → Fin 9)
    (stores : ∀ r : Fin 9, read ((base * ofK (gpow (order r).val)).limb 0) =
      some (ofK (gpow (prefixTotal ks order r.val)))) : Function.Injective order := by
  intro a b same
  have equal := (stores a).symm.trans (by simpa only [same] using stores b)
  have exponents := gpow_injOn (prefix_bound ks order a.val (by omega))
    (prefix_bound ks order b.val (by omega)) (ofK_injective (Option.some.inj equal))
  exact Fin.ext ((prefix_strict ks order).injective exponents)

/-- The actual bounded advice and fixed stores define a permutation of all nine groups. -/
noncomputable def permutation (read : K → Option E) (base : E)
    (ks : Fin 9 → Fin 34) (order : Fin 9 → Fin 9)
    (stores : ∀ r : Fin 9, read ((base * ofK (gpow (order r).val)).limb 0) =
      some (ofK (gpow (prefixTotal ks order r.val)))) : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective order ((Finite.injective_iff_bijective).mp (order_injective read base ks order stores))

/-- Reordering the positive groups leaves their exact total unchanged. -/
theorem prefix_permutation (ks : Fin 9 → Fin 34) (order : Equiv.Perm (Fin 9)) :
    prefixTotal ks order 9 = total ks := by
  rw [prefixTotal, ← Fin.sum_univ_eq_sum_range]
  simp only [Nat.mod_eq_of_lt (Fin.isLt _)]
  exact Equiv.sum_comp order (fun j => width j * 2 ^ (ks j).val)


/-- The symbolic structural kappa uses the exact caller pointer and fixed adjustment. -/
def kappa (base : E) (j : Fin 9) : Term :=
  .mul (.load (.constant base) (gpow (sourceIndex j))) (.constant (ofK (gpow (adjustment j))))

/-- A local binding preserves every other lexical name. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- The most recent binding supplies its exact value and integer metadata. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- A non-list binding exposes its actual evaluated value and continuation. -/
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

/-- A store exposes its exact constraint and leaves lexical bindings unchanged. -/
private theorem store_tail (read : K → Option E) (env : Env) (line : Nat)
    (buffer index value : Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.store line buffer index value :: rest) out) :
    Dsl.Statement Dsl.Pinned.source read env (.store line buffer index value) (.next env) ∧
      Block Dsl.Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | storeStack a b c d e => exact ⟨.storeStack a b c d e, tail⟩
    | storeHeap a b c d e => exact ⟨.storeHeap a b c d e, tail⟩

/-- An actual bounded exponent assertion exposes the bounded natural witness. -/
private theorem assert_tail (read : K → Option E) (env : Env) (line bound : Nat)
    (expr : Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.assertLt line expr (.const bound) :: rest) out) :
    ∃ k, k < bound ∧ Eval Dsl.Pinned.source read env expr (.scalar (ofK (gpow k))) ∧
      Block Dsl.Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | assertLt evaluated less => exact ⟨_, less, evaluated, tail⟩

/-- Literal integer readings depend only on their bounded numeric value. -/
private theorem integer_lit (env : Env) (n : Nat) (bound : n < 2 ^ 128) :
    integer Dsl.Pinned.source env (.lit n) = some n := by
  simp only [integer, Dsl.bounded, bound, ↓reduceIte]

/-- A fixed generator expression has its prescribed scalar value. -/
private theorem eval_gpow (read : K → Option E) (env : Env) (n : Nat) (v : Value)
    (evaluated : Eval Dsl.Pinned.source read env (.gpow n) v) : v = .scalar (ofK (gpow n)) := by
  cases evaluated with
  | gpow => rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A computed generator expression retains the exact static exponent. -/
private theorem eval_genPow (read : K → Option E) (env : Env) (expr : Expr) (n : Nat) (v : Value)
    (number : integer Dsl.Pinned.source env expr = some n)
    (evaluated : Eval Dsl.Pinned.source read env (.genPow expr) v) : v = .scalar (ofK (gpow n)) := by
  cases evaluated with
  | genPow actual _ => cases Option.some.inj (actual.symm.trans number); rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Multiplication exposes both evaluated scalar operands. -/
private theorem eval_mul (read : K → Option E) (env : Env) (a b : Expr) (v : Value)
    (evaluated : Eval Dsl.Pinned.source read env (.mul a b) v) :
    ∃ x y, v = .scalar (x * y) ∧ Eval Dsl.Pinned.source read env a (.scalar x) ∧
      Eval Dsl.Pinned.source read env b (.scalar y) := by
  cases evaluated with
  | mul left right => exact ⟨_, _, rfl, left, right⟩
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- An indexed scalar pointer reads the actual product address. -/
private theorem heap_read (read : K → Option E) (env : Env) (name : String)
    (binding : Binding) (pointer : E) (index : Expr) (value : E)
    (found : lookup env name = some binding) (scalar : binding.value = .scalar pointer)
    (evaluated : Eval Dsl.Pinned.source read env (.index (.var name) index) (.scalar value)) :
    ∃ offset, Eval Dsl.Pinned.source read env index (.scalar offset) ∧
      IsInK (pointer * offset) ∧ read ((pointer * offset).limb 0) = some value := by
  cases evaluated with
  | heapIndex selected offset address accessed =>
    have same := (variable_value _ _ _ _ _ _ found selected).trans scalar
    cases Value.scalar.inj same
    exact ⟨_, offset, address, accessed⟩
  | stackIndex selected _ _ _ | arrayIndex selected _ _ =>
    have same := (variable_value _ _ _ _ _ _ found selected).trans scalar
    cases same
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A scalar heap destination retains its actual value and physical address constraint. -/
private theorem heap_store (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (binding : Binding) (pointer : E) (index expr : Expr)
    (found : lookup env name = some binding) (scalar : binding.value = .scalar pointer)
    (checked : Dsl.Statement Dsl.Pinned.source read env (.store line (.var name) index expr) (.next env)) :
    ∃ value offset, Eval Dsl.Pinned.source read env expr (.scalar value) ∧
      Eval Dsl.Pinned.source read env index (.scalar offset) ∧
      IsInK (pointer * offset) ∧ read ((pointer * offset).limb 0) = some value := by
  cases checked with
  | storeHeap value selected offset address accessed =>
    have same := (variable_value _ _ _ _ _ _ found selected).trans scalar
    cases Value.scalar.inj same
    exact ⟨_, _, value, offset, address, accessed⟩
  | storeStack _ selected _ _ _ =>
    have same := (variable_value _ _ _ _ _ _ found selected).trans scalar
    cases same


/-- A collection of lexical bindings survives a source fragment unchanged. -/
private def Keeps (before after : Env) (names : List String) : Prop :=
  ∀ name ∈ names, lookup after name = lookup before name

/-- A finite source unroll collects each actual iteration's consequence and preserved bindings. -/
private theorem unroll_collect (read : K → Option E) (counter : String) (body : List Stmt)
    (names : List String) (P : Nat → Prop) (entry : Env) (lo hi : Nat) (out : Outcome)
    (step : ∀ i, lo ≤ i → i < hi → ∀ env result, Keeps entry env names →
      Block Dsl.Pinned.source read env (substituteBlock counter (.lit i) body) result →
      ∃ after, result = .next after ∧ Keeps env after names ∧ P i)
    (checked : Unroll Dsl.Pinned.source read entry counter body lo hi out) :
    ∃ after, out = .next after ∧ Keeps entry after names ∧ ∀ i, lo ≤ i → i < hi → P i := by
  suffices general : ∀ count start env result, hi - start = count → lo ≤ start →
      Keeps entry env names → Unroll Dsl.Pinned.source read env counter body start hi result →
      ∃ after, result = .next after ∧ Keeps env after names ∧
        ∀ i, start ≤ i → i < hi → P i by
    exact general (hi - lo) lo entry out rfl (Nat.le_refl _) (fun _ _ => rfl) checked
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro start env result gap lower keep checked
    cases checked with
    | done => exact ⟨_, rfl, (fun _ _ => rfl), fun i h h' => (by omega)⟩
    | returned active body =>
      obtain ⟨_, impossible, _⟩ := step start lower active env _ keep body
      cases impossible
    | step active body tail =>
      obtain ⟨middle, same, firstKeep, fact⟩ := step start lower active env _ keep body
      cases same
      obtain ⟨after, outcome, restKeep, facts⟩ := ih (hi - (start + 1)) (by omega)
        (start + 1) _ result rfl (by omega)
        (fun name mem => (firstKeep name mem).trans (keep name mem)) tail
      refine ⟨after, outcome, fun name mem => (restKeep name mem).trans (firstKeep name mem), ?_⟩
      intro i bound inside
      by_cases equal : i = start
      · simpa only [equal] using fact
      · exact facts i (by omega) inside

/-- The exact source body copies all eight caller kappa cells into its stack buffer. -/
private def copyBody : List Stmt :=
  match Dsl.Pinned.function73.body[1]? with
  | Option.some (Stmt.unroll _ _ _ _ body) => body
  | _ => []

/-- One source copy binds the caller's physical read to the same stack cell. -/
private theorem copy_step (read : K → Option E) (env : Env) (base : K) (pointer : E)
    (i : Nat) (inside : i < 8) (out : Outcome)
    (buffer : lookup env "kb" = some ⟨.buffer base 8, none⟩)
    (parameter : lookup env "kappa_base" = some ⟨.scalar pointer, none⟩)
    (checked : Block Dsl.Pinned.source read env (substituteBlock "i" (.lit i) copyBody) out) :
    out = .next env ∧ ∃ value,
      read (base * gpow i) = some value ∧
      IsInK (pointer * ofK (gpow i)) ∧ read ((pointer * ofK (gpow i)).limb 0) = some value := by
  simp only [copyBody, Dsl.Pinned.function73, List.getElem?_cons_zero, List.getElem?_cons_succ,
    substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute] at checked
  dsimp at checked
  obtain ⟨stored, tail⟩ := store_tail _ _ _ _ _ _ _ _ checked
  cases tail
  refine ⟨rfl, ?_⟩
  cases stored with
  | storeHeap _ selected _ _ _ =>
    have impossible := variable_value _ _ _ _ _ _ buffer selected
    cases impossible
  | storeStack value selected index _ accessed =>
    have same := variable_value _ _ _ _ _ _ buffer selected
    obtain ⟨rfl, rfl⟩ := Value.buffer.inj same
    have indexSame := Option.some.inj (index.symm.trans (integer_lit env i (by omega)))
    cases indexSame
    obtain ⟨offset, evaluated, address, original⟩ := heap_read read env "kappa_base" _ pointer _ _
      parameter rfl value
    have offsetSame := Value.scalar.inj (eval_genPow read env _ i _ (integer_lit env i (by omega)) evaluated)
    cases offsetSame
    exact ⟨_, accessed, address, original⟩

/-- The actual source copy unroll supplies all eight original kappa reads. -/
private theorem copy_all (read : K → Option E) (env : Env) (base : K) (pointer : E) (out : Outcome)
    (buffer : lookup env "kb" = some ⟨.buffer base 8, none⟩)
    (parameter : lookup env "kappa_base" = some ⟨.scalar pointer, none⟩)
    (checked : Unroll Dsl.Pinned.source read env "i" copyBody 0 8 out) :
    ∃ after, out = .next after ∧ Keeps env after ["kb", "kappa_base", "g_squares"] ∧
      ∀ i, i < 8 → ∃ value, read (base * gpow i) = some value ∧
        IsInK (pointer * ofK (gpow i)) ∧ read ((pointer * ofK (gpow i)).limb 0) = some value := by
  have step : ∀ i, 0 ≤ i → i < 8 → ∀ current result,
      Keeps env current ["kb", "kappa_base", "g_squares"] →
      Block Dsl.Pinned.source read current (substituteBlock "i" (.lit i) copyBody) result →
      ∃ after, result = .next after ∧ Keeps current after ["kb", "kappa_base", "g_squares"] ∧
        ∃ value, read (base * gpow i) = some value ∧ IsInK (pointer * ofK (gpow i)) ∧
          read ((pointer * ofK (gpow i)).limb 0) = some value := by
    intro i _ inside current result keeps executed
    obtain ⟨same, fact⟩ := copy_step read current base pointer i inside result
      ((keeps "kb" (by simp only [List.mem_cons]; decide)).trans buffer)
      ((keeps "kappa_base" (by simp only [List.mem_cons]; decide)).trans parameter) executed
    exact ⟨current, same, (fun _ _ => rfl), fact⟩
  obtain ⟨after, same, keep, facts⟩ := unroll_collect read "i" copyBody ["kb", "kappa_base", "g_squares"]
    _ env 0 8 out step checked
  exact ⟨after, same, keep, fun i h => facts i (Nat.zero_le _) h⟩

/-- The first column in each structural group. -/
def startColumn : Fin 9 → Nat := ![0, 4, 5, 6, 21, 36, 44, 59, 73]

/-- The source's constant group-start array retains its exact compile-time reading. -/
private theorem start_integer (env : Env) (j : Fin 9) :
    integer Dsl.Pinned.source env (.index (.var "COL_GROUP_START") (.lit j.val)) = some (startColumn j) := by
  fin_cases j <;> rfl

/-- The source's group width, kappa source and adjustment have their exact compile-time readings. -/
private theorem group_integers (env : Env) (j : Fin 9) (v : Value)
    (found : lookup env "c0" = some ⟨v, some (startColumn j)⟩) :
    integer Dsl.Pinned.source env (.index (.var "COL_KAPPA_SRC") (.var "c0")) = some (sourceIndex j) ∧
    integer Dsl.Pinned.source env (.index (.var "COL_KAPPA_ADJ") (.var "c0")) = some (adjustment j) ∧
    integer Dsl.Pinned.source env
      (.sub (.index (.var "COL_GROUP_START") (.add (.lit j.val) (.lit 1))) (.var "c0")) = some (width j) := by
  simp only [integer, found, Option.bind_some]
  fin_cases j <;> exact ⟨rfl, rfl, rfl⟩

/-- Squaring-table equations expose the actual initialized value at every bounded exponent. -/
private theorem square_value (read : K → Option E) (pointer : E) (k : Fin 34)
    (table : ∀ eq ∈ RankTable.equations (.constant pointer), eq.Holds read 1) :
    IsInK pointer ∧ read ((pointer * ofK (gpow k.val)).limb 0) = some (ofK (gpow (2 ^ k.val))) := by
  have member : (⟨.load (.constant pointer) (gpow k.val), .constant (ofK (gpow (2 ^ k.val)))⟩ : Equation)
      ∈ RankTable.equations (.constant pointer) := by
    have squareMember : (⟨.load (.constant pointer) (gpow k.val),
        .constant (ofK (gpow (2 ^ k.val)))⟩ : Equation) ∈ RankTable.squares (.constant pointer) :=
      List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩
    simp only [RankTable.equations, List.mem_append, squareMember, true_or]
  obtain ⟨value, accessed, literal⟩ := table _ member
  have same := Option.some.inj literal
  change ((guard (IsInK pointer) : Option Unit) >>= fun _ =>
    read (pointer.limb 0 * gpow k.val)) = some value at accessed
  have inside : IsInK pointer := by
    by_contra absent
    simp only [guard, absent, ↓reduceIte] at accessed
    contradiction
  refine ⟨inside, ?_⟩
  obtain ⟨base, rfl⟩ := (isInK_iff _).mp inside
  have guardEq : (guard (IsInK (ofK base)) : Option Unit) = some () := by
    simp only [guard, inside, ↓reduceIte, pure]
  rw [guardEq] at accessed
  change read (base * gpow k.val) = some value at accessed
  have actual := accessed
  rw [← ofK_mul]
  change read (base * gpow k.val) = _
  simpa only [← same] using actual

/-- A power of an embedded generator power multiplies ordinary natural exponents. -/
private theorem embedded_pow (a b : Nat) : (ofK (gpow a)) ^ b = ofK (gpow (a * b)) := by
  change (ofK (g ^ a)) ^ b = ofK (g ^ (a * b))
  rw [pow_mul]
  exact (map_pow (algebraMap K E) (gpow a) b).symm

/-- The exact source body initializes each group's dimension and physical size cell. -/
private def groupBody : List Stmt :=
  match Dsl.Pinned.function73.body[5]? with
  | Option.some (Stmt.unroll _ _ _ _ body) => body
  | _ => []

/-- One actual group initialization supplies its bounded kappa and exact positive size. -/
private theorem group_step (read : K → Option E) (env : Env) (base : K)
    (squares sizes : E) (j : Fin 9) (out : Outcome)
    (buffer : lookup env "kb" = some ⟨.buffer base 8, none⟩)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (sizeBinding : lookup env "group_size" = some ⟨.scalar sizes, none⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (checked : Block Dsl.Pinned.source read env (substituteBlock "gi" (.lit j.val) groupBody) out) :
    ∃ (after : Env) (k : Fin 34) (value : E), out = .next after ∧
      Keeps env after ["kb", "g_squares", "group_size"] ∧
      read (base * gpow (sourceIndex j)) = some value ∧
      value * ofK (gpow (adjustment j)) = ofK (gpow k.val) ∧
      read ((sizes * ofK (gpow j.val)).limb 0) = some (ofK (gpow (width j * 2 ^ k.val))) := by
  simp only [groupBody, Dsl.Pinned.function73, List.getElem?_cons_zero, List.getElem?_cons_succ,
    substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute, Bound.substitute] at checked
  dsimp at checked
  obtain ⟨c0Value, _, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) checked
  rw [start_integer] at tail
  let c0Env := bind env "c0" c0Value (some (startColumn j))
  have c0Found : lookup c0Env "c0" = some ⟨c0Value, some (startColumn j)⟩ := lookup_self ..
  obtain ⟨srcInt, adjInt, widthInt⟩ := group_integers c0Env j c0Value c0Found
  obtain ⟨kappaValue, evaluated, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) tail
  obtain ⟨left, right, kappaSame, leftEval, rightEval⟩ := eval_mul _ _ _ _ _ evaluated
  have rightSame := Value.scalar.inj (eval_genPow _ _ _ _ _ adjInt rightEval)
  cases rightSame
  cases kappaSame
  have copied := (source_stack_read _ _ c0Env "kb" _ base 8 (sourceIndex j) _ _
    ((lookup_other _ "c0" "kb" _ _ (by decide)).trans buffer) rfl srcInt leftEval).2
  let current := bind c0Env "kappa_g" (.scalar (left * ofK (gpow (adjustment j))))
    (integer Dsl.Pinned.source c0Env (.mul (.index (.var "kb") (.index (.var "COL_KAPPA_SRC") (.var "c0")))
      (.genPow (.index (.var "COL_KAPPA_ADJ") (.var "c0")))))
  change Block Dsl.Pinned.source read current _ out at tail
  obtain ⟨k, bound, asserted, tail⟩ := assert_tail _ _ _ _ _ _ _ tail
  have kappaEq := (Value.scalar.inj (variable_value _ _ _ _ _ _ (lookup_self ..) asserted)).symm
  obtain ⟨_, tail⟩ := store_tail _ _ _ _ _ _ _ _ tail
  obtain ⟨stored, tail⟩ := store_tail _ _ _ _ _ _ _ _ tail
  cases tail
  have keep : Keeps env current ["kb", "g_squares", "group_size"] := by
    intro name member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  obtain ⟨size, offset, powered, offsetEval, _, accessed⟩ := heap_store read current _ "group_size" _ sizes _ _
    ((keep "group_size" (by simp only [List.mem_cons]; decide)).trans sizeBinding) rfl stored
  have offsetSame := Value.scalar.inj (eval_genPow read current _ j.val _
    (integer_lit _ _ (by have := j.isLt; omega)) offsetEval)
  cases offsetSame
  have currentWidth : integer Dsl.Pinned.source current
      (.sub (.index (.var "COL_GROUP_START") (.add (.lit j.val) (.lit 1))) (.var "c0")) = some (width j) :=
    (group_integers current j c0Value ((lookup_other _ "kappa_g" "c0" _ _ (by decide)).trans c0Found)).2.2
  cases powered with
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  | pow squareEval actual _ =>
    have exponentSame := Option.some.inj (actual.symm.trans currentWidth)
    cases exponentSame
    obtain ⟨offset, offsetEval, _, squareRead⟩ := heap_read read current "g_squares" _ squares _ _
      ((keep "g_squares" (by simp only [List.mem_cons]; decide)).trans squareBinding) rfl squareEval
    have offsetSame := Value.scalar.inj (variable_value _ _ _ _ _ _ (lookup_self ..) offsetEval)
    rw [offsetSame, kappaEq] at squareRead
    have squareSame := Option.some.inj (squareRead.symm.trans (square_value read squares ⟨k, bound⟩ table).2)
    refine ⟨current, (⟨k, bound⟩ : Fin 34), left, rfl, keep, copied, kappaEq, ?_⟩
    simpa only [squareSame, embedded_pow, Nat.mul_comm] using accessed


/-- A single exponent assertion cannot change bindings or return from a block. -/
private theorem assertion_out (read : K → Option E) (env : Env) (line bound : Nat)
    (expr : Expr) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env [.assertLt line expr (.const bound)] out) : out = .next env := by
  cases checked with
  | returned statement => cases statement
  | next statement tail => cases statement; cases tail; rfl

/-- The optional rank-order assertion falls through in the identical environment. -/
private theorem rank_assertion (read : K → Option E) (env : Env) (i : Nat) (out : Outcome)
    (checked : Dsl.Statement Dsl.Pinned.source read env
      (.if_ 3168 false (.lit i) (.lit 0)
        [.assertLt 3169 (.mul (.fieldDiv (.var "prev_key") (.var "key")) (.lit 9223372036854775821))
          (.const 8568)] [] false) out) : out = .next env := by
  cases checked with
  | ifConst _ _ arm =>
    split at arm
    · exact assertion_out _ _ _ _ _ _ arm
    · cases arm; rfl
  | ifRuntime => rfl
  | ifReturn _ _ _ arm =>
    split at arm
    · have impossible := assertion_out _ _ _ _ _ _ arm
      cases impossible
    · cases arm

/-- The exact source body reads one advised group, stores its base, and advances the total. -/
private def orderBody : List Stmt :=
  match Dsl.Pinned.function73.body[10]? with
  | Option.some (Stmt.unroll _ _ _ _ body) => body
  | _ => []

/-- One actual ordering iteration exposes its bounded advice, store and running-total recurrence. -/
private theorem order_step (read : K → Option E) (env : Env) (orders bases sizes : E)
    (ks : Fin 9 → Fin 34) (i t : Nat) (inside : i < 9) (out : Outcome)
    (orderBinding : lookup env "group_order" = some ⟨.scalar orders, none⟩)
    (baseBinding : lookup env "group_base" = some ⟨.scalar bases, none⟩)
    (sizeBinding : lookup env "group_size" = some ⟨.scalar sizes, none⟩)
    (totalBinding : lookup env "g_total" = some ⟨.scalar (ofK (gpow t)), none⟩)
    (sizeReads : ∀ j, read ((sizes * ofK (gpow j.val)).limb 0) = some (ofK (gpow (width j * 2 ^ (ks j).val))))
    (checked : Block Dsl.Pinned.source read env (substituteBlock "rank" (.lit i) orderBody) out) :
    ∃ (after : Env) (j : Fin 9), out = .next after ∧
      Keeps env after ["group_order", "group_base", "group_size"] ∧
      lookup after "g_total" = some ⟨.scalar (ofK (gpow (t + width j * 2 ^ (ks j).val))), none⟩ ∧
      IsInK (orders * ofK (gpow i)) ∧
      read ((orders * ofK (gpow i)).limb 0) = some (ofK (gpow j.val)) ∧
      read ((bases * ofK (gpow j.val)).limb 0) = some (ofK (gpow t)) := by
  simp only [orderBody, Dsl.Pinned.function73, List.getElem?_cons_zero, List.getElem?_cons_succ,
    substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute, Bound.substitute] at checked
  dsimp at checked
  obtain ⟨giValue, giEval, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) checked
  obtain ⟨j, bound, asserted, tail⟩ := assert_tail _ _ _ _ _ _ _ tail
  have giSame := variable_value _ _ _ _ _ _ (lookup_self ..) asserted
  cases giSame
  let giEnv := bind env "gi" (.scalar (ofK (gpow j))) none
  change Block Dsl.Pinned.source read giEnv _ out at tail
  obtain ⟨offset, offsetEval, orderInK, orderRead⟩ := heap_read _ _ "group_order" _ orders _ _ orderBinding rfl giEval
  have offsetSame := Value.scalar.inj (eval_genPow _ _ _ i _ (integer_lit env i (by omega)) offsetEval)
  cases offsetSame
  obtain ⟨key, _, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) tail
  let current := bind giEnv "key" key none
  change Block Dsl.Pinned.source read current _ out at tail
  have afterAssert : Block Dsl.Pinned.source read current
      [.store 3170 (.var "group_base") (.var "gi") (.var "g_total"),
       .let_ 3171 "g_total" (.mul (.var "g_total") (.index (.var "group_size") (.var "gi"))),
       .let_ 3172 "prev_key" (.var "key")] out := by
    cases tail with
    | returned statement => have impossible := rank_assertion _ _ _ _ statement; cases impossible
    | next statement tail =>
      have same := rank_assertion _ _ _ _ statement
      cases same
      exact tail
  obtain ⟨stored, tail⟩ := store_tail _ _ _ _ _ _ _ _ afterAssert
  have keep (name : String) (a : "gi" ≠ name) (b : "key" ≠ name) : lookup current name = lookup env name :=
    (lookup_other _ _ _ _ _ b).trans (lookup_other _ _ _ _ _ a)
  have giFound : lookup current "gi" = some ⟨.scalar (ofK (gpow j)), none⟩ :=
    (lookup_other _ "key" "gi" _ _ (by decide)).trans (lookup_self ..)
  have totalFound := (keep "g_total" (by decide) (by decide)).trans totalBinding
  obtain ⟨value, offset, valueEval, offsetEval, _, baseRead⟩ := heap_store _ current _ "group_base" _ bases _ _
    ((keep "group_base" (by decide) (by decide)).trans baseBinding) rfl stored
  have valueSame := Value.scalar.inj (variable_value _ _ _ _ _ _ totalFound valueEval)
  have offsetSame := Value.scalar.inj (variable_value _ _ _ _ _ _ giFound offsetEval)
  rw [valueSame, offsetSame] at baseRead
  obtain ⟨nextValue, nextEval, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) tail
  obtain ⟨left, right, nextSame, leftEval, rightEval⟩ := eval_mul _ _ _ _ _ nextEval
  have leftSame := Value.scalar.inj (variable_value _ _ _ _ _ _ totalFound leftEval)
  obtain ⟨offset, offsetEval, _, sizeRead⟩ := heap_read _ current "group_size" _ sizes _ _
    ((keep "group_size" (by decide) (by decide)).trans sizeBinding) rfl rightEval
  have offsetSame := Value.scalar.inj (variable_value _ _ _ _ _ _ giFound offsetEval)
  rw [offsetSame] at sizeRead
  have rightSame := Option.some.inj (sizeRead.symm.trans (sizeReads ⟨j, bound⟩))
  have multiplied : left * right = ofK (gpow (t + width ⟨j, bound⟩ * 2 ^ (ks ⟨j, bound⟩).val)) := by
    rw [leftSame, rightSame, ← ofK_mul]
    exact congrArg ofK (pow_add _ _ _).symm
  rw [multiplied] at nextSame
  cases nextSame
  have noInteger : integer Dsl.Pinned.source current
      (.mul (.var "g_total") (.index (.var "group_size") (.var "gi"))) = none := by
    simp only [integer, totalFound, Option.bind_some]
    rfl
  rw [noInteger] at tail
  obtain ⟨last, _, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) tail
  cases tail
  refine ⟨_, ⟨j, bound⟩, rfl, ?_, ?_, orderInK, orderRead, baseRead⟩
  · intro name member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  · exact (lookup_other _ "prev_key" "g_total" _ _ (by decide)).trans (lookup_self ..)


/-- An actual suffix of the order unroll retains all advised indices and every intermediate total. -/
private theorem order_trace (read : K → Option E) (orders bases sizes : E) (ks : Fin 9 → Fin 34)
    (sizeReads : ∀ j, read ((sizes * ofK (gpow j.val)).limb 0) = some (ofK (gpow (width j * 2 ^ (ks j).val))))
    (lo : Nat) (bound : lo ≤ 9) (env : Env) (t : Nat) (out : Outcome)
    (orderBinding : lookup env "group_order" = some ⟨.scalar orders, none⟩)
    (baseBinding : lookup env "group_base" = some ⟨.scalar bases, none⟩)
    (sizeBinding : lookup env "group_size" = some ⟨.scalar sizes, none⟩)
    (totalBinding : lookup env "g_total" = some ⟨.scalar (ofK (gpow t)), none⟩)
    (checked : Unroll Dsl.Pinned.source read env "rank" orderBody lo 9 out) :
    ∃ (after : Env) (ord : Nat → Fin 9) (ts : Nat → Nat), out = .next after ∧ ts lo = t ∧
      lookup after "g_total" = some ⟨.scalar (ofK (gpow (ts 9))), none⟩ ∧
      ∀ i, lo ≤ i → i < 9 →
        ts (i + 1) = ts i + width (ord i) * 2 ^ (ks (ord i)).val ∧
        IsInK (orders * ofK (gpow i)) ∧
        read ((orders * ofK (gpow i)).limb 0) = some (ofK (gpow (ord i).val)) ∧
        read ((bases * ofK (gpow (ord i).val)).limb 0) = some (ofK (gpow (ts i))) := by
  generalize countEq : 9 - lo = count
  induction count using Nat.strong_induction_on generalizing lo env t out with
  | h count ih =>
    cases checked with
    | done => exact ⟨env, fun _ => 0, fun _ => t, rfl, rfl, totalBinding, fun i lower upper => by omega⟩
    | returned inside body =>
      obtain ⟨_, _, impossible, _⟩ := order_step read env orders bases sizes ks lo t inside _
        orderBinding baseBinding sizeBinding totalBinding sizeReads body
      cases impossible
    | step inside body tail =>
      obtain ⟨middle, j, same, keep, nextTotal, inK, advised, stored⟩ :=
        order_step read env orders bases sizes ks lo t inside _
          orderBinding baseBinding sizeBinding totalBinding sizeReads body
      cases same
      obtain ⟨after, ord, ts, outcome, firstTotal, lastTotal, facts⟩ :=
        ih (9 - (lo + 1)) (by omega) (lo + 1) (by omega) _ _ out
          ((keep "group_order" (by simp only [List.mem_cons]; decide)).trans orderBinding)
          ((keep "group_base" (by simp only [List.mem_cons]; decide)).trans baseBinding)
          ((keep "group_size" (by simp only [List.mem_cons]; decide)).trans sizeBinding)
          nextTotal tail rfl
      refine ⟨after, (fun i => if i = lo then j else ord i),
        (fun i => if i = lo then t else ts i), outcome, ?_, ?_, ?_⟩
      · simp only [↓reduceIte]
      · simpa only [show 9 ≠ lo by omega, ↓reduceIte] using lastTotal
      · intro i lower upper
        by_cases equal : i = lo
        · subst i
          simp only [↓reduceIte, show lo + 1 ≠ lo by omega]
          exact ⟨firstTotal, inK, advised, stored⟩
        · simp only [equal, show i + 1 ≠ lo by omega, ↓reduceIte]
          exact facts i (by omega) upper

/-- The complete actual order unroll supplies the permutation and its exact returned total. -/
private theorem order_all (read : K → Option E) (env : Env) (orders bases sizes : E)
    (ks : Fin 9 → Fin 34) (out : Outcome)
    (orderBinding : lookup env "group_order" = some ⟨.scalar orders, none⟩)
    (baseBinding : lookup env "group_base" = some ⟨.scalar bases, none⟩)
    (sizeBinding : lookup env "group_size" = some ⟨.scalar sizes, none⟩)
    (totalBinding : lookup env "g_total" = some ⟨.scalar (ofK (gpow 0)), none⟩)
    (sizeReads : ∀ j, read ((sizes * ofK (gpow j.val)).limb 0) = some (ofK (gpow (width j * 2 ^ (ks j).val))))
    (checked : Unroll Dsl.Pinned.source read env "rank" orderBody 0 9 out) :
    ∃ (after : Env) (order : Equiv.Perm (Fin 9)) (orderBase : K), out = .next after ∧
      lookup after "g_total" = some ⟨.scalar (ofK (gpow (total ks))), none⟩ ∧
      ∀ r : Fin 9, read (orderBase * gpow r.val) = some (ofK (gpow (order r).val)) := by
  classical
  obtain ⟨after, ord, ts, same, initial, lastTotal, facts⟩ := order_trace read orders bases sizes ks sizeReads
    0 (by decide) env 0 out orderBinding baseBinding sizeBinding totalBinding checked
  let order : Fin 9 → Fin 9 := fun r => ord r.val
  have totals : ∀ n, n ≤ 9 → ts n = prefixTotal ks order n := by
    intro n
    induction n with
    | zero => intro _; simpa only [prefixTotal, Finset.range_zero, Finset.sum_empty] using initial
    | succ n ih =>
      intro bound
      rw [(facts n (Nat.zero_le _) (by omega)).1, ih (by omega)]
      simp only [prefixTotal, Finset.sum_range_succ, order, Nat.mod_eq_of_lt (by omega : n < 9)]
  have stores : ∀ r : Fin 9, read ((bases * ofK (gpow (order r).val)).limb 0) =
      some (ofK (gpow (prefixTotal ks order r.val))) := by
    intro r
    simpa only [totals r.val (by omega)] using (facts r.val (Nat.zero_le _) r.isLt).2.2.2
  let perm := permutation read bases ks order stores
  have permTotal : prefixTotal ks order 9 = total ks := prefix_permutation ks perm
  have originalInK : IsInK orders := by
    simpa only [pow_zero, show ofK (1 : K) = (1 : E) from map_one (algebraMap K E), mul_one] using (facts 0 (by decide) (by decide)).2.1
  obtain ⟨orderBase, baseSame⟩ := (isInK_iff orders).mp originalInK
  refine ⟨after, perm, orderBase, same, ?_, ?_⟩
  · simpa only [totals 9 (Nat.le_refl _), permTotal] using lastTotal
  · intro r
    have accessed := (facts r.val (Nat.zero_le _) r.isLt).2.2.1
    rw [baseSame, ← ofK_mul] at accessed
    exact accessed


/-- All nine actual initialization iterations supply a coherent function of bounded dimensions. -/
private theorem group_all (read : K → Option E) (env : Env) (base : K) (squares sizes : E) (out : Outcome)
    (buffer : lookup env "kb" = some ⟨.buffer base 8, none⟩)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (sizeBinding : lookup env "group_size" = some ⟨.scalar sizes, none⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (checked : Unroll Dsl.Pinned.source read env "gi" groupBody 0 9 out) :
    ∃ (after : Env) (ks : Fin 9 → Fin 34), out = .next after ∧
      Keeps env after ["kb", "g_squares", "group_size"] ∧
      (∀ j, ∃ value, read (base * gpow (sourceIndex j)) = some value ∧
        value * ofK (gpow (adjustment j)) = ofK (gpow (ks j).val)) ∧
      ∀ j, read ((sizes * ofK (gpow j.val)).limb 0) = some (ofK (gpow (width j * 2 ^ (ks j).val))) := by
  classical
  let P (i : Nat) := ∀ h : i < 9, ∃ (k : Fin 34) (value : E),
    read (base * gpow (sourceIndex ⟨i, h⟩)) = some value ∧
    value * ofK (gpow (adjustment ⟨i, h⟩)) = ofK (gpow k.val) ∧
    read ((sizes * ofK (gpow i)).limb 0) = some (ofK (gpow (width ⟨i, h⟩ * 2 ^ k.val)))
  have step : ∀ i, 0 ≤ i → i < 9 → ∀ current result, Keeps env current ["kb", "g_squares", "group_size"] →
      Block Dsl.Pinned.source read current (substituteBlock "gi" (.lit i) groupBody) result →
      ∃ after, result = .next after ∧ Keeps current after ["kb", "g_squares", "group_size"] ∧ P i := by
    intro i _ inside current result keep body
    obtain ⟨after, k, value, same, keeps, accessed, dimension, size⟩ := group_step read current base squares sizes
      ⟨i, inside⟩ result
      ((keep "kb" (by simp only [List.mem_cons]; decide)).trans buffer)
      ((keep "g_squares" (by simp only [List.mem_cons]; decide)).trans squareBinding)
      ((keep "group_size" (by simp only [List.mem_cons]; decide)).trans sizeBinding) table body
    exact ⟨after, same, keeps, fun _ => ⟨k, value, accessed, dimension, size⟩⟩
  obtain ⟨after, same, keep, facts⟩ := unroll_collect read "gi" groupBody ["kb", "g_squares", "group_size"]
    P env 0 9 out step checked
  have all (j : Fin 9) := facts j.val (Nat.zero_le _) j.isLt j.isLt
  choose ks values reads dimensions sizes using all
  exact ⟨after, ks, same, keep, fun j => ⟨values j, reads j, dimensions j⟩, sizes⟩

/-- Binding a differently named value preserves selected lexical names and cannot return. -/
private theorem let_keeps (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (expr : Expr) (names : List String) (out : Outcome) (different : ∀ key ∈ names, name ≠ key)
    (checked : Block Dsl.Pinned.source read env [.let_ line name expr] out) :
    ∃ after, out = .next after ∧ Keeps env after names := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases tail
    cases statement with
    | let_ _ _ => exact ⟨_, rfl, fun key mem => lookup_other _ _ _ _ _ (different key mem)⟩
    | letList _ _ => exact ⟨_, rfl, fun key mem => lookup_other _ _ _ _ _ (different key mem)⟩

/-- Both optional offset-update arms preserve the total and the output pointer. -/
private theorem offset_if (read : K → Option E) (env : Env) (a b expr : Expr) (out : Outcome)
    (checked : Dsl.Statement Dsl.Pinned.source read env
      (.if_ 3180 false a b [.let_ 3181 "off" expr] [] true) out) :
    ∃ after, out = .next after ∧ Keeps env after ["g_total", "col_off_g"] := by
  have arm (code : List Stmt) (choice : code = [.let_ 3181 "off" expr] ∨ code = [])
      (checked : Block Dsl.Pinned.source read env code out) :
      ∃ after, out = .next after ∧ Keeps env after ["g_total", "col_off_g"] := by
    rcases choice with rfl | rfl
    · exact let_keeps read env _ _ _ _ out (by
        intro key mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> decide) checked
    · cases checked; exact ⟨_, rfl, fun _ _ => rfl⟩
  cases checked with
  | ifConst _ _ selected | ifFieldConst _ _ _ selected =>
    split at selected
    · exact arm _ (Or.inl rfl) selected
    · exact arm _ (Or.inr rfl) selected

/-- A store followed by the optional offset update preserves both returned bindings. -/
private theorem offset_inner (read : K → Option E) (env : Env) (dest idx value a b expr : Expr) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env
      [.store 3179 dest idx value, .if_ 3180 false a b [.let_ 3181 "off" expr] [] true] out) :
    ∃ after, out = .next after ∧ Keeps env after ["g_total", "col_off_g"] := by
  obtain ⟨_, tail⟩ := store_tail _ _ _ _ _ _ _ _ checked
  cases tail with
  | returned statement =>
    obtain ⟨_, impossible, _⟩ := offset_if _ _ _ _ _ _ statement
    cases impossible
  | next statement tail =>
    cases tail
    exact offset_if _ _ _ _ _ _ statement

/-- The exact offset-writing body of the source placement helper. -/
private def offsetBody : List Stmt :=
  match Dsl.Pinned.function73.body[12]? with
  | Option.some (Stmt.unroll _ _ _ _ body) => body
  | _ => []

/-- One offset-writing group preserves the total and output pointer through its nested unroll. -/
private theorem offset_step (read : K → Option E) (env : Env) (j : Nat) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (substituteBlock "gi" (.lit j) offsetBody) out) :
    ∃ after, out = .next after ∧ Keeps env after ["g_total", "col_off_g"] := by
  simp only [offsetBody, Dsl.Pinned.function73, List.getElem?_cons_zero, List.getElem?_cons_succ,
    substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute] at checked
  dsimp at checked
  obtain ⟨c0, _, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) checked
  obtain ⟨step, _, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) tail
  obtain ⟨off, _, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) tail
  have finish (env' : Env) (body : List Stmt) (lo hi : Nat) (result : Outcome)
      (shape : ∃ dest idx value a b expr, body =
        [.store 3179 dest idx value, .if_ 3180 false a b [.let_ 3181 "off" expr] [] true])
      (unrolled : Unroll Dsl.Pinned.source read env' "c" body lo hi result) :
      ∃ after, result = .next after ∧ Keeps env' after ["g_total", "col_off_g"] := by
    obtain ⟨dest, idx, value, a, b, expr, rfl⟩ := shape
    have iteration : ∀ i, lo ≤ i → i < hi → ∀ current result,
        Keeps env' current ["g_total", "col_off_g"] →
        Block Dsl.Pinned.source read current (substituteBlock "c" (.lit i)
          [.store 3179 dest idx value, .if_ 3180 false a b [.let_ 3181 "off" expr] [] true]) result →
        ∃ after, result = .next after ∧ Keeps current after ["g_total", "col_off_g"] ∧ True := by
      intro i _ _ current result _ block
      simp only [substituteBlock, Stmt.substitute, Stmt.binds] at block
      dsimp at block
      obtain ⟨after, same, keep⟩ := offset_inner _ _ _ _ _ _ _ _ _ block
      exact ⟨after, same, keep, trivial⟩
    obtain ⟨after, same, keep, _⟩ := unroll_collect read "c" _ ["g_total", "col_off_g"] (fun _ => True)
      env' lo hi result iteration unrolled
    exact ⟨after, same, keep⟩
  have prefixKeep : ∀ n0 n1 n2 key, key ∈ ["g_total", "col_off_g"] →
      lookup (bind (bind (bind env "c0" c0 n0) "step" step n1) "off" off n2) key = lookup env key := by
    intro n0 n1 n2 key mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  cases tail with
  | returned statement =>
    cases statement with
    | unroll _ _ _ unrolled =>
      obtain ⟨_, impossible, _⟩ := finish _ _ _ _ _ ⟨_, _, _, _, _, _, rfl⟩ unrolled
      cases impossible
  | next statement tail =>
    cases tail
    cases statement with
    | unroll _ _ _ unrolled =>
      obtain ⟨after, same, keep⟩ := finish _ _ _ _ _ ⟨_, _, _, _, _, _, rfl⟩ unrolled
      exact ⟨after, same, fun key mem => (keep key mem).trans (prefixKeep _ _ _ key mem)⟩

/-- All output-column stores preserve the already certified total and the returned output pointer. -/
private theorem offset_all (read : K → Option E) (env : Env) (lo hi : Nat) (out : Outcome)
    (checked : Unroll Dsl.Pinned.source read env "gi" offsetBody lo hi out) :
    ∃ after, out = .next after ∧ Keeps env after ["g_total", "col_off_g"] := by
  have iteration : ∀ i, lo ≤ i → i < hi → ∀ current result,
      Keeps env current ["g_total", "col_off_g"] →
      Block Dsl.Pinned.source read current (substituteBlock "gi" (.lit i) offsetBody) result →
      ∃ after, result = .next after ∧ Keeps current after ["g_total", "col_off_g"] ∧ True := by
    intro i _ _ current result _ block
    obtain ⟨after, same, keep⟩ := offset_step read current i result block
    exact ⟨after, same, keep, trivial⟩
  obtain ⟨after, same, keep, _⟩ := unroll_collect read "gi" offsetBody ["g_total", "col_off_g"]
    (fun _ => True) env lo hi out iteration checked
  exact ⟨after, same, keep⟩


/-- A checked unroll with a proved fall-through consequence exposes its continuation. -/
private theorem unroll_tail (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (low high : Expr) (lo hi : Nat) (body rest : List Stmt) (out : Outcome) (P : Env → Prop)
    (lowEq : integer Dsl.Pinned.source env low = some lo)
    (highEq : integer Dsl.Pinned.source env high = some hi)
    (consume : ∀ result, Unroll Dsl.Pinned.source read env name body lo hi result →
      ∃ after, result = .next after ∧ P after)
    (checked : Block Dsl.Pinned.source read env (.unroll line name low high body :: rest) out) :
    ∃ after, P after ∧ Block Dsl.Pinned.source read after rest out := by
  cases checked with
  | returned statement =>
    cases statement with
    | unroll lowActual highActual _ unrolled =>
      cases Option.some.inj (lowActual.symm.trans lowEq)
      cases Option.some.inj (highActual.symm.trans highEq)
      obtain ⟨_, impossible, _⟩ := consume _ unrolled
      cases impossible
  | next statement tail =>
    cases statement with
    | unroll lowActual highActual _ unrolled =>
      cases Option.some.inj (lowActual.symm.trans lowEq)
      cases Option.some.inj (highActual.symm.trans highEq)
      obtain ⟨after, same, fact⟩ := consume _ unrolled
      cases same
      exact ⟨_, fact, tail⟩

/-- Stack allocation exposes the exact advised buffer and its continuation. -/
private theorem stack_tail (read : K → Option E) (env : Env) (line width : Nat)
    (name : String) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.let_ line name (.stackBuf width) :: rest) out) :
    ∃ base, Block Dsl.Pinned.source read (bind env name (.buffer base width) none) rest out := by
  obtain ⟨value, evaluated, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) checked
  cases evaluated with
  | stack => exact ⟨_, tail⟩
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Heap allocation exposes its exact scalar advice and continuation without a freshness assumption. -/
private theorem heap_tail (read : K → Option E) (env : Env) (line width : Nat)
    (name : String) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.let_ line name (.heapBuf width) :: rest) out) :
    ∃ pointer, Block Dsl.Pinned.source read (bind env name (.scalar pointer) none) rest out := by
  obtain ⟨value, evaluated, tail⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) checked
  cases evaluated with
  | heap => exact ⟨_, tail⟩
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Advice imposes no additional constraint and leaves the current lexical environment unchanged. -/
private theorem hint_tail (read : K → Option E) (env : Env) (line : Nat)
    (destination : Expr) (stream : String) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.hintWitness line destination stream :: rest) out) :
    Block Dsl.Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail => cases statement; exact tail

/-- Actual copied kappa cells give the caller's exact symbolic structural dimensions. -/
private theorem copied_kappas (read : K → Option E) (base : K) (pointer : E) (ks : Fin 9 → Fin 34)
    (copies : ∀ i, i < 8 → ∃ value, read (base * gpow i) = some value ∧
      IsInK (pointer * ofK (gpow i)) ∧ read ((pointer * ofK (gpow i)).limb 0) = some value)
    (dimensions : ∀ j, ∃ value, read (base * gpow (sourceIndex j)) = some value ∧
      value * ofK (gpow (adjustment j)) = ofK (gpow (ks j).val)) :
    ∀ j, (kappa pointer j).eval read 1 = some (ofK (gpow (ks j).val)) := by
  obtain ⟨_, _, inside, _⟩ := copies 0 (by decide)
  have pointerInK : IsInK pointer := by
    simpa only [pow_zero, show ofK (1 : K) = (1 : E) from map_one (algebraMap K E), mul_one] using inside
  obtain ⟨physical, rfl⟩ := (isInK_iff pointer).mp pointerInK
  intro j
  have sourceBound : sourceIndex j < 8 := by fin_cases j <;> decide
  obtain ⟨original, copied, _, accessed⟩ := copies (sourceIndex j) sourceBound
  obtain ⟨value, stored, dimension⟩ := dimensions j
  have same := Option.some.inj (copied.symm.trans stored)
  rw [← ofK_mul] at accessed
  change read (physical * gpow (sourceIndex j)) = some original at accessed
  have guardEq : (guard (IsInK (ofK physical)) : Option Unit) = some () := by
    simp only [guard, pointerInK, ↓reduceIte, pure]
  simp only [kappa, Term.eval]
  change (do
    let value ← ((guard (IsInK (ofK physical)) : Option Unit) >>= fun _ => read (physical * gpow (sourceIndex j)))
    pure (value * ofK (gpow (adjustment j)))) = _
  rw [guardEq]
  change (read (physical * gpow (sourceIndex j))).bind (fun value => some (value * ofK (gpow (adjustment j)))) = _
  rw [accessed, Option.bind_some, same, dimension]

/-- A successful execution of the exact placement body certifies the total, all column dimensions and its advised permutation. -/
theorem block_bounds (read : K → Option E) (env : Env) (kappaBase squares : E) (result : List Value)
    (kappaBinding : lookup env "kappa_base" = some ⟨.scalar kappaBase, none⟩)
    (squareBinding : lookup env "g_squares" = some ⟨.scalar squares, none⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (checked : Block Dsl.Pinned.source read env Dsl.Pinned.function73.body (.returned result)) :
    ∃ (T : Nat) (offsets : E) (ks : Fin 9 → Fin 34) (order : Equiv.Perm (Fin 9)) (orderBase : K),
      T < 99 * 2 ^ 34 ∧ result = [.scalar (ofK (gpow T)), .scalar offsets] ∧
      (∀ j, (kappa kappaBase j).eval read 1 = some (ofK (gpow (ks j).val))) ∧
      T = total ks ∧ (∀ j, 2 ^ (ks j).val ≤ T) ∧
      ∀ r : Fin 9, read (orderBase * gpow r.val) = some (ofK (gpow (order r).val)) := by
  obtain ⟨base, tail⟩ := stack_tail _ _ 3144 8 "kb" _ _ checked
  let entry := bind env "kb" (.buffer base 8) none
  have firstBuffer : lookup entry "kb" = some ⟨.buffer base 8, none⟩ := lookup_self ..
  have firstKappa : lookup entry "kappa_base" = some ⟨.scalar kappaBase, none⟩ := kappaBinding
  obtain ⟨copiedEnv, ⟨copyKeep, copies⟩, tail⟩ := unroll_tail read entry 3145 "i" (.lit 0) (.add (.lit 6) (.lit 2))
    0 8 copyBody _ _ _ (by rfl) (by rfl)
    (fun out run => copy_all read entry base kappaBase out firstBuffer firstKappa run) tail
  have copiedBuffer := (copyKeep "kb" (by simp only [List.mem_cons]; decide)).trans firstBuffer
  have copiedSquares := (copyKeep "g_squares" (by simp only [List.mem_cons]; decide)).trans
    ((lookup_other env "kb" "g_squares" (.buffer base 8) none (by decide)).trans squareBinding)
  obtain ⟨rankKeys, _, tail⟩ := let_tail _ _ 3147 "rank_keys" _ _ _ (by intro es h; cases h) tail
  obtain ⟨keys, tail⟩ := heap_tail _ _ 3148 9 "group_key" _ _ tail
  obtain ⟨sizes, tail⟩ := heap_tail _ _ 3149 9 "group_size" _ _ tail
  let groupsEnv := bind (bind (bind copiedEnv "rank_keys" rankKeys
    (integer Dsl.Pinned.source copiedEnv (.mul (.var "g_squares") (.gpow 178))))
    "group_key" (.scalar keys) none) "group_size" (.scalar sizes) none
  have groupBuffer : lookup groupsEnv "kb" = some ⟨.buffer base 8, none⟩ := by exact copiedBuffer
  have groupSquares : lookup groupsEnv "g_squares" = some ⟨.scalar squares, none⟩ := by exact copiedSquares
  have groupSizes : lookup groupsEnv "group_size" = some ⟨.scalar sizes, none⟩ := lookup_self ..
  have consumeGroups : ∀ out, Unroll Dsl.Pinned.source read groupsEnv "gi" groupBody 0 9 out →
      ∃ after, out = .next after ∧ ∃ ks : Fin 9 → Fin 34,
        Keeps groupsEnv after ["kb", "g_squares", "group_size"] ∧
        (∀ j, ∃ value, read (base * gpow (sourceIndex j)) = some value ∧
          value * ofK (gpow (adjustment j)) = ofK (gpow (ks j).val)) ∧
        ∀ j, read ((sizes * ofK (gpow j.val)).limb 0) = some (ofK (gpow (width j * 2 ^ (ks j).val))) := by
    intro out run
    obtain ⟨after, ks, same, keep, dimensions, sizes⟩ := group_all read groupsEnv base squares sizes out
      groupBuffer groupSquares groupSizes table run
    exact ⟨after, same, ks, keep, dimensions, sizes⟩
  obtain ⟨initializedEnv, ⟨ks, groupKeep, dimensions, sizeReads⟩, tail⟩ :=
    unroll_tail read groupsEnv 3150 "gi" (.lit 0) (.lit 9) 0 9 groupBody _ _ _
      (by rfl) (by rfl) consumeGroups tail
  have kappas := copied_kappas read base kappaBase ks copies dimensions
  have initializedSizes := (groupKeep "group_size" (by simp only [List.mem_cons]; decide)).trans groupSizes
  obtain ⟨orders, tail⟩ := heap_tail _ _ 3159 9 "group_order" _ _ tail
  have tail := hint_tail _ _ 3160 _ _ _ _ tail
  obtain ⟨bases, tail⟩ := heap_tail _ _ 3161 9 "group_base" _ _ tail
  obtain ⟨zero, zeroEval, tail⟩ := let_tail _ _ 3162 "g_total" _ _ _ (by intro es h; cases h) tail
  have zeroSame := eval_gpow _ _ 0 zero zeroEval
  cases zeroSame
  let orderEnv := bind (bind (bind initializedEnv "group_order" (.scalar orders) none)
    "group_base" (.scalar bases) none) "g_total" (.scalar (ofK (gpow 0))) none
  have orderFound : lookup orderEnv "group_order" = some ⟨.scalar orders, none⟩ := by rfl
  have basesFound : lookup orderEnv "group_base" = some ⟨.scalar bases, none⟩ := by rfl
  have sizesFound : lookup orderEnv "group_size" = some ⟨.scalar sizes, none⟩ := by exact initializedSizes
  have totalFound : lookup orderEnv "g_total" = some ⟨.scalar (ofK (gpow 0)), none⟩ := by rfl
  have consumeOrder : ∀ out, Unroll Dsl.Pinned.source read orderEnv "rank" orderBody 0 9 out →
      ∃ after, out = .next after ∧ ∃ (order : Equiv.Perm (Fin 9)) (orderBase : K),
        lookup after "g_total" = some ⟨.scalar (ofK (gpow (total ks))), none⟩ ∧
        ∀ r : Fin 9, read (orderBase * gpow r.val) = some (ofK (gpow (order r).val)) := by
    intro out run
    obtain ⟨after, order, orderBase, same, total, advised⟩ := order_all read orderEnv orders bases sizes ks out
      orderFound basesFound sizesFound totalFound sizeReads run
    exact ⟨after, same, order, orderBase, total, advised⟩
  obtain ⟨orderedEnv, ⟨order, orderBase, totalFound, advised⟩, tail⟩ :=
    unroll_tail read orderEnv 3163 "rank" (.lit 0) (.lit 9) 0 9 orderBody _ _ _
      (by rfl) (by rfl) consumeOrder tail
  obtain ⟨offsets, tail⟩ := heap_tail _ _ 3173 99 "col_off_g" _ _ tail
  let offsetEnv := bind orderedEnv "col_off_g" (.scalar offsets) none
  obtain ⟨finalEnv, finalKeep, tail⟩ := unroll_tail read offsetEnv 3174 "gi" (.lit 0) (.lit 9)
    0 9 offsetBody _ _ _ (by rfl) (by rfl) (fun out run => offset_all read offsetEnv 0 9 out run) tail
  have finalTotal : lookup finalEnv "g_total" = some ⟨.scalar (ofK (gpow (total ks))), none⟩ := (finalKeep "g_total" (by simp only [List.mem_cons]; decide)).trans
    ((lookup_other _ "col_off_g" "g_total" _ _ (by decide)).trans totalFound)
  have finalOffset : lookup finalEnv "col_off_g" = some ⟨.scalar offsets, none⟩ := (finalKeep "col_off_g" (by simp only [List.mem_cons]; decide)).trans (lookup_self ..)
  have results : result = [.scalar (ofK (gpow (total ks))), .scalar offsets] := by
    cases tail with
    | next statement _ => cases statement
    | returned statement =>
      cases statement with
      | return_ args =>
        cases args with
        | cons first args =>
          have firstSame := variable_value _ _ _ _ _ _ finalTotal first
          cases firstSame
          cases args with
          | cons second args =>
            have secondSame := variable_value _ _ _ _ _ _ finalOffset second
            cases secondSame
            cases args
            rfl
  exact ⟨total ks, offsets, ks, order, orderBase, (total_bounds ks).1, results,
    kappas, rfl, (total_bounds ks).2, advised⟩


/-- Scalar ABI transfer preserves the complete extension-field value. -/
private theorem transfer_scalar (read : K → Option E) (actual : E) (formal : Value)
    (checked : Transfer read .scalar (.scalar actual) formal) : formal = .scalar actual := by
  cases formal with
  | scalar value => exact congrArg Value.scalar checked.symm
  | buffer | heapRun | array | keyword => cases checked

/-- The actual placement invocation returns the exact bounded total and certifies every structural dimension and the advised permutation. -/
theorem invoke_bounds (read : K → Option E) (caller : Env) (kappaBase squares : E) (result : List Value)
    (kappaBinding : lookup caller "kappa_base" = some ⟨.scalar kappaBase, none⟩)
    (squareBinding : lookup caller "g_squares" = some ⟨.scalar squares, none⟩)
    (table : ∀ eq ∈ RankTable.equations (.constant squares), eq.Holds read 1)
    (checked : Invoke Dsl.Pinned.source read caller "certify_placement"
      [.var "kappa_base", .var "g_squares"] result) :
    ∃ (T : Nat) (offsets : E) (ks : Fin 9 → Fin 34) (order : Equiv.Perm (Fin 9)) (orderBase : K),
      T < 99 * 2 ^ 34 ∧ result = [.scalar (ofK (gpow T)), .scalar offsets] ∧
      (∀ j, (kappa kappaBase j).eval read 1 = some (ofK (gpow (ks j).val))) ∧
      T = total ks ∧ (∀ j, 2 ^ (ks j).val ≤ T) ∧
      ∀ r : Fin 9, read (orderBase * gpow r.val) = some (ofK (gpow (order r).val)) := by
  have expected : Dsl.Pinned.source.function "certify_placement" = some Dsl.Pinned.function73 := by rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found params specialized source transfer _ resultLength =>
    cases Option.some.inj (found.symm.trans expected)
    change some Dsl.Pinned.function73.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | runtime evaluated inputTransfer rest =>
      have actualSame := variable_value _ _ _ _ _ _ kappaBinding evaluated
      rw [actualSame] at inputTransfer
      cases transfer_scalar read kappaBase _ inputTransfer
      cases rest with
      | runtime evaluated inputTransfer rest =>
        have actualSame := variable_value _ _ _ _ _ _ squareBinding evaluated
        rw [actualSame] at inputTransfer
        cases transfer_scalar read squares _ inputTransfer
        cases rest
        have first : lookup (bind (bind [] "g_squares" (.scalar squares) none) "kappa_base" (.scalar kappaBase) none) "kappa_base" = some ⟨.scalar kappaBase, none⟩ := lookup_self ..
        have second : lookup (bind (bind [] "g_squares" (.scalar squares) none) "kappa_base" (.scalar kappaBase) none)
            "g_squares" = some ⟨.scalar squares, none⟩ := by rfl
        obtain ⟨T, offsets, ks, order, orderBase, bound, results, dimensions, totalEq, contributions, advised⟩ :=
          block_bounds read _ kappaBase squares _ first second table source
        cases result with
        | nil => cases resultLength
        | cons r0 result =>
          cases result with
          | nil => cases resultLength
          | cons r1 result =>
            cases result with
            | cons => cases resultLength
            | nil =>
              rw [results] at transfer
              change List.Forall₂ _ [Shape.scalar, Shape.scalar]
                [(Value.scalar (ofK (gpow T)), r0), (Value.scalar offsets, r1)] at transfer
              cases transfer with
              | cons first rest =>
                cases rest with
                | cons second _ =>
                  cases transfer_scalar read _ _ first
                  cases transfer_scalar read _ _ second
                  exact ⟨T, offsets, ks, order, orderBase, bound, rfl, dimensions, totalEq, contributions, advised⟩

end LeanVmSecurity.Recursion.GuestReader.Placement
