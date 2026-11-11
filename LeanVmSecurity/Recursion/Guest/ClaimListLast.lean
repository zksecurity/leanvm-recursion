/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.HashStream
public import LeanVmSecurity.Recursion.Guest.StatementHash

/-! The actual residual claim-list helper hashes its complete ordered suffix and previous state. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ClaimListLast
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Residual source code specializes only the original Const count parameter. -/
def body (count : Nat) : List Stmt := substituteBlock "k" (.lit count) Pinned.function101.body

/-- A distinct lexical binding preserves an existing input. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Translation.Dsl.lookup, Translation.Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- The most recent binding supplies its exact value and integer metadata. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Translation.Dsl.lookup, Translation.Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- A bounded literal keeps its exact natural interpretation. -/
private theorem integer_lit (env : Env) (n : Nat) (bound : n < 2 ^ 128) :
    integer Pinned.source env (.lit n) = some n := by
  simp only [integer, Translation.Dsl.bounded, bound, ↓reduceIte]

/-- A zero-based scalar heap slice retains its exact original pointer and width. -/
private theorem slice_value (read : K → Option E) (env : Env) (name : String) (pointer : E)
    (width : Nat) (bound : width < 2 ^ 128) (actual : Value)
    (found : lookup env name = some ⟨.scalar pointer, none⟩)
    (checked : Eval Pinned.source read env (.slice (.var name) (.lit 0) (.lit width)) actual) :
    actual = .heapRun pointer width := by
  cases checked with
  | stackSlice selected _ _ _ _ => cases variable_value _ _ _ _ _ _ found selected
  | heapSlice selected low high _ =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ found selected)
    cases Option.some.inj (low.symm.trans (integer_lit env 0 (by decide)))
    cases Option.some.inj (high.symm.trans (integer_lit env width bound))
    simp only [show ofK (gpow 0) = (1 : E) from rfl, mul_one, Nat.sub_zero]
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- An encoded state keyword retains the exact thirteen-cell source heap view. -/
private theorem state_keyword (read : K → Option E) (env : Env) (pointer : E) (actual : Value)
    (found : lookup env "state" = some ⟨.scalar pointer, none⟩)
    (checked : Eval Pinned.source read env
      (.call "__kw_state" [.slice (.var "state") (.lit 0) (.lit 13)]) actual) :
    actual = .keyword "state" (.heapRun pointer 13) := by
  generalize nameEq : ("__kw_state" : String) = name at checked
  cases checked with
  | keyword _ evaluated =>
    cases nameEq
    cases slice_value read env "state" pointer 13 (by decide) _ found evaluated
    rw [show ("__kw_state".drop 5).toString = "state" by
      rw [String.Slice.toString_eq]
      apply String.ext
      rw [String.toList_copy_drop]
      rfl]
  | call invoked =>
    cases nameEq
    have absent : Pinned.source.function "__kw_state" = none := rfl
    cases invoked with
    | body found _ _ _ _ _ _ => rw [absent] at found; cases found
  | const _ | len _ | addr _ | hintLog _ => simp only [String.reduceEq] at nameEq
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- An encoded zero byte count retains its literal source value. -/
private theorem zero_keyword (read : K → Option E) (env : Env) (actual : Value)
    (checked : Eval Pinned.source read env (.call "__kw_len" [.lit 0]) actual) :
    actual = .keyword "len" (.scalar 0) := by
  generalize nameEq : ("__kw_len" : String) = name at checked
  cases checked with
  | keyword _ evaluated =>
    cases nameEq
    cases evaluated with
    | lit _ =>
      rw [show ("__kw_len".drop 5).toString = "len" by
        rw [String.Slice.toString_eq]
        apply String.ext
        rw [String.toList_copy_drop]
        rfl]
      rfl
    | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  | call invoked =>
    cases nameEq
    have absent : Pinned.source.function "__kw_len" = none := rfl
    cases invoked with
    | body found _ _ _ _ _ _ => rw [absent] at found; cases found
  | const _ | len _ | addr _ | hintLog _ => simp only [String.reduceEq] at nameEq
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- An actual source precompile call supplies its evaluated arguments and full intrinsic relation. -/
private theorem intrinsic (read : K → Option E) (env : Env) (line : Nat) (args : List Expr) (out : Outcome)
    (checked : Translation.Dsl.Statement Pinned.source read env (.call line "keccak_cells" args) out) :
    out = .next env ∧ ∃ values, Args Pinned.source read env args values ∧ KeccakCall read "keccak_cells" values := by
  cases checked with
  | call invoked =>
    have absent : Pinned.source.function "keccak_cells" = none := rfl
    cases invoked with
    | body found _ _ _ _ _ _ | fallthrough found _ _ _ _ => rw [absent] at found; cases found
  | intrinsic args checked => exact ⟨rfl, _, args, checked⟩

/-- A successful residual hash exposes its complete previous state and every output cell. -/
private theorem hash_output (read : K → Option E) (pointer : E) (dest : K) (message : Value)
    (checked : KeccakCall read "keccak_cells" [message, .buffer dest 13,
      .keyword "state" (.heapRun pointer 13)]) :
    ∃ cells previous, words read message = some cells ∧ cells ≠ [] ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun pointer 13) = some previous ∧
      previous.length = 13 ∧ (∀ x ∈ previous, IsCanonical128 x) ∧
      ∀ i : Fin 13, read (dest * gpow i.val) = some
        (sponge cells (some (16 * cells.length)) (cellsToState false (fun j => previous[j.val]?.getD 0)) i) := by
  simp only [KeccakCall, show "keccak_cells" ≠ "keccak" from by decide, ↓reduceIte] at checked
  obtain ⟨a, b, rest, cells, len, state, final, args, accessed, nonempty, canonical,
    length, initial, finish, start, starting, output⟩ := checked
  cases args
  change some none = some len at length
  change some (some (.heapRun pointer 13)) = some state at initial
  change some none = some final at finish
  cases Option.some.inj length
  cases Option.some.inj initial
  cases Option.some.inj finish
  obtain ⟨previous, previousRead, previousLength, previousCanonical, rfl⟩ := starting
  change ∃ n, some (16 * cells.length) = some n ∧ Output read (.buffer dest 13)
    (sponge cells (some n) (cellsToState false (fun j => previous[j.val]?.getD 0))) at output
  obtain ⟨n, same, width, allowed, size, reads⟩ := output
  cases Option.some.inj same
  cases size
  exact ⟨cells, previous, accessed, nonempty, canonical, previousRead,
    previousLength, previousCanonical, fun i => reads i i.isLt⟩

/-- A zero-length residual hash still demands its full previous state, while ignoring its zero message. -/
private theorem empty_output (read : K → Option E) (pointer : E) (dest : K)
    (checked : KeccakCall read "keccak_cells" [.array [0], .buffer dest 13,
      .keyword "state" (.heapRun pointer 13), .keyword "len" (.scalar 0)]) :
    ∃ previous, words read (.heapRun pointer 13) = some previous ∧ previous.length = 13 ∧
      (∀ x ∈ previous, IsCanonical128 x) ∧
      ∀ i : Fin 13, read (dest * gpow i.val) = some
        (sponge [] (some 0) (cellsToState false (fun j => previous[j.val]?.getD 0)) i) := by
  simp only [KeccakCall, show "keccak_cells" ≠ "keccak" from by decide, ↓reduceIte] at checked
  obtain ⟨a, b, rest, cells, len, state, final, args, accessed, _, _,
    length, initial, finish, start, starting, output⟩ := checked
  cases args
  change some [0] = some cells at accessed
  cases Option.some.inj accessed
  change some (some (.scalar 0)) = some len at length
  change some (some (.heapRun pointer 13)) = some state at initial
  change some none = some final at finish
  cases Option.some.inj length
  cases Option.some.inj initial
  cases Option.some.inj finish
  obtain ⟨previous, previousRead, previousLength, previousCanonical, rfl⟩ := starting
  change ∃ n, some 0 = some n ∧ Output read (.buffer dest 13)
    (sponge [0] (some n) (cellsToState false (fun j => previous[j.val]?.getD 0))) at output
  obtain ⟨n, same, width, allowed, size, reads⟩ := output
  cases Option.some.inj same
  cases size
  rw [HashStream.zero_length] at reads
  exact ⟨previous, previousRead, previousLength, previousCanonical, fun i => reads i i.isLt⟩

/-- The residual message slice covers exactly four cells per source claim. -/
private theorem message_slice (read : K → Option E) (env : Env) (pointer : E)
    (count : Nat) (bound : count < 17) (actual : Value)
    (found : lookup env "blk" = some ⟨.scalar pointer, none⟩)
    (checked : Eval Pinned.source read env
      (.slice (.var "blk") (.lit 0) (.mul (.lit 4) (.lit count))) actual) :
    actual = .heapRun pointer (4 * count) := by
  have upper : integer Pinned.source env (.mul (.lit 4) (.lit count)) = some (4 * count) := by
    change (integer Pinned.source env (.lit 4) >>= fun a =>
      integer Pinned.source env (.lit count) >>= fun b => Translation.Dsl.bounded (a * b)) = _
    rw [integer_lit env 4 (by decide), integer_lit env count (by omega)]
    change Translation.Dsl.bounded (4 * count) = some (4 * count)
    simp only [Translation.Dsl.bounded, show 4 * count < 2 ^ 128 by omega, ↓reduceIte]
  cases checked with
  | stackSlice selected _ _ _ _ => cases variable_value _ _ _ _ _ _ found selected
  | heapSlice selected low high _ =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ found selected)
    cases Option.some.inj (low.symm.trans (integer_lit env 0 (by decide)))
    cases Option.some.inj (high.symm.trans upper)
    simp only [show ofK (gpow 0) = (1 : E) from rfl, mul_one, Nat.sub_zero]
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A source list containing the literal zero evaluates to exactly that one zero cell. -/
private theorem zero_list (read : K → Option E) (env : Env) (actual : Value)
    (checked : Eval Pinned.source read env (.listLit [.lit 0]) actual) : actual = .array [0] := by
  cases checked with
  | list values =>
    cases values with
    | cons first rest =>
      cases rest
      cases first with
      | lit _ => rfl
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The positive residual call supplies all of its actual heap reads, canonical cells and sponge outputs. -/
private theorem positive_call (read : K → Option E) (env : Env) (pointer block : E)
    (dest : K) (count : Nat) (bound : count < 17) (out : Outcome)
    (state : lookup env "state" = some ⟨.scalar pointer, none⟩)
    (message : lookup env "blk" = some ⟨.scalar block, none⟩)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.call 4080 "keccak_cells" [.slice (.var "blk") (.lit 0) (.mul (.lit 4) (.lit count)),
        .var "digest", .call "__kw_state" [.slice (.var "state") (.lit 0) (.lit 13)]]) out) :
    out = .next env ∧ ∃ cells previous,
      words read (.heapRun block (4 * count)) = some cells ∧ cells ≠ [] ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun pointer 13) = some previous ∧
      previous.length = 13 ∧ (∀ x ∈ previous, IsCanonical128 x) ∧
      ∀ i : Fin 13, read (dest * gpow i.val) = some
        (sponge cells (some (16 * cells.length)) (cellsToState false (fun j => previous[j.val]?.getD 0)) i) := by
  obtain ⟨rfl, values, args, relation⟩ := intrinsic read env 4080 _ out checked
  refine ⟨rfl, ?_⟩
  cases args with
  | cons first rest =>
    cases message_slice read env block count bound _ message first
    cases rest with
    | cons second rest =>
      cases variable_value _ _ _ _ _ _ destination second
      cases rest with
      | cons third rest =>
        cases state_keyword read env pointer _ state third
        cases rest
        exact hash_output read pointer dest _ relation

/-- The zero residual call demands its state and fixes every cell of the padded empty suffix. -/
private theorem empty_call (read : K → Option E) (env : Env) (pointer : E)
    (dest : K) (out : Outcome)
    (state : lookup env "state" = some ⟨.scalar pointer, none⟩)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.call 4076 "keccak_cells" [.listLit [.lit 0], .var "digest",
        .call "__kw_state" [.slice (.var "state") (.lit 0) (.lit 13)],
        .call "__kw_len" [.lit 0]]) out) :
    out = .next env ∧ ∃ previous,
      words read (.heapRun pointer 13) = some previous ∧ previous.length = 13 ∧
      (∀ x ∈ previous, IsCanonical128 x) ∧
      ∀ i : Fin 13, read (dest * gpow i.val) = some
        (sponge [] (some 0) (cellsToState false (fun j => previous[j.val]?.getD 0)) i) := by
  obtain ⟨rfl, values, args, relation⟩ := intrinsic read env 4076 _ out checked
  refine ⟨rfl, ?_⟩
  cases args with
  | cons first rest =>
    cases zero_list read env _ first
    cases rest with
    | cons second rest =>
      cases variable_value _ _ _ _ _ _ destination second
      cases rest with
      | cons third rest =>
        cases state_keyword read env pointer _ state third
        cases rest with
        | cons fourth rest =>
          cases zero_keyword read env _ fourth
          cases rest
          exact empty_output read pointer dest relation

/-- The original residual advice body binds no source variables. -/
private def hints : List Stmt :=
  [.hintWitness 4079 (.slice (.var "blk") (.mul (.lit 4) (.var "j"))
    (.add (.mul (.lit 4) (.var "j")) (.lit 4))) "claims"]

/-- A residual advice occurrence preserves its entire lexical environment. -/
private theorem hint_out (read : K → Option E) (env : Env) (index : Nat) (out : Outcome)
    (checked : Block Pinned.source read env (substituteBlock "j" (.lit index) hints) out) :
    out = .next env := by
  dsimp only [hints, substituteBlock, Stmt.substitute, Stmt.binds] at checked
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement
    cases tail
    rfl

/-- All actual residual advice iterations preserve the original lexical environment. -/
private theorem unroll_out (read : K → Option E) (env : Env) (lo hi : Nat) (out : Outcome)
    (checked : Unroll Pinned.source read env "j" hints lo hi out) : out = .next env := by
  suffices bounded : ∀ count lo hi env out, hi - lo = count →
      Unroll Pinned.source read env "j" hints lo hi out → out = .next env by
    exact bounded (hi - lo) lo hi env out rfl checked
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro lo hi env out gap checked
    cases checked with
    | done => rfl
    | step bound first rest =>
      cases hint_out read env lo _ first
      exact ih (hi - (lo + 1)) (by omega) (lo + 1) hi env out rfl rest
    | returned bound first => cases hint_out read env lo _ first

/-- A statement known to preserve its environment exposes its actual same-environment continuation. -/
private theorem unchanged_tail (read : K → Option E) (env : Env) (stmt : Stmt)
    (rest : List Stmt) (out : Outcome)
    (preserves : ∀ result, Translation.Dsl.Statement Pinned.source read env stmt result → result = .next env)
    (checked : Block Pinned.source read env (stmt :: rest) out) :
    Translation.Dsl.Statement Pinned.source read env stmt (.next env) ∧ Block Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases preserves _ statement
  | next statement tail => cases preserves _ statement; exact ⟨statement, tail⟩

/-- The original empty residual arm pads an empty message after its actual previous state. -/
private def emptyBranch : List Stmt :=
  [.call 4076 "keccak_cells" [.listLit [.lit 0], .var "digest",
    .call "__kw_state" [.slice (.var "state") (.lit 0) (.lit 13)], .call "__kw_len" [.lit 0]]]

/-- The original positive residual arm reads all four cells of each remaining claim. -/
private def positiveBranch (count : Nat) : List Stmt :=
  [.unroll 4078 "j" (.lit 0) (.lit count) hints,
   .call 4080 "keccak_cells" [.slice (.var "blk") (.lit 0) (.mul (.lit 4) (.lit count)),
    .var "digest", .call "__kw_state" [.slice (.var "state") (.lit 0) (.lit 13)]]]

/-- Successful source heap materialization preserves its entire declared width. -/
private theorem heap_words_length (read : K → Option E) (pointer : E) (width : Nat) (cells : List E)
    (checked : words read (.heapRun pointer width) = some cells) : cells.length = width := by
  have mapLength {α β : Type} (f : α → Option β) (input : List α) (output : List β)
      (checked : input.mapM f = some output) : output.length = input.length := by
    induction input generalizing output with
    | nil => cases checked; rfl
    | cons first rest ih =>
      simp only [List.mapM_cons] at checked
      obtain ⟨value, _, checked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨values, accepted, same⟩ := Option.bind_eq_some_iff.mp checked
      cases same
      exact congrArg Nat.succ (ih values accepted)
  exact (mapLength _ (List.range width) cells checked).trans (List.length_range (n := width))

/-- The actual static branch and advice unroll supply the exact residual message and output state. -/
private theorem branch_hash (read : K → Option E) (env : Env) (pointer block : E)
    (dest : K) (count : Nat) (bound : count < 17) (out : Outcome)
    (state : lookup env "state" = some ⟨.scalar pointer, none⟩)
    (message : lookup env "blk" = some ⟨.scalar block, none⟩)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.if_ 4075 true (.lit count) (.lit 0) emptyBranch (positiveBranch count) true) out) :
    out = .next env ∧ ∃ cells previous,
      words read (.heapRun block (4 * count)) = some cells ∧ cells.length = 4 * count ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun pointer 13) = some previous ∧
      previous.length = 13 ∧ (∀ x ∈ previous, IsCanonical128 x) ∧
      ∀ i : Fin 13, read (dest * gpow i.val) = some
        (sponge cells (some (16 * cells.length)) (cellsToState false (fun j => previous[j.val]?.getD 0)) i) := by
  cases checked with
  | ifConst left right selected =>
    cases Option.some.inj (left.symm.trans (integer_lit env count (by omega)))
    cases Option.some.inj (right.symm.trans (integer_lit env 0 (by decide)))
    by_cases zero : count = 0
    · subst count
      change Block Pinned.source read env emptyBranch out at selected
      obtain ⟨step, tail⟩ := unchanged_tail read env _ [] out
        (fun result checked => (empty_call read env pointer dest result state destination checked).1) selected
      obtain ⟨_, previous, accessed, width, canonical, output⟩ := empty_call read env pointer dest _ state destination step
      cases tail
      have emptyCanonical : ∀ x ∈ ([] : List E), IsCanonical128 x := by
        intro x member
        cases member
      exact ⟨rfl, [], previous, rfl, rfl, emptyCanonical, accessed, width, canonical, output⟩
    · rw [show (count == 0) = false from beq_eq_false_iff_ne.mpr zero] at selected
      change Block Pinned.source read env (positiveBranch count) out at selected
      have unrollPreserves : ∀ result, Translation.Dsl.Statement Pinned.source read env
          (.unroll 4078 "j" (.lit 0) (.lit count) hints) result → result = .next env := by
        intro result checked
        cases checked with
        | unroll _ _ _ actual => exact unroll_out read env _ _ result actual
      obtain ⟨_, tail⟩ := unchanged_tail read env _ _ out unrollPreserves selected
      obtain ⟨step, tail⟩ := unchanged_tail read env _ [] out
        (fun result checked => (positive_call read env pointer block dest count bound result state message destination checked).1) tail
      obtain ⟨_, cells, previous, accessed, _, canonical, previousRead, width, previousCanonical, output⟩ :=
        positive_call read env pointer block dest count bound _ state message destination step
      cases tail
      exact ⟨rfl, cells, previous, accessed, heap_words_length read block _ cells accessed,
        canonical, previousRead, width, previousCanonical, output⟩
  | ifFieldConst absent _ _ _ =>
    rcases absent with left | right
    · rw [integer_lit env count (by omega)] at left; cases left
    · rw [integer_lit env 0 (by decide)] at right; cases right

/-- A direct stack-index return reads the exact scalar constrained by the hash output. -/
private theorem index_value (read : K → Option E) (env : Env) (base : K)
    (i : Nat) (small : i < 2 ^ 128) (value : E) (actual : Value)
    (buffer : lookup env "digest" = some ⟨.buffer base 13, none⟩)
    (accessed : read (base * gpow i) = some value)
    (checked : Eval Pinned.source read env (.index (.var "digest") (.lit i)) actual) :
    actual = .scalar value := by
  cases checked with
  | stackIndex selected number _ found =>
    obtain ⟨rfl, rfl⟩ := Value.buffer.inj (variable_value _ _ _ _ _ _ buffer selected)
    have expected : integer Pinned.source env (.lit i) = some i := by
      simp only [integer, Translation.Dsl.bounded, small, ↓reduceIte]
    cases Option.some.inj (number.symm.trans expected)
    cases Option.some.inj (found.symm.trans accessed)
    rfl
  | arrayIndex selected _ _ | heapIndex selected _ _ _ =>
    cases variable_value _ _ _ _ _ _ buffer selected
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A stack allocation exposes its actual buffer and continuation. -/
private theorem stack_let_tail (read : K → Option E) (env : Env) (line : Nat)
    (name : String) (width : Nat) (rest : List Stmt) (out : Outcome)
    (checked : Block Pinned.source read env (.let_ line name (.stackBuf width) :: rest) out) :
    ∃ base, Block Pinned.source read (bind env name (.buffer base width) none) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases evaluated with
      | stack => exact ⟨_, tail⟩
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Original residual helper execution supplies its complete message, previous state and exact two returned lanes. -/
theorem body_hash (read : K → Option E) (env : Env) (pointer block : E)
    (count : Nat) (bound : count < 17) (out : Outcome)
    (state : lookup env "state" = some ⟨.scalar pointer, none⟩)
    (message : lookup env "blk" = some ⟨.scalar block, none⟩)
    (checked : Block Pinned.source read env (body count) out) :
    ∃ cells previous,
      words read (.heapRun block (4 * count)) = some cells ∧ cells.length = 4 * count ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun pointer 13) = some previous ∧
      previous.length = 13 ∧ (∀ x ∈ previous, IsCanonical128 x) ∧
      out = .returned [
        .scalar (sponge cells (some (16 * cells.length))
          (cellsToState false (fun j => previous[j.val]?.getD 0)) 0),
        .scalar (sponge cells (some (16 * cells.length))
          (cellsToState false (fun j => previous[j.val]?.getD 0)) 1)] := by
  simp only [body, Pinned.function101, substituteBlock, Stmt.substitute, Stmt.binds,
    Expr.substitute, List.map_cons, List.map_nil] at checked
  dsimp at checked
  obtain ⟨dest, tail⟩ := stack_let_tail read env 4074 "digest" 13 _ out checked
  let allocated := bind env "digest" (.buffer dest 13) none
  change Block Pinned.source read allocated
    [.if_ 4075 true (.lit count) (.lit 0) emptyBranch (positiveBranch count) true,
     .return_ 4081 [.index (.var "digest") (.lit 0), .index (.var "digest") (.lit 1)]] out at tail
  have destination : lookup allocated "digest" = some ⟨.buffer dest 13, none⟩ := lookup_self ..
  have state' : lookup allocated "state" = some ⟨.scalar pointer, none⟩ := state
  have message' : lookup allocated "blk" = some ⟨.scalar block, none⟩ := message
  obtain ⟨step, tail⟩ := unchanged_tail read allocated _ _ out
    (fun result checked => (branch_hash read allocated pointer block dest count bound result
      state' message' destination checked).1) tail
  obtain ⟨_, cells, previous, accessed, size, canonical, previousRead, width, previousCanonical, output⟩ :=
    branch_hash read allocated pointer block dest count bound _ state' message' destination step
  refine ⟨cells, previous, accessed, size, canonical, previousRead, width, previousCanonical, ?_⟩
  cases tail with
  | next statement _ => cases statement
  | returned statement =>
    cases statement with
    | return_ args =>
      cases args with
      | cons first args =>
        cases index_value read allocated dest 0 (by decide) _ _ destination (output 0) first
        cases args with
        | cons second args =>
          cases index_value read allocated dest 1 (by decide) _ _ destination (output 1) second
          cases args
          rfl

/-- A scalar ABI transfer retains its exact field value. -/
private theorem transfer_scalar (read : K → Option E) (actual : E) (formal : Value)
    (checked : Transfer read .scalar (.scalar actual) formal) : formal = .scalar actual := by
  cases formal with
  | scalar value => exact congrArg Value.scalar checked.symm
  | buffer | heapRun | array | keyword => cases checked


/-- The original two-scalar return ABI preserves both digest cells exactly. -/
private theorem transfer_results (read : K → Option E) (a b : E) (result : List Value)
    (width : result.length = 2)
    (checked : List.Forall₂ (fun shape values => Transfer read shape values.1 values.2)
      [.scalar, .scalar] ([.scalar a, .scalar b].zip result)) :
    result = [.scalar a, .scalar b] := by
  obtain ⟨first, second, rfl⟩ := List.length_eq_two.mp width
  cases checked with
  | cons first tail =>
    cases tail with
    | cons second _ =>
      have left := transfer_scalar _ _ _ first
      have right := transfer_scalar _ _ _ second
      dsimp only at left right
      rw [left, right]

/-- An actual Const-specialized residual invocation returns the exact padded suffix after its actual previous state. -/
theorem invoke_hash (read : K → Option E) (caller : Env) (stateExpr blockExpr countExpr : Expr)
    (pointer block : E) (count : Nat) (bound : count < 17) (result : List Value)
    (stateValue : ∀ value, Eval Pinned.source read caller stateExpr value → value = .scalar pointer)
    (blockValue : ∀ value, Eval Pinned.source read caller blockExpr value → value = .scalar block)
    (selected : constArgument Pinned.source caller countExpr = some (.lit count))
    (checked : Invoke Pinned.source read caller "claim_list_last" [stateExpr, blockExpr, countExpr] result) :
    ∃ cells previous,
      words read (.heapRun block (4 * count)) = some cells ∧ cells.length = 4 * count ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun pointer 13) = some previous ∧
      previous.length = 13 ∧ (∀ x ∈ previous, IsCanonical128 x) ∧
      result = [
        .scalar (sponge cells (some (16 * cells.length))
          (cellsToState false (fun j => previous[j.val]?.getD 0)) 0),
        .scalar (sponge cells (some (16 * cells.length))
          (cellsToState false (fun j => previous[j.val]?.getD 0)) 1)] := by
  have expected : Pinned.source.function "claim_list_last" = some Pinned.function101 := rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found params specialized source transfers _ resultWidth =>
    cases Option.some.inj (found.symm.trans expected)
    change (constArgument Pinned.source caller countExpr >>= fun replacement =>
      some (substituteBlock "k" replacement Pinned.function101.body)) = some _ at specialized
    rw [selected] at specialized
    change some (body count) = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | runtime evaluated transfer rest =>
      rw [stateValue _ evaluated] at transfer
      cases transfer_scalar read pointer _ transfer
      cases rest with
      | runtime evaluated transfer rest =>
        rw [blockValue _ evaluated] at transfer
        cases transfer_scalar read block _ transfer
        cases rest with
        | const _ rest =>
          cases rest
          obtain ⟨cells, previous, accessed, size, canonical, previousRead, width, previousCanonical, outcome⟩ :=
            body_hash read _ pointer block count bound _ (lookup_self ..)
              ((lookup_other _ "state" "blk" _ _ (by decide)).trans (lookup_self ..)) source
          rw [Outcome.returned.inj outcome] at transfers
          exact ⟨cells, previous, accessed, size, canonical, previousRead, width, previousCanonical,
            transfer_results read _ _ result resultWidth transfers⟩
        | constGPow found _ => rw [selected] at found; cases found

end LeanVmSecurity.Recursion.GuestReader.ClaimListLast
