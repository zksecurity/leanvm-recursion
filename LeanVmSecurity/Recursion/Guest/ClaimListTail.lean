/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ClaimListLast

/-! The original residual dispatch and digest stores expose the exact final claim-list suffix. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ClaimListTail
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Each original residual arm calls the fixed helper with its literal residual count. -/
def arm (count : Nat) : Expr :=
  .call "claim_list_last" [.var "last",
    .mul (.var "mid_entries") (.pow (.var "groups") (.mul (.lit 4) (.lit 17))), .lit count]

/-- The original nonempty arm ends with a residual match followed by its two physical digest stores. -/
def tail : List Stmt :=
  [.match_ 4067 [.var "d0", .var "d1"] (.var "rest") ((List.range 17).map arm),
   .store 4068 (.var "digest") (.lit 0) (.var "d0"),
   .store 4069 (.var "digest") (.lit 1) (.var "d1")]

/-- The tail begins at index eight of the original nonempty branch. -/
theorem tail_eq :
    (match (Pinned.function100.body[1]? : Option Stmt) with
      | some (.if_ _ _ _ _ _ nonempty _) => nonempty.drop 8
      | _ => []) = tail := by rfl

/-- A distinct lexical binding preserves an existing input. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Translation.Dsl.lookup, Translation.Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- The most recent binding supplies its exact value and integer metadata. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Translation.Dsl.lookup, Translation.Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- Residual selection retrieves the arm at exactly its bounded exponent. -/
private theorem selected_arm (count : Nat) (bound : count < 17) :
    ((List.range 17).map arm)[count]? = some (arm count) := by
  rw [List.getElem?_eq_getElem (by simpa only [List.length_map, List.length_range] using bound)]
  simp only [List.getElem_map, List.getElem_range]

/-- The original residual pointer expression multiplies the actual group count into its four-cell stride. -/
private theorem block_value (read : K → Option E) (env : Env) (entries groups : E) (actual : Value)
    (message : lookup env "mid_entries" = some ⟨.scalar entries, none⟩)
    (count : lookup env "groups" = some ⟨.scalar groups, none⟩)
    (checked : Eval Pinned.source read env
      (.mul (.var "mid_entries") (.pow (.var "groups") (.mul (.lit 4) (.lit 17)))) actual) :
    actual = .scalar (entries * groups ^ 68) := by
  cases checked with
  | mul left right =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ message left)
    cases right with
    | pow selected number _ =>
      cases Value.scalar.inj (variable_value _ _ _ _ _ _ count selected)
      have expected : integer Pinned.source env (.mul (.lit 4) (.lit 17)) = some 68 := rfl
      cases Option.some.inj (number.symm.trans expected)
      rfl
    | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Actual residual dispatch obtains the source helper's complete reads and binds its two exact outputs. -/
theorem match_hash (read : K → Option E) (env : Env) (pointer entries groups : E)
    (count : Nat) (bound : count < 17) (out : Outcome)
    (state : lookup env "last" = some ⟨.scalar pointer, none⟩)
    (message : lookup env "mid_entries" = some ⟨.scalar entries, none⟩)
    (group : lookup env "groups" = some ⟨.scalar groups, none⟩)
    (residual : lookup env "rest" = some ⟨.scalar (ofK (gpow count)), none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.match_ 4067 [.var "d0", .var "d1"] (.var "rest") ((List.range 17).map arm)) out) :
    ∃ cells previous,
      words read (.heapRun (entries * groups ^ 68) (4 * count)) = some cells ∧ cells.length = 4 * count ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun pointer 13) = some previous ∧
      previous.length = 13 ∧ (∀ x ∈ previous, IsCanonical128 x) ∧
      out = .next (bind (bind env "d0" (.scalar (sponge cells (some (16 * cells.length))
        (cellsToState false (fun j => previous[j.val]?.getD 0)) 0)) none)
        "d1" (.scalar (sponge cells (some (16 * cells.length))
        (cellsToState false (fun j => previous[j.val]?.getD 0)) 1)) none) := by
  cases checked with
  | match_ evaluated selected invoked targets =>
    have indexBound := (List.getElem?_eq_some_iff.mp selected).1
    simp only [List.length_map, List.length_range] at indexBound
    have powerEq := Value.scalar.inj (variable_value _ _ _ _ _ _ residual evaluated)
    have same := gpow_injOn (show _ < 2 ^ 64 - 1 by omega)
      (show count < 2 ^ 64 - 1 by omega) (ofK_injective powerEq)
    cases same
    rw [selected_arm count bound] at selected
    cases Option.some.inj selected
    cases targets with
    | name targets =>
      cases targets with
      | name targets =>
        cases targets
        cases invoked with
        | call invoked =>
          obtain ⟨cells, previous, accessed, size, canonical, prior, width, priorCanonical, returned⟩ :=
            ClaimListLast.invoke_hash read env _ _ _ pointer (entries * groups ^ 68) count bound _
              (fun value evaluated => variable_value _ _ _ _ _ value state evaluated)
              (block_value read env entries groups · message group)
              (by simp only [constArgument, show count < 2 ^ 128 by omega, ↓reduceIte]) invoked
          have first := (List.cons.inj returned).1
          have second := (List.cons.inj (List.cons.inj returned).2).1
          cases first
          cases second
          exact ⟨cells, previous, accessed, size, canonical, prior, width, priorCanonical, rfl⟩

/-- An actual scalar-to-stack store fixes its physical cell and preserves the lexical environment. -/
private theorem store_read (read : K → Option E) (env : Env) (line index : Nat) (small : index < 2 ^ 128)
    (name : String) (value : E) (dest : K) (out : Outcome)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (source : lookup env name = some ⟨.scalar value, none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.store line (.var "digest") (.lit index) (.var name)) out) :
    out = .next env ∧ read (dest * gpow index) = some value := by
  cases checked with
  | storeStack evaluated selected number _ actual =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ source evaluated)
    obtain ⟨rfl, rfl⟩ := Value.buffer.inj (variable_value _ _ _ _ _ _ destination selected)
    have expected : integer Pinned.source env (.lit index) = some index := by
      simp only [integer, Dsl.bounded, small, ↓reduceIte]
    cases Option.some.inj (number.symm.trans expected)
    exact ⟨rfl, actual⟩
  | storeHeap _ selected _ _ _ => cases variable_value _ _ _ _ _ _ destination selected

/-- A stack store exposes its fixed-memory assertion and unchanged continuation. -/
private theorem store_tail (read : K → Option E) (env : Env) (line index : Nat) (small : index < 2 ^ 128)
    (name : String) (value : E) (dest : K) (rest : List Stmt) (out : Outcome)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (source : lookup env name = some ⟨.scalar value, none⟩)
    (checked : Block Pinned.source read env
      (.store line (.var "digest") (.lit index) (.var name) :: rest) out) :
    read (dest * gpow index) = some value ∧ Block Pinned.source read env rest out := by
  cases checked with
  | returned statement =>
    cases (store_read read env line index small name value dest _ destination source statement).1
  | next statement tail =>
    obtain ⟨same, actual⟩ := store_read read env line index small name value dest _ destination source statement
    cases same
    exact ⟨actual, tail⟩

/-- The original residual tail supplies its complete suffix reads and both stored digest cells. -/
theorem tail_hash (read : K → Option E) (env : Env) (pointer entries groups : E)
    (count : Nat) (bound : count < 17) (dest : K) (out : Outcome)
    (state : lookup env "last" = some ⟨.scalar pointer, none⟩)
    (message : lookup env "mid_entries" = some ⟨.scalar entries, none⟩)
    (group : lookup env "groups" = some ⟨.scalar groups, none⟩)
    (residual : lookup env "rest" = some ⟨.scalar (ofK (gpow count)), none⟩)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (checked : Block Pinned.source read env tail out) :
    ∃ cells previous,
      words read (.heapRun (entries * groups ^ 68) (4 * count)) = some cells ∧ cells.length = 4 * count ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun pointer 13) = some previous ∧
      previous.length = 13 ∧ (∀ x ∈ previous, IsCanonical128 x) ∧
      out = .next (bind (bind env "d0" (.scalar (sponge cells (some (16 * cells.length))
        (cellsToState false (fun j => previous[j.val]?.getD 0)) 0)) none)
        "d1" (.scalar (sponge cells (some (16 * cells.length))
        (cellsToState false (fun j => previous[j.val]?.getD 0)) 1)) none) ∧
      read (dest * gpow 0) = some (sponge cells (some (16 * cells.length))
        (cellsToState false (fun j => previous[j.val]?.getD 0)) 0) ∧
      read (dest * gpow 1) = some (sponge cells (some (16 * cells.length))
        (cellsToState false (fun j => previous[j.val]?.getD 0)) 1) := by
  cases checked with
  | returned statement => cases statement
  | next statement remaining =>
    obtain ⟨cells, previous, accessed, size, canonical, prior, width, priorCanonical, outcome⟩ :=
      match_hash read env pointer entries groups count bound _ state message group residual statement
    cases Outcome.next.inj outcome
    let d0 := sponge cells (some (16 * cells.length))
      (cellsToState false (fun j => previous[j.val]?.getD 0)) 0
    let d1 := sponge cells (some (16 * cells.length))
      (cellsToState false (fun j => previous[j.val]?.getD 0)) 1
    let after := bind (bind env "d0" (.scalar d0) none) "d1" (.scalar d1) none
    have buffer : lookup after "digest" = some ⟨.buffer dest 13, none⟩ :=
      (lookup_other _ "d1" "digest" _ _ (by decide)).trans
        ((lookup_other _ "d0" "digest" _ _ (by decide)).trans destination)
    have first : lookup after "d0" = some ⟨.scalar d0, none⟩ :=
      (lookup_other _ "d1" "d0" _ _ (by decide)).trans (lookup_self ..)
    have second : lookup after "d1" = some ⟨.scalar d1, none⟩ := lookup_self ..
    obtain ⟨read0, remaining⟩ := store_tail read after 4068 0 (by decide) "d0" d0 dest _ out
      buffer first remaining
    obtain ⟨read1, remaining⟩ := store_tail read after 4069 1 (by decide) "d1" d1 dest [] out
      buffer second remaining
    cases remaining
    exact ⟨cells, previous, accessed, size, canonical, prior, width, priorCanonical, rfl, read0, read1⟩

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

/-- The original final return reads exactly the two digest cells stored by its selected branch. -/
theorem return_values (read : K → Option E) (env : Env) (dest : K) (a b : E) (out : Outcome)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (first : read (dest * gpow 0) = some a) (second : read (dest * gpow 1) = some b)
    (checked : Block Pinned.source read env
      [.return_ 4070 [.index (.var "digest") (.lit 0), .index (.var "digest") (.lit 1)]] out) :
    out = .returned [.scalar a, .scalar b] := by
  cases checked with
  | next statement _ => cases statement
  | returned statement =>
    cases statement with
    | return_ args =>
      cases args with
      | cons left args =>
        cases index_value read env dest 0 (by decide) a _ destination first left
        cases args with
        | cons right args =>
          cases index_value read env dest 1 (by decide) b _ destination second right
          cases args
          rfl

end LeanVmSecurity.Recursion.GuestReader.ClaimListTail
