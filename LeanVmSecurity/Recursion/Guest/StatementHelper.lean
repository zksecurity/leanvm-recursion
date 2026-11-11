/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Counts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! The statement hash consumes the exact header cells assigned by its source helper. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.StatementHelper
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Binding a different local preserves the statement message's physical buffer. -/
private theorem lookup_bind_other (env : Env) (name key : String) (value : Value) (integer : Option Nat)
    (different : name ≠ key) : lookup (bind env name value integer) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- A single local binding falls through and preserves every differently named local. -/
private theorem let_preserves (ast : Ast) (read : K → Option E) (env : Env)
    (line : Nat) (name key : String) (expression : Expr) (out : Outcome)
    (different : name ≠ key)
    (checked : Block ast read env [.let_ line name expression] out) :
    ∃ after, out = .next after ∧ lookup after key = lookup env key := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases tail
    cases statement with
    | let_ _ _ => exact ⟨_, rfl, lookup_bind_other _ _ _ _ _ different⟩
    | letList _ _ => exact ⟨_, rfl, lookup_bind_other _ _ _ _ _ different⟩

/-- Both one-binding arms of the packing helper preserve its original message buffer. -/
private theorem branch_preserves (ast : Ast) (read : K → Option E) (env : Env)
    (line yesLine noLine : Nat) (a b yes no : Expr) (out : Outcome)
    (checked : Dsl.Statement ast read env
      (.if_ line true a b [.let_ yesLine "t" yes] [.let_ noLine "t" no] true) out) :
    ∃ after, out = .next after ∧ lookup after "cells" = lookup env "cells" := by
  cases checked with
  | ifConst _ _ arm =>
    split at arm <;> exact let_preserves _ _ _ _ _ _ _ _ (by decide) arm
  | ifFieldConst _ _ _ arm =>
    split at arm <;> exact let_preserves _ _ _ _ _ _ _ _ (by decide) arm

/-- The exact unrolled statement-packing body is retained from the pinned source syntax. -/
private def packingBody : List Stmt :=
  match Dsl.Pinned.function97.body[9]? with
  | Option.some (Stmt.unroll _ _ _ _ body) => body
  | _ => []

/-- One actual packing iteration falls through without rebinding its destination buffer. -/
private theorem packing_preserves (ast : Ast) (read : K → Option E) (env : Env)
    (index : Nat) (out : Outcome)
    (checked : Block ast read env (substituteBlock "p" (.lit index) packingBody) out) :
    ∃ after, out = .next after ∧ lookup after "cells" = lookup env "cells" := by
  dsimp only [packingBody, Dsl.Pinned.function97, substituteBlock, Stmt.substitute, Stmt.binds] at checked
  cases checked with
  | returned statement =>
    obtain ⟨_, impossible, _⟩ := let_preserves ast read env _ "s" "cells" _ _
      (by decide) (.returned statement)
    cases impossible
  | next first tail =>
    obtain ⟨_, sameOut, firstSame⟩ := let_preserves ast read env _ "s" "cells" _ _
      (by decide) (.next first .nil)
    cases sameOut
    cases tail with
    | returned statement =>
      obtain ⟨_, same, _⟩ := branch_preserves _ _ _ _ _ _ _ _ _ _ _ statement
      cases same
    | next branch tail =>
      obtain ⟨_, same, branchSame⟩ := branch_preserves _ _ _ _ _ _ _ _ _ _ _ branch
      cases same
      cases tail with
      | returned statement => cases statement
      | next call tail =>
        cases call <;> cases tail
        all_goals exact ⟨_, rfl, branchSame.trans firstSame⟩

/-- The complete header-packing unroll retains its original physical message buffer. -/
private theorem unroll_preserves (ast : Ast) (read : K → Option E) (env : Env)
    (lo hi : Nat) (out : Outcome)
    (checked : Unroll ast read env "p" packingBody lo hi out) :
    ∃ after, out = .next after ∧ lookup after "cells" = lookup env "cells" := by
  suffices bounded : ∀ count lo hi env out, hi - lo = count →
      Unroll ast read env "p" packingBody lo hi out →
      ∃ after, out = .next after ∧ lookup after "cells" = lookup env "cells" by
    exact bounded (hi - lo) lo hi env out rfl checked
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro lo hi env out gap checked
    cases checked with
    | done => exact ⟨_, rfl, rfl⟩
    | step active body tail =>
      obtain ⟨middle, sameOut, same⟩ := packing_preserves _ _ _ _ _ body
      cases sameOut
      obtain ⟨after, outcome, tailSame⟩ := ih (hi - (lo + 1)) (by omega) (lo + 1) hi _ out rfl tail
      exact ⟨after, outcome, tailSame.trans same⟩
    | returned _ body =>
      obtain ⟨_, impossible, _⟩ := packing_preserves _ _ _ _ _ body
      cases impossible

/-- A source store falls through in the identical lexical environment. -/
private theorem store_tail (ast : Ast) (read : K → Option E) (env : Env)
    (line : Nat) (buffer index value : Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block ast read env (.store line buffer index value :: rest) out) :
    Dsl.Statement ast read env (.store line buffer index value) (.next env) ∧
      Block ast read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | storeStack a b c d e => exact ⟨.storeStack a b c d e, tail⟩
    | storeHeap a b c d e => exact ⟨.storeHeap a b c d e, tail⟩

/-- A header assignment stores its exact scalar parameter in the original message buffer. -/
private theorem header_store (ast : Ast) (read : K → Option E) (env : Env)
    (base : K) (width index line : Nat) (name : String) (value : E)
    (buffer : lookup env "cells" = some ⟨.buffer base width, none⟩)
    (parameter : lookup env name = some ⟨.scalar value, none⟩)
    (small : index < 2 ^ 128)
    (checked : Dsl.Statement ast read env (.store line (.var "cells") (.lit index) (.var name)) (.next env)) :
    read (base * gpow index) = some value := by
  cases checked with
  | storeStack evaluated selected actual _ accessed =>
    have bufferSame := variable_value ast read env "cells" _ _ buffer selected
    obtain ⟨rfl, rfl⟩ := Value.buffer.inj bufferSame
    have valueSame := Value.scalar.inj (variable_value ast read env name _ _ parameter evaluated)
    have expected : integer ast env (.lit index) = some index := by
      simp only [integer, Dsl.bounded, small, ↓reduceIte]
    have indexSame := Option.some.inj (expected.symm.trans actual)
    simpa only [← indexSame, valueSame] using accessed
  | storeHeap _ selected _ _ _ =>
    have impossible := variable_value ast read env "cells" _ _ buffer selected
    cases impossible

/-- Every successful optional list traversal reads each original element into its result. -/
private theorem mapM_member {α β : Type} (f : α → Option β) (input : List α) (output : List β)
    (checked : input.mapM f = some output) (x : α) (member : x ∈ input) :
    ∃ y ∈ output, f x = some y := by
  induction input generalizing output with
  | nil => cases member
  | cons head tail ih =>
    rw [List.mapM_cons] at checked
    obtain ⟨first, firstRead, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨remaining, tailRead, same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨first, List.mem_cons_self .., firstRead⟩
    · obtain ⟨y, present, read⟩ := ih remaining tailRead later
      exact ⟨y, List.mem_cons_of_mem _ present, read⟩

/-- A successful source message hash proves canonicality of each exact physical input cell. -/
private theorem keccak_input_canonical (read : K → Option E) (base : K) (width : Nat)
    (output : Value) (checked : KeccakCall read "keccak_cells" [.buffer base width, output])
    (index : Nat) (inside : index < width) :
    ∃ value, read (base * gpow index) = some value ∧ IsCanonical128 value := by
  simp only [KeccakCall, show "keccak_cells" ≠ "keccak" from by decide, ↓reduceIte] at checked
  obtain ⟨message, target, rest, cells, len, state, final, args, accessed, _, canonical, _⟩ := checked
  cases args
  obtain ⟨value, member, read⟩ := mapM_member _ _ cells accessed index (List.mem_range.mpr inside)
  exact ⟨value, read, canonical value member⟩

/-- The pinned source defines Keccak as an intrinsic rather than as an ordinary callable function. -/
private theorem no_keccak_function : Dsl.Pinned.source.function "keccak_cells" = none := by rfl

/-- An intrinsic name cannot be discharged by an ordinary function invocation in the pinned source. -/
private theorem no_keccak_invocation (read : K → Option E) (env : Env) (args : List Expr)
    (values : List Value) (checked : Invoke Dsl.Pinned.source read env "keccak_cells" args values) : False := by
  cases checked with
  | body found _ _ _ _ _ _ => rw [no_keccak_function] at found; cases found
  | fallthrough found _ _ _ _ => rw [no_keccak_function] at found; cases found

/-- The actual statement-hash call checks every word of the same buffer its header stores selected. -/
private theorem hash_call_canonical (read : K → Option E) (env : Env) (base : K) (width line : Nat)
    {out : Outcome}
    (buffer : lookup env "cells" = some ⟨.buffer base width, none⟩)
    (checked : Dsl.Statement Dsl.Pinned.source read env
      (.call line "keccak_cells" [.var "cells", .var "st"]) out)
    (index : Nat) (inside : index < width) :
    ∃ value, read (base * gpow index) = some value ∧ IsCanonical128 value := by
  cases checked with
  | call invoked => exact (no_keccak_invocation read env _ _ invoked).elim
  | intrinsic args relation =>
    cases args with
    | cons message args =>
      have messageSame := variable_value Dsl.Pinned.source read env "cells" _ _ buffer message
      cases messageSame
      cases args with
      | cons target args =>
        cases args
        exact keccak_input_canonical read base width _ relation index inside

/-- A concrete stack allocation supplies its exact source buffer without reading any cell. -/
private theorem stack_let_tail (ast : Ast) (read : K → Option E) (env : Env)
    (line : Nat) (name : String) (width : Nat) (rest : List Stmt) (out : Outcome)
    (checked : Block ast read env (.let_ line name (.stackBuf width) :: rest) out) :
    ∃ base, Block ast read (Dsl.bind env name (.buffer base width) none) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases evaluated with
      | stack => exact ⟨_, tail⟩
      | intOnly _ shape =>
        obtain ⟨_, _, shape | shape | shape⟩ := shape <;> cases shape

/-- A successful execution of the actual statement helper proves both advised seed cells canonical. -/
theorem statement_digest_header_canonical (read : K → Option E) (env : Env) (seed0 seed1 : E)
    (first : lookup env "seed_0" = some ⟨.scalar seed0, none⟩)
    (second : lookup env "seed_1" = some ⟨.scalar seed1, none⟩) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env Dsl.Pinned.function97.body out) :
    IsCanonical128 seed0 ∧ IsCanonical128 seed1 := by
  obtain ⟨base, tail⟩ := stack_let_tail Dsl.Pinned.source read env 3986 "cells" 44 _ out checked
  let cellsEnv := Dsl.bind env "cells" (.buffer base 44) none
  have buffer : lookup cellsEnv "cells" = some ⟨.buffer base 44, none⟩ := by
    simp only [cellsEnv, Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
  have seed0Found : lookup cellsEnv "seed_0" = some ⟨.scalar seed0, none⟩ :=
    (lookup_bind_other env "cells" "seed_0" _ _ (by decide)).trans first
  have seed1Found : lookup cellsEnv "seed_1" = some ⟨.scalar seed1, none⟩ :=
    (lookup_bind_other env "cells" "seed_1" _ _ (by decide)).trans second
  obtain ⟨written0, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored0 := header_store Dsl.Pinned.source read cellsEnv base 44 0 3987 "seed_0" seed0
    buffer seed0Found (by decide) written0
  obtain ⟨written1, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored1 := header_store Dsl.Pinned.source read cellsEnv base 44 1 3988 "seed_1" seed1
    buffer seed1Found (by decide) written1
  obtain ⟨_, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  obtain ⟨_, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  obtain ⟨_, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  obtain ⟨_, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  obtain ⟨_, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  obtain ⟨_, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  cases tail with
  | returned statement =>
    cases statement with
    | unroll _ _ _ unrolled =>
      obtain ⟨_, impossible, _⟩ := unroll_preserves _ _ _ _ _ _ unrolled
      cases impossible
  | next statement tail =>
    cases statement with
    | unroll _ _ _ unrolled =>
      obtain ⟨_, sameOut, same⟩ := unroll_preserves _ _ _ _ _ _ unrolled
      cases sameOut
      have preserved := same.trans buffer
      obtain ⟨stateBase, tail⟩ := stack_let_tail Dsl.Pinned.source read _ 4002 "st" 13 _ out tail
      have finalBuffer := (lookup_bind_other _ "st" "cells" (.buffer stateBase 13) none (by decide)).trans preserved
      cases tail with
      | returned statement => cases statement
      | next call tail =>
        obtain ⟨value0, read0, canonical0⟩ := hash_call_canonical read _ base 44 4003 finalBuffer call 0 (by decide)
        obtain ⟨value1, read1, canonical1⟩ := hash_call_canonical read _ base 44 4003 finalBuffer call 1 (by decide)
        have equal0 := Option.some.inj (stored0.symm.trans read0)
        have equal1 := Option.some.inj (stored1.symm.trans read1)
        exact ⟨equal0.symm ▸ canonical0, equal1.symm ▸ canonical1⟩

/-- Scalar ABI transfer preserves the complete extension-field value. -/
private theorem transfer_scalar (read : K → Option E) (actual : E) (formal : Value)
    (checked : Transfer read .scalar (.scalar actual) formal) : formal = .scalar actual := by
  cases formal with
  | scalar value => exact congrArg Value.scalar checked.symm
  | buffer | heapRun | array | keyword => cases checked

/-- The actual statement-digest invocation preserves its two scalar seed parameters and checks canonicality. -/
theorem statement_digest_invoke_canonical (read : K → Option E) (caller : Env)
    (name0 name1 : String) (seed0 seed1 : E) (other : Fin 7 → Expr) (result : List Value)
    (first : lookup caller name0 = some ⟨.scalar seed0, none⟩)
    (second : lookup caller name1 = some ⟨.scalar seed1, none⟩)
    (checked : Invoke Dsl.Pinned.source read caller "statement_digest"
      (.var name0 :: .var name1 :: List.ofFn other) result) :
    IsCanonical128 seed0 ∧ IsCanonical128 seed1 := by
  have expected : Dsl.Pinned.source.function "statement_digest" = some Dsl.Pinned.function97 := by rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    have same := Option.some.inj (found.symm.trans expected)
    cases same
    cases returns
  | body found params specialized source _ _ _ =>
    have same := Option.some.inj (found.symm.trans expected)
    cases same
    change some Dsl.Pinned.function97.body = some _ at specialized
    have bodySame := Option.some.inj specialized
    rw [← bodySame] at source
    cases params with
    | runtime evaluated transfer rest =>
      have actualSame := variable_value Dsl.Pinned.source read caller name0 _ _ first evaluated
      rw [actualSame] at transfer
      have formalSame := transfer_scalar read seed0 _ transfer
      cases formalSame
      cases rest with
      | runtime evaluated transfer rest =>
        have actualSame := variable_value Dsl.Pinned.source read caller name1 _ _ second evaluated
        rw [actualSame] at transfer
        have formalSame := transfer_scalar read seed1 _ transfer
        cases formalSame
        apply statement_digest_header_canonical read _ seed0 seed1 ?_ ?_ _ source
        · simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
        · rw [lookup_bind_other _ "seed_0" "seed_1" _ _ (by decide)]
          simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

end LeanVmSecurity.Recursion.GuestReader.StatementHelper
