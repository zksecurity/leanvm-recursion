/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Counts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! The original zero-state initializer supplies every physical lane of the initial sponge state. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ZeroState
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The original initializer's unrolled store body. -/
def stores : List Stmt := [.store 4017 (.var "chain") (.genPow (.var "k")) (.lit 0)]

/-- One actual zero store preserves its environment and certifies the exact physical product address. -/
private theorem store_read (read : K → Option E) (env : Env) (pointer : E)
    (k : Nat) (small : k < 13) (out : Outcome)
    (binding : lookup env "chain" = some ⟨.scalar pointer, none⟩)
    (checked : Dsl.Statement Pinned.source read env
      (.store 4017 (.var "chain") (.genPow (.lit k)) (.lit 0)) out) :
    out = .next env ∧ IsInK (pointer * ofK (gpow k)) ∧
      read ((pointer * ofK (gpow k)).limb 0) = some 0 := by
  cases checked with
  | storeStack _ selected _ _ _ =>
    cases variable_value _ _ _ _ _ _ binding selected
  | storeHeap value selected offset inside accessed =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ binding selected)
    cases value with
    | lit _ =>
      cases offset with
      | genPow actual _ =>
        have expected : integer Pinned.source env (.lit k) = some k := by
          simp only [integer, Dsl.bounded, show k < 2 ^ 128 by omega, ↓reduceIte]
        cases Option.some.inj (actual.symm.trans expected)
        exact ⟨rfl, inside, accessed⟩
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
    | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A single actual initialization iteration falls through with its exact physical zero read. -/
private theorem iteration (read : K → Option E) (env : Env) (pointer : E)
    (k : Nat) (small : k < 13) (out : Outcome)
    (binding : lookup env "chain" = some ⟨.scalar pointer, none⟩)
    (checked : Block Pinned.source read env (substituteBlock "k" (.lit k) stores) out) :
    out = .next env ∧ IsInK (pointer * ofK (gpow k)) ∧
      read ((pointer * ofK (gpow k)).limb 0) = some 0 := by
  simp only [stores, substituteBlock, Stmt.substitute, Stmt.binds, Expr.substitute] at checked
  dsimp at checked
  change Block Pinned.source read env
    [.store 4017 (.var "chain") (.genPow (.lit k)) (.lit 0)] out at checked
  cases checked with
  | returned statement =>
    obtain ⟨impossible, _⟩ := store_read read env pointer k small _ binding statement
    cases impossible
  | next statement tail =>
    obtain ⟨same, inside, accessed⟩ := store_read read env pointer k small _ binding statement
    cases same
    cases tail
    exact ⟨rfl, inside, accessed⟩

/-- All actual unrolled stores retain the caller's pointer and initialize every selected cell. -/
private theorem unroll_reads (read : K → Option E) (env : Env) (pointer : E)
    (lo hi : Nat) (upper : hi ≤ 13) (out : Outcome)
    (binding : lookup env "chain" = some ⟨.scalar pointer, none⟩)
    (checked : Unroll Pinned.source read env "k" stores lo hi out) :
    out = .next env ∧ ∀ k, lo ≤ k → k < hi →
      IsInK (pointer * ofK (gpow k)) ∧ read ((pointer * ofK (gpow k)).limb 0) = some 0 := by
  suffices all : ∀ count lo hi env out, hi - lo = count → hi ≤ 13 →
      lookup env "chain" = some ⟨.scalar pointer, none⟩ →
      Unroll Pinned.source read env "k" stores lo hi out →
      out = .next env ∧ ∀ k, lo ≤ k → k < hi →
        IsInK (pointer * ofK (gpow k)) ∧ read ((pointer * ofK (gpow k)).limb 0) = some 0 by
    exact all (hi - lo) lo hi env out rfl upper binding checked
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro lo hi env out gap upper binding checked
    cases checked with
    | done => exact ⟨rfl, fun _ left right => (by omega)⟩
    | step active first tail =>
      obtain ⟨same, inside, accessed⟩ := iteration read env pointer lo (by omega) _ binding first
      cases same
      obtain ⟨outcome, later⟩ := ih (hi - (lo + 1)) (by omega) (lo + 1) hi env out rfl upper binding tail
      refine ⟨outcome, ?_⟩
      intro k left right
      by_cases first : k = lo
      · simpa only [first] using And.intro inside accessed
      · exact later k (by omega) right
    | returned active first =>
      obtain ⟨impossible, _⟩ := iteration read env pointer lo (by omega) _ binding first
      cases impossible

/-- Original function98 execution initializes all thirteen cells and returns no values. -/
theorem body_reads (read : K → Option E) (env : Env) (pointer : E) (out : Outcome)
    (binding : lookup env "chain" = some ⟨.scalar pointer, none⟩)
    (checked : Block Pinned.source read env Pinned.function98.body out) :
    out = .returned [] ∧ ∀ i : Fin 13,
      IsInK (pointer * ofK (gpow i.val)) ∧ read ((pointer * ofK (gpow i.val)).limb 0) = some 0 := by
  have unroll : ∀ outcome, Dsl.Statement Pinned.source read env
      (.unroll 4016 "k" (.lit 0) (.lit 13) stores) outcome →
      outcome = .next env ∧ ∀ i : Fin 13,
        IsInK (pointer * ofK (gpow i.val)) ∧ read ((pointer * ofK (gpow i.val)).limb 0) = some 0 := by
    intro outcome statement
    cases statement with
    | unroll left right _ actual =>
      have lo : integer Pinned.source env (.lit 0) = some 0 := rfl
      have hi : integer Pinned.source env (.lit 13) = some 13 := rfl
      cases Option.some.inj (left.symm.trans lo)
      cases Option.some.inj (right.symm.trans hi)
      obtain ⟨same, reads⟩ := unroll_reads read env pointer 0 13 (by omega) outcome binding actual
      exact ⟨same, fun i => reads i.val (by omega) i.isLt⟩
  cases checked with
  | returned statement =>
    obtain ⟨impossible, _⟩ := unroll _ statement
    cases impossible
  | next statement tail =>
    obtain ⟨same, reads⟩ := unroll _ statement
    cases same
    cases tail with
    | next statement _ => cases statement
    | returned statement =>
      cases statement with
      | return_ args =>
        cases args
        exact ⟨rfl, reads⟩

/-- Thirteen guarded physical zero reads form the exact source heap-run words. -/
theorem words_of_reads (read : K → Option E) (pointer : E)
    (actual : ∀ i : Fin 13, IsInK (pointer * ofK (gpow i.val)) ∧
      read ((pointer * ofK (gpow i.val)).limb 0) = some 0) :
    words read (.heapRun pointer 13) = some (List.replicate 13 0) := by
  have field (i : Nat) (bound : i < 13) : readField read (pointer * ofK (gpow i)) = some 0 := by
    simp only [readField, guard, (actual ⟨i, bound⟩).1, ↓reduceIte]
    exact (actual ⟨i, bound⟩).2
  rw [words, show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide]
  simp only [List.mapM_cons, List.mapM_nil, field 0 (by decide), field 1 (by decide), field 2 (by decide), field 3 (by decide), field 4 (by decide),
    field 5 (by decide), field 6 (by decide), field 7 (by decide), field 8 (by decide), field 9 (by decide), field 10 (by decide), field 11 (by decide), field 12 (by decide)]
  rfl

/-- The actual original initializer supplies every zero-state read and the complete heap-run encoding. -/
theorem body_words (read : K → Option E) (env : Env) (pointer : E) (out : Outcome)
    (binding : lookup env "chain" = some ⟨.scalar pointer, none⟩)
    (checked : Block Pinned.source read env Pinned.function98.body out) :
    out = .returned [] ∧
      (∀ i : Fin 13, IsInK (pointer * ofK (gpow i.val)) ∧
        read ((pointer * ofK (gpow i.val)).limb 0) = some 0) ∧
      words read (.heapRun pointer 13) = some (List.replicate 13 0) := by
  obtain ⟨outcome, actual⟩ := body_reads read env pointer out binding checked
  exact ⟨outcome, actual, words_of_reads read pointer actual⟩

/-- Original inline invocation preserves its actual scalar pointer and executes all thirteen stores. -/
theorem invoke_words (read : K → Option E) (caller : Env) (argument : Expr)
    (pointer : E) (result : List Value)
    (identifies : ∀ value, Eval Pinned.source read caller argument value → value = .scalar pointer)
    (checked : Invoke Pinned.source read caller "zero_state" [argument] result) :
    result = [] ∧
      (∀ i : Fin 13, IsInK (pointer * ofK (gpow i.val)) ∧
        read ((pointer * ofK (gpow i.val)).limb 0) = some 0) ∧
      words read (.heapRun pointer 13) = some (List.replicate 13 0) := by
  have expected : Pinned.source.function "zero_state" = some Pinned.function98 := rfl
  cases checked with
  | body found params specialized source transferred _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    change some Pinned.function98.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | inlineScalar evaluated rest =>
      cases identifies _ evaluated
      cases rest
      obtain ⟨outcome, actual, words⟩ := body_words read _ pointer _ (by rfl) source
      have returned := Outcome.returned.inj outcome
      change _ = result at transferred
      exact ⟨transferred.symm.trans returned, actual, words⟩
  | fallthrough found _ params specialized source =>
    cases Option.some.inj (found.symm.trans expected)
    change some Pinned.function98.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | inlineScalar evaluated rest =>
      cases identifies _ evaluated
      cases rest
      obtain ⟨impossible, _⟩ := body_reads read _ pointer _ (by rfl) source
      cases impossible

end LeanVmSecurity.Recursion.GuestReader.ZeroState
