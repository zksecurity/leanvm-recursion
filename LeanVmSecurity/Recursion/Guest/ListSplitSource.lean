/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Counts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! The original list-split assertions supply bounded exponents and the exact input reconstruction. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ListSplitSource
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- An ordinary binding exposes its actual evaluation and continuation. -/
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

/-- Actual bounded-power assertions fix the selected variable and preserve the continuation. -/
private theorem bounded_tail (read : K → Option E) (env : Env) (name : String)
    (value : Value) (metadata : Option Nat) (line bound : Nat) (rest : List Stmt) (out : Outcome)
    (binding : lookup env name = some ⟨value, metadata⟩)
    (checked : Block Pinned.source read env (.assertLt line (.var name) (.const bound) :: rest) out) :
    ∃ k, k < bound ∧ value = .scalar (ofK (gpow k)) ∧ Block Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | assertLt evaluated upper =>
      exact ⟨_, upper, (variable_value _ _ _ _ _ _ binding evaluated).symm, tail⟩

/-- Literal powers of actual scalar parameters retain their ordinary natural exponents. -/
private theorem power_value (read : K → Option E) (env : Env) (name : String)
    (value : E) (metadata : Option Nat) (exponent : Nat) (small : exponent < 2 ^ 128) (actual : E)
    (binding : lookup env name = some ⟨.scalar value, metadata⟩)
    (checked : Eval Pinned.source read env (.pow (.var name) (.lit exponent)) (.scalar actual)) :
    actual = value ^ exponent := by
  cases checked with
  | pow evaluated number _ =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ binding evaluated)
    have expected : integer Pinned.source env (.lit exponent) = some exponent := by
      simp only [integer, Dsl.bounded, small, ↓reduceIte]
    cases Option.some.inj (number.symm.trans expected)
    rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The split product adds the three ordinary bounded exponents without losing their ordering. -/
private theorem product (b q r : Nat) :
    ofK (gpow b) ^ 136 * ofK (gpow q) ^ 17 * ofK (gpow r) =
      ofK (gpow (136 * b + 17 * q + r)) := by
  have power (a : K) (n : Nat) : ofK (a ^ n) = ofK a ^ n := map_pow (algebraMap K E) a n
  rw [← power, ← power, ← ofK_mul, ← ofK_mul]
  simp only [gpow, ← pow_mul, ← pow_add]
  congr 2
  omega

/-- The actual source equality and return bind the input count and all three returned powers. -/
private theorem tail_split (read : K → Option E) (env : Env) (count : E) (b q r : Nat)
    (mb mq mr : Option Nat) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar count, none⟩)
    (bigs : lookup env "bigs" = some ⟨.scalar (ofK (gpow b)), mb⟩)
    (groups : lookup env "groups" = some ⟨.scalar (ofK (gpow q)), mq⟩)
    (residual : lookup env "rest" = some ⟨.scalar (ofK (gpow r)), mr⟩)
    (checked : Block Pinned.source read env
      [.assertEq 4035 (.mul (.mul (.pow (.var "bigs") (.lit 136))
        (.pow (.var "groups") (.lit 17))) (.var "rest")) (.var "n_g"),
       .return_ 4036 [.var "bigs", .var "groups", .var "rest"]] out) :
    count = ofK (gpow (136 * b + 17 * q + r)) ∧
      out = .returned [.scalar (ofK (gpow b)), .scalar (ofK (gpow q)), .scalar (ofK (gpow r))] := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | assertEq left right same =>
      cases Value.scalar.inj (variable_value _ _ _ _ _ _ input right)
      have calculated : count = ofK (gpow (136 * b + 17 * q + r)) := by
        rw [← same]
        cases left with
        | mul first last =>
          cases Value.scalar.inj (variable_value _ _ _ _ _ _ residual last)
          cases first with
          | mul first second =>
            rw [power_value read env "bigs" _ mb 136 (by decide) _ bigs first,
              power_value read env "groups" _ mq 17 (by decide) _ groups second]
            exact product b q r
          | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
        | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
      refine ⟨calculated, ?_⟩
      cases tail with
      | next statement _ => cases statement
      | returned statement =>
        cases statement with
        | return_ args =>
          cases args with
          | cons first args =>
            cases variable_value _ _ _ _ _ _ bigs first
            cases args with
            | cons second args =>
              cases variable_value _ _ _ _ _ _ groups second
              cases args with
              | cons third args =>
                cases variable_value _ _ _ _ _ _ residual third
                cases args
                rfl

/-- Actual original list-split execution returns three bounded powers reconstructing its input. -/
theorem body_split (read : K → Option E) (env : Env) (count : E) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar count, none⟩)
    (checked : Block Pinned.source read env Pinned.function99.body out) :
    ∃ b q r : Nat, b < 65536 ∧ q < 8 ∧ r < 17 ∧
      count = ofK (gpow (136 * b + 17 * q + r)) ∧
      out = .returned [.scalar (ofK (gpow b)), .scalar (ofK (gpow q)), .scalar (ofK (gpow r))] := by
  obtain ⟨split, _, tail⟩ := let_tail read env 4025 "split" _ _ out (by intro es same; cases same) checked
  cases tail with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | hint _ =>
      obtain ⟨bigs, _, tail⟩ := let_tail read _ 4027 "bigs" _ _ out (by intro es same; cases same) tail
      obtain ⟨groups, _, tail⟩ := let_tail read _ 4028 "groups" _ _ out (by intro es same; cases same) tail
      obtain ⟨residual, _, tail⟩ := let_tail read _ 4029 "rest" _ _ out (by intro es same; cases same) tail
      obtain ⟨r, rBound, same, tail⟩ := bounded_tail read _ "rest" residual _ 4030 17 _ out (by rfl) tail
      cases same
      obtain ⟨q, qBound, same, tail⟩ := bounded_tail read _ "groups" groups _ 4031 8 _ out (by rfl) tail
      cases same
      obtain ⟨b, bBound, same, tail⟩ := bounded_tail read _ "bigs" bigs _ 4032 65536 _ out (by rfl) tail
      cases same
      obtain ⟨reconstructed, returned⟩ := tail_split read _ count b q r _ _ _ out
        (checked := tail) (by exact input) (by rfl) (by rfl) (by rfl)
      exact ⟨b, q, r, bBound, qBound, rBound, reconstructed, returned⟩

/-- Scalar ABI transfer preserves its actual field value. -/
private theorem transfer_scalar (read : K → Option E) (actual : E) (formal : Value)
    (checked : Transfer read .scalar (.scalar actual) formal) : formal = .scalar actual := by
  cases formal with
  | scalar value => exact congrArg Value.scalar checked.symm
  | buffer | heapRun | array | keyword => cases checked

/-- The three-scalar return ABI preserves the ordered split outputs. -/
private theorem transfer_results (read : K → Option E) (a b c : E) (result : List Value)
    (width : result.length = 3)
    (checked : List.Forall₂ (fun shape values => Transfer read shape values.1 values.2)
      [.scalar, .scalar, .scalar] ([.scalar a, .scalar b, .scalar c].zip result)) :
    result = [.scalar a, .scalar b, .scalar c] := by
  cases result with
  | nil => cases width
  | cons x xs =>
    cases xs with
    | nil => cases width
    | cons y ys =>
      cases ys with
      | nil => cases width
      | cons z zs =>
        have empty : zs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at width; omega)
        cases empty
        cases checked with
        | cons first tail =>
          cases tail with
          | cons second tail =>
            cases tail with
            | cons third _ =>
              rw [transfer_scalar read a x first, transfer_scalar read b y second,
                transfer_scalar read c z third]

/-- Actual invocation of the original list split returns bounded exponents reconstructing its scalar argument. -/
theorem invoke_split (read : K → Option E) (caller : Env) (argument : Expr)
    (count : E) (result : List Value)
    (identifies : ∀ value, Eval Pinned.source read caller argument value → value = .scalar count)
    (checked : Invoke Pinned.source read caller "list_split" [argument] result) :
    ∃ b q r : Nat, b < 65536 ∧ q < 8 ∧ r < 17 ∧
      count = ofK (gpow (136 * b + 17 * q + r)) ∧
      result = [.scalar (ofK (gpow b)), .scalar (ofK (gpow q)), .scalar (ofK (gpow r))] := by
  have expected : Pinned.source.function "list_split" = some Pinned.function99 := rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found params specialized source transfers _ width =>
    cases Option.some.inj (found.symm.trans expected)
    change some Pinned.function99.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | runtime evaluated transfer rest =>
      rw [identifies _ evaluated] at transfer
      cases transfer_scalar read count _ transfer
      cases rest
      obtain ⟨b, q, r, bBound, qBound, rBound, reconstructed, returned⟩ :=
        body_split read _ count _ (by rfl) source
      rw [Outcome.returned.inj returned] at transfers
      exact ⟨b, q, r, bBound, qBound, rBound, reconstructed,
        transfer_results read _ _ _ result width transfers⟩

/-- Below the generator order, bounded split powers identify the ordinary input count exactly. -/
theorem count_eq (n b q r : Nat) (nBound : n < 2 ^ 64 - 1)
    (bBound : b < 65536) (qBound : q < 8) (rBound : r < 17)
    (reconstructed : ofK (gpow n) = ofK (gpow (136 * b + 17 * q + r))) :
    n = 136 * b + 17 * q + r := by
  have splitBound : 136 * b + 17 * q + r < 2 ^ 64 - 1 := by omega
  exact gpow_injOn nBound splitBound (ofK_injective reconstructed)

/-- An actual split invocation at a bounded input count supplies its ordinary quotient and remainder decomposition. -/
theorem invoke_count (read : K → Option E) (caller : Env) (argument : Expr)
    (n : Nat) (nBound : n < 2 ^ 64 - 1) (result : List Value)
    (identifies : ∀ value, Eval Pinned.source read caller argument value → value = .scalar (ofK (gpow n)))
    (checked : Invoke Pinned.source read caller "list_split" [argument] result) :
    ∃ b q r : Nat, b < 65536 ∧ q < 8 ∧ r < 17 ∧ n = 136 * b + 17 * q + r ∧
      result = [.scalar (ofK (gpow b)), .scalar (ofK (gpow q)), .scalar (ofK (gpow r))] := by
  obtain ⟨b, q, r, bBound, qBound, rBound, reconstructed, returned⟩ :=
    invoke_split read caller argument _ result identifies checked
  exact ⟨b, q, r, bBound, qBound, rBound,
    count_eq n b q r nBound bBound qBound rBound reconstructed, returned⟩

end LeanVmSecurity.Recursion.GuestReader.ListSplitSource
