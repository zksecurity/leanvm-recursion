/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.HashStream
public import LeanVmSecurity.Recursion.Guest.Counts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! The original empty claim-list branch reads and returns the exact empty-message digest. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ClaimListEmpty
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A literal expression has its exact scalar value. -/
private theorem literal_value (read : K → Option E) (env : Env) (n : Nat) (actual : Value)
    (checked : Eval Pinned.source read env (.lit n) actual) : actual = .scalar (literal n) := by
  cases checked with
  | lit _ => rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The original two-zero literal list supplies exactly two zero cells. -/
private theorem zero_pair (read : K → Option E) (env : Env) (actual : Value)
    (checked : Eval Pinned.source read env (.listLit [.lit 0, .lit 0]) actual) :
    actual = .array [0, 0] := by
  cases checked with
  | list values =>
    cases values with
    | cons first rest =>
      cases Value.scalar.inj (literal_value read env 0 _ first)
      cases rest with
      | cons second rest =>
        cases Value.scalar.inj (literal_value read env 0 _ second)
        cases rest
        rfl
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

/-- The exact empty-byte intrinsic fixes every cell of its actual output buffer. -/
theorem intrinsic_reads (read : K → Option E) (dest : K)
    (checked : KeccakCall read "keccak" [.array [0, 0], .array [0, 0], .buffer dest 13,
      .keyword "len" (.scalar 0)]) :
    ∀ i : Fin 13, read (dest * gpow i.val) = some (sponge [] (some 0) (fun _ => 0) i) := by
  simp only [KeccakCall, ↓reduceIte] at checked
  obtain ⟨a, b, output, rest, cellsA, cellsB, tail, len, cap, args, first, _, second, _,
    tailEq, lenEq, capEq, cellsT, trailing, _, output⟩ := checked
  cases args
  change some [0, 0] = some cellsA at first
  change some [0, 0] = some cellsB at second
  cases Option.some.inj first
  cases Option.some.inj second
  change some none = some tail at tailEq
  change some (some (.scalar 0)) = some len at lenEq
  change some none = some cap at capEq
  cases Option.some.inj tailEq
  cases Option.some.inj lenEq
  cases Option.some.inj capEq
  change cellsT = [] at trailing
  cases trailing
  change ∃ n, some 0 = some n ∧ Output read (.buffer dest 13)
    (sponge ([0, 0] ++ [0, 0] ++ []) (some n) (fun _ => 0)) at output
  obtain ⟨n, same, width, _, size, actual⟩ := output
  cases Option.some.inj same
  cases size
  rw [HashStream.zero_length] at actual
  exact fun i => actual i i.isLt

/-- Actual source call 4045 reads its allocated output and hashes the empty byte string. -/
theorem call_reads (read : K → Option E) (env : Env) (dest : K) (out : Outcome)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.call 4045 "keccak" [.listLit [.lit 0, .lit 0], .listLit [.lit 0, .lit 0],
        .var "digest", .call "__kw_len" [.lit 0]]) out) :
    out = .next env ∧
      ∀ i : Fin 13, read (dest * gpow i.val) = some (sponge [] (some 0) (fun _ => 0) i) := by
  cases checked with
  | call invoked =>
    have absent : Pinned.source.function "keccak" = none := rfl
    cases invoked with
    | body found _ _ _ _ _ _ | fallthrough found _ _ _ _ => rw [absent] at found; cases found
  | intrinsic args checked =>
    cases args with
    | cons first args =>
      cases zero_pair read env _ first
      cases args with
      | cons second args =>
        cases zero_pair read env _ second
        cases args with
        | cons selected args =>
          cases variable_value _ _ _ _ _ _ destination selected
          cases args with
          | cons length args =>
            cases zero_keyword read env _ length
            cases args
            exact ⟨rfl, intrinsic_reads read dest checked⟩

/-- The empty source sponge's first two cells are the ordered empty claim-list digest. -/
theorem empty_digest :
    [sponge [] (some 0) (fun _ => 0) 0, sponge [] (some 0) (fun _ => 0) 1] =
      Commit.digestScalars (claimListDigest []) := HashBytes.sponge_digest []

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


/-- The original empty arm contains precisely the zero-length intrinsic call. -/
private def emptyBranch : List Stmt :=
  [.call 4045 "keccak" [.listLit [.lit 0, .lit 0], .listLit [.lit 0, .lit 0],
    .var "digest", .call "__kw_len" [.lit 0]]]

/-- Executing the empty arm preserves its lexical environment and fixes its physical digest. -/
private theorem empty_reads (read : K → Option E) (env : Env) (dest : K) (out : Outcome)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (checked : Block Pinned.source read env emptyBranch out) :
    out = .next env ∧
      ∀ i : Fin 13, read (dest * gpow i.val) = some (sponge [] (some 0) (fun _ => 0) i) := by
  cases checked with
  | returned statement =>
    obtain ⟨impossible, _⟩ := call_reads read env dest _ destination statement
    cases impossible
  | next statement tail =>
    obtain ⟨same, actual⟩ := call_reads read env dest _ destination statement
    cases same
    cases tail
    exact ⟨rfl, actual⟩

/-- An actual runtime count of one selects the empty arm without inspecting its message pointer. -/
private theorem branch_reads (read : K → Option E) (env : Env) (dest : K)
    (nonempty : List Stmt) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar 1, none⟩)
    (destination : lookup env "digest" = some ⟨.buffer dest 13, none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.if_ 4044 true (.var "n_g") (.lit 1) emptyBranch nonempty false) out) :
    out = .next env ∧
      ∀ i : Fin 13, read (dest * gpow i.val) = some (sponge [] (some 0) (fun _ => 0) i) := by
  cases checked with
  | ifConst left _ _ =>
    simp only [integer, input, Option.bind_some] at left
    cases left
  | ifRuntime _ left right selected =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ input left)
    cases Value.scalar.inj (literal_value read env 1 _ right)
    change Block Pinned.source read env emptyBranch _ at selected
    exact ⟨rfl, (empty_reads read env dest _ destination selected).2⟩
  | ifReturn _ left right selected =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ input left)
    cases Value.scalar.inj (literal_value read env 1 _ right)
    change Block Pinned.source read env emptyBranch _ at selected
    cases (empty_reads read env dest _ destination selected).1

/-- A source statement proved to preserve its environment exposes the following block. -/
private theorem unchanged_tail (read : K → Option E) (env : Env) (stmt : Stmt)
    (rest : List Stmt) (out : Outcome)
    (preserves : ∀ result, Translation.Dsl.Statement Pinned.source read env stmt result → result = .next env)
    (checked : Block Pinned.source read env (stmt :: rest) out) :
    Translation.Dsl.Statement Pinned.source read env stmt (.next env) ∧
      Block Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases preserves _ statement
  | next statement tail =>
    cases preserves _ statement
    exact ⟨statement, tail⟩

/-- Original empty claim-list execution returns its actual empty digest, with all physical output reads. -/
theorem body_hash (read : K → Option E) (env : Env) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar 1, none⟩)
    (checked : Block Pinned.source read env Pinned.function100.body out) :
    ∃ dest : K,
      (∀ i : Fin 13, read (dest * gpow i.val) = some (sponge [] (some 0) (fun _ => 0) i)) ∧
      out = .returned ((Commit.digestScalars (claimListDigest [])).map Value.scalar) := by
  obtain ⟨dest, tail⟩ := stack_let_tail read env 4043 "digest" 13 _ out checked
  let allocated := bind env "digest" (.buffer dest 13) none
  have destination : lookup allocated "digest" = some ⟨.buffer dest 13, none⟩ := by rfl
  have count : lookup allocated "n_g" = some ⟨.scalar 1, none⟩ := input
  obtain ⟨step, tail⟩ := unchanged_tail read allocated _ _ out
    (fun result checked => (branch_reads read allocated dest _ result count destination checked).1) tail
  have actual := (branch_reads read allocated dest _ _ count destination step).2
  refine ⟨dest, actual, ?_⟩
  rw [← empty_digest]
  cases tail with
  | next statement _ => cases statement
  | returned statement =>
    cases statement with
    | return_ args =>
      cases args with
      | cons first args =>
        cases index_value read allocated dest 0 (by decide) _ _ destination (actual 0) first
        cases args with
        | cons second args =>
          cases index_value read allocated dest 1 (by decide) _ _ destination (actual 1) second
          cases args
          rfl

/-- Scalar ABI transfer preserves its actual field value. -/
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

/-- Actual empty-list invocation returns the empty-message digest without reading the entries pointer. -/
theorem invoke_hash (read : K → Option E) (caller : Env) (entriesExpr countExpr : Expr)
    (result : List Value)
    (empty : ∀ value, Eval Pinned.source read caller countExpr value → value = .scalar 1)
    (checked : Invoke Pinned.source read caller "claim_list_digest" [entriesExpr, countExpr] result) :
    ∃ dest : K,
      (∀ i : Fin 13, read (dest * gpow i.val) = some (sponge [] (some 0) (fun _ => 0) i)) ∧
      result = (Commit.digestScalars (claimListDigest [])).map Value.scalar := by
  have expected : Pinned.source.function "claim_list_digest" = some Pinned.function100 := rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found params specialized source transfers _ width =>
    cases Option.some.inj (found.symm.trans expected)
    change some Pinned.function100.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | runtime _ _ rest =>
      cases rest with
      | runtime evaluated transfer rest =>
        rw [empty _ evaluated] at transfer
        cases transfer_scalar read 1 _ transfer
        cases rest
        obtain ⟨dest, actual, returned⟩ := body_hash read _ _ (by rfl) source
        rw [Outcome.returned.inj returned] at transfers
        refine ⟨dest, actual, ?_⟩
        rw [← empty_digest] at transfers ⊢
        exact transfer_results read _ _ result width transfers

end LeanVmSecurity.Recursion.GuestReader.ClaimListEmpty
