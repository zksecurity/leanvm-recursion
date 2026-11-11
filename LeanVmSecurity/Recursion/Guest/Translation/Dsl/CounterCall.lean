/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterPermutation

/-! Byte-counted counter hashes reconstruct the original source intrinsic and its exact length keyword. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CounterCall
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A representable byte-count literal decodes to its original natural count. -/
theorem byteCount_literal (count total : Nat) (representable : count < 2 ^ 64) (inside : count ≤ total) :
    byteCount (some (.scalar (literal count))) total = some count := by
  have decoded : (laneWord ((literal count).limb 0)).toNat = count := by
    change count % 2 ^ 64 = count
    exact Nat.mod_eq_of_lt representable
  simp only [byteCount, decoded, inside, and_self, guard, ↓reduceIte]
  rfl

/-- The original length expression produces its exact source keyword value. -/
theorem length_keyword (ast : Ast) (read : K → Option E) (env : Env) (length : Expr) (count : Nat)
    (evaluated : Eval ast read env length (.scalar (literal count))) :
    Eval ast read env (.call "__kw_len" [length]) (.keyword "len" (.scalar (literal count))) := by
  have keyName : ("__kw_len".drop 5).toString = "len" := by
    rw [String.Slice.toString_eq]
    apply String.ext
    rw [String.toList_copy_drop]
    rfl
  simpa only [keyName] using (Eval.keyword (name := "__kw_len") (by decide) evaluated)

/-- A complete source message and exact four-byte terminal count reconstruct the original cell-hash call. -/
theorem cells (ast : Ast) (read : K → Option E) (env : Env) (message out length : Expr)
    (count : Nat) (representable : 16 * count + 4 < 2 ^ 64)
    (messageValue outValue : Value) (values : Fin (count + 1) → E)
    (messageEval : Eval ast read env message messageValue) (outEval : Eval ast read env out outValue)
    (messageWords : words read messageValue = some (List.ofFn values))
    (lengthEval : Eval ast read env length (.scalar (literal (16 * count + 4))))
    (canonical : ∀ i, IsCanonical128 (values i))
    (output : Output read outValue (sponge (List.ofFn values) (some (16 * count + 4)) (fun _ => 0))) :
    ∃ args, Args ast read env [message, out, .call "__kw_len" [length]] args ∧ KeccakCall read "keccak_cells" args := by
  let keywordValue := Value.keyword "len" (.scalar (literal (16 * count + 4)))
  refine ⟨[messageValue, outValue, keywordValue],
    .cons messageEval (.cons outEval (.cons (length_keyword ast read env length _ lengthEval) .nil)), ?_⟩
  simp only [KeccakCall, ↓reduceIte]
  refine ⟨messageValue, outValue, [keywordValue], List.ofFn values,
    some (.scalar (literal (16 * count + 4))), none, none, rfl, messageWords, ?_, ?_, rfl, rfl, rfl,
    (fun _ => 0), rfl, 16 * count + 4, ?_, output⟩
  · intro empty
    have size := congrArg List.length empty
    simp only [List.length_ofFn, List.length_nil] at size
    omega
  · intro value member
    obtain ⟨i, same⟩ := List.mem_ofFn.mp member
    exact same ▸ canonical i
  · exact byteCount_literal _ _ representable (by rw [List.length_ofFn]; omega)

/-- Two original two-cell operands retain the same byte-counted four-byte counter hash. -/
theorem short (ast : Ast) (read : K → Option E) (env : Env) (a b out length : Expr)
    (leftValue rightValue outValue : Value) (values : Fin 4 → E)
    (leftEval : Eval ast read env a leftValue) (rightEval : Eval ast read env b rightValue)
    (outEval : Eval ast read env out outValue)
    (leftWords : words read leftValue = some (List.ofFn fun i : Fin 2 => values ⟨i.val, by omega⟩))
    (rightWords : words read rightValue = some (List.ofFn fun i : Fin 2 => values ⟨2 + i.val, by omega⟩))
    (lengthEval : Eval ast read env length (.scalar (literal 52)))
    (canonical : ∀ i, IsCanonical128 (values i))
    (output : Output read outValue (sponge (List.ofFn values) (some 52) (fun _ => 0))) :
    ∃ args, Args ast read env [a, b, out, .call "__kw_len" [length]] args ∧ KeccakCall read "keccak" args := by
  let keywordValue := Value.keyword "len" (.scalar (literal 52))
  refine ⟨[leftValue, rightValue, outValue, keywordValue],
    .cons leftEval (.cons rightEval (.cons outEval (.cons (length_keyword ast read env length _ lengthEval) .nil))), ?_⟩
  have allCells : (List.ofFn fun i : Fin 2 => values ⟨i.val, by omega⟩) ++
      (List.ofFn fun i : Fin 2 => values ⟨2 + i.val, by omega⟩) ++ [] = List.ofFn values := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, List.append_nil]
    rfl
  simp only [KeccakCall, ↓reduceIte]
  refine ⟨leftValue, rightValue, outValue, [keywordValue], _, _, none, some (.scalar (literal 52)), none,
    rfl, leftWords, by simp only [List.length_ofFn], rightWords, by simp only [List.length_ofFn],
    rfl, rfl, rfl, [], rfl, ?_⟩
  rw [allCells]
  refine ⟨?_, 52, byteCount_literal _ _ (by decide) (by simp only [List.length_ofFn]; decide), output⟩
  intro value member
  obtain ⟨i, same⟩ := List.mem_ofFn.mp member
  exact same ▸ canonical i

end LeanVmSecurity.Recursion.Translation.Dsl.CounterCall
