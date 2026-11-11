/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.HashBytes
public import LeanVmSecurity.Recursion.Guest.StatementPacking

/-! The original statement helper returns the hash of its ordered header and complete carried payload. -/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.StatementHash
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Names of the eight original statement-hash header parameters, in wire order. -/
def headerNames : Fin 8 → String :=
  !["seed_0", "seed_1", "xd_0", "xd_1", "sd_0", "sd_1", "da_0", "da_1"]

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


/-- Scalar ABI transfer preserves the complete extension-field value. -/
private theorem transfer_scalar (read : K → Option E) (actual : E) (formal : Value)
    (checked : Transfer read .scalar (.scalar actual) formal) : formal = .scalar actual := by
  cases formal with
  | scalar value => exact congrArg Value.scalar checked.symm
  | buffer | heapRun | array | keyword => cases checked


/-- A chronological run of packed cells retains the complete ordered list of input pairs. -/
private theorem payload_words (read : K → Option E) (base : K) (deferred : E)
    (pairs : List (E × E)) (lo : Nat)
    (actual : ∀ p : Fin pairs.length, StatementPacking.PairAt read base deferred (lo + p.val)
      pairs[p.val].1 pairs[p.val].2) :
    (List.range' (8 + 3 * lo) (3 * pairs.length)).mapM (fun i => read (base * gpow i)) =
      some (StatementPacking.messageCells pairs) := by
  induction pairs generalizing lo with
  | nil => rfl
  | cons pair pairs ih =>
    have head := actual ⟨0, by simp only [List.length_cons]; omega⟩
    simp only [Nat.add_zero, List.getElem_cons_zero] at head
    have tail : ∀ p : Fin pairs.length, StatementPacking.PairAt read base deferred (lo + 1 + p.val)
        pairs[p.val].1 pairs[p.val].2 := by
      intro p
      have fact := actual ⟨p.val + 1, by simp only [List.length_cons]; omega⟩
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using fact
    have rest := ih (lo + 1) tail
    rw [show 3 * (pair :: pairs).length = 3 * pairs.length + 1 + 1 + 1 by
      simp only [List.length_cons]; omega]
    simp only [List.range'_succ, List.mapM_cons]
    rw [head.stored0, head.stored1]
    rw [show 8 + 3 * lo + 1 + 1 = 8 + 3 * lo + 2 by omega, head.stored2]
    rw [show 8 + 3 * lo + 1 + 1 + 1 = 8 + 3 * (lo + 1) by omega, rest]
    rfl

/-- The ordinary two-argument intrinsic hashes every cell with zero initial state and full byte length. -/
private theorem keccak_cells_output (read : K → Option E) (base stateBase : K)
    (cells : List E)
    (message : words read (.buffer base 44) = some cells)
    (checked : KeccakCall read "keccak_cells" [.buffer base 44, .buffer stateBase 13]) :
    (∀ cell ∈ cells, IsCanonical128 cell) ∧
      ∀ i : Fin 13, read (stateBase * gpow i.val) =
        some (sponge cells (some (16 * cells.length)) (fun _ => 0) i) := by
  simp only [KeccakCall, show "keccak_cells" ≠ "keccak" from by decide, ↓reduceIte] at checked
  obtain ⟨a, b, rest, actual, len, state, final, args, accessed, _, canonical,
    length, initial, finish, start, starting, output⟩ := checked
  cases args
  cases Option.some.inj (accessed.symm.trans message)
  change some none = some len at length
  change some none = some state at initial
  change some none = some final at finish
  cases Option.some.inj length
  cases Option.some.inj initial
  cases Option.some.inj finish
  change start = (fun _ => 0) at starting
  cases starting
  change ∃ n, some (16 * cells.length) = some n ∧ Output read (.buffer stateBase 13)
    (sponge cells (some n) (fun _ => 0)) at output
  obtain ⟨n, same, width, allowed, size, reads⟩ := output
  cases Option.some.inj same
  cases size
  exact ⟨canonical, fun i => reads i i.isLt⟩

/-- A direct stack-index return reads the exact scalar constrained by the hash output. -/
private theorem index_value (read : K → Option E) (env : Env) (base : K)
    (i : Nat) (small : i < 2 ^ 128) (value : E) (actual : Value)
    (buffer : lookup env "st" = some ⟨.buffer base 13, none⟩)
    (accessed : read (base * gpow i) = some value)
    (checked : Eval Dsl.Pinned.source read env (.index (.var "st") (.lit i)) actual) :
    actual = .scalar value := by
  cases checked with
  | stackIndex selected number _ found =>
    obtain ⟨rfl, rfl⟩ := Value.buffer.inj (variable_value _ _ _ _ _ _ buffer selected)
    have expected : integer Dsl.Pinned.source env (.lit i) = some i := by
      simp only [integer, Dsl.bounded, small, ↓reduceIte]
    cases Option.some.inj (number.symm.trans expected)
    cases Option.some.inj (found.symm.trans accessed)
    rfl
  | arrayIndex selected _ _ | heapIndex selected _ _ _ =>
    cases variable_value _ _ _ _ _ _ buffer selected
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A call falls through without changing its caller's lexical bindings. -/
private theorem call_tail (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (args : List Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.call line name args :: rest) out) :
    Dsl.Statement Dsl.Pinned.source read env (.call line name args) (.next env) ∧
      Block Dsl.Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | call called => exact ⟨.call called, tail⟩
    | intrinsic args relation => exact ⟨.intrinsic args relation, tail⟩

/-- The actual source tail hashes its complete buffer and returns the first two constrained cells. -/
private theorem tail_hash (read : K → Option E) (env : Env) (base : K)
    (cells : List E) (out : Outcome)
    (buffer : lookup env "cells" = some ⟨.buffer base 44, none⟩)
    (message : words read (.buffer base 44) = some cells)
    (checked : Block Dsl.Pinned.source read env
      [.let_ 4002 "st" (.stackBuf 13),
       .call 4003 "keccak_cells" [.var "cells", .var "st"],
       .return_ 4004 [.index (.var "st") (.lit 0), .index (.var "st") (.lit 1)]] out) :
    (∀ cell ∈ cells, IsCanonical128 cell) ∧
      out = .returned ((Commit.digestScalars
        (Commit.hash ⟨(cells.flatMap Translation.Dsl.cellBytes).toArray⟩)).map Value.scalar) := by
  obtain ⟨stateBase, tail⟩ := stack_let_tail Dsl.Pinned.source read env 4002 "st" 13 _ out checked
  let allocated := bind env "st" (.buffer stateBase 13) none
  change Block Dsl.Pinned.source read allocated _ out at tail
  have stateBuffer : lookup allocated "st" = some ⟨.buffer stateBase 13, none⟩ := by
    simp only [allocated, Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
  have messageBuffer : lookup allocated "cells" = some ⟨.buffer base 44, none⟩ := buffer
  obtain ⟨statement, tail⟩ := call_tail read allocated 4003 "keccak_cells" _ _ out tail
  have intrinsic : KeccakCall read "keccak_cells" [.buffer base 44, .buffer stateBase 13] := by
    cases statement with
    | call invoked =>
      have absent : Dsl.Pinned.source.function "keccak_cells" = none := rfl
      cases invoked with
      | body found _ _ _ _ _ _ | fallthrough found _ _ _ _ => rw [absent] at found; cases found
    | intrinsic args relation =>
      cases args with
      | cons first args =>
        cases variable_value _ _ _ _ _ _ messageBuffer first
        cases args with
        | cons second args =>
          cases variable_value _ _ _ _ _ _ stateBuffer second
          cases args
          exact relation
  obtain ⟨canonical, reads⟩ := keccak_cells_output read base stateBase cells message intrinsic
  refine ⟨canonical, ?_⟩
  rw [← HashBytes.sponge_digest cells]
  cases tail with
  | next statement _ => cases statement
  | returned statement =>
    cases statement with
    | return_ args =>
      cases args with
      | cons first args =>
        cases index_value read allocated stateBase 0 (by decide) _ _ stateBuffer (reads 0) first
        cases args with
        | cons second args =>
          cases index_value read allocated stateBase 1 (by decide) _ _ stateBuffer (reads 1) second
          cases args
          rfl

/-- Header serialization followed by pair serialization preserves their exact concatenation. -/
private theorem encoded_message (header : List E) (pairs : List (E × E)) (headerBytes : ByteArray)
    (encoded : (header.foldlM (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok headerBytes) :
    ((header ++ StatementPacking.messageCells pairs).foldlM
      (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok (headerBytes ++
        Commit.leafBytes (Commit.extensionLeaf (StatementPacking.inputWords pairs))) := by
  rw [List.foldlM_append, encoded]
  change ((StatementPacking.messageCells pairs).foldlM
    (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell)) headerBytes : Except String ByteArray) = _
  rw [cellBytes_foldlM_prefix, StatementPacking.message_bytes]
  rfl

/-- Original helper execution hashes the exact eight header values followed by all twelve packed pairs. -/
theorem body_hash (read : K → Option E) (env : Env) (header : Fin 8 → E)
    (deferred : E) (out : Outcome)
    (parameters : ∀ i, lookup env (headerNames i) = some ⟨.scalar (header i), none⟩)
    (pointer : lookup env "defer" = some ⟨.scalar deferred, none⟩)
    (checked : Block Dsl.Pinned.source read env Dsl.Pinned.function97.body out) :
    ∃ base, ∃ pairs : Fin 12 → E × E, ∃ headerBytes : ByteArray,
      (∀ p, StatementPacking.PairAt read base deferred p.val (pairs p).1 (pairs p).2) ∧
      ((List.ofFn header).foldlM (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok headerBytes ∧
      out = .returned ((Commit.digestScalars (Commit.hash (headerBytes ++
        Commit.leafBytes (Commit.extensionLeaf (StatementPacking.inputWords (List.ofFn pairs)))))).map Value.scalar) := by
  obtain ⟨base, tail⟩ := stack_let_tail Dsl.Pinned.source read env 3986 "cells" 44 _ out checked
  let allocated := bind env "cells" (.buffer base 44) none
  change Block Dsl.Pinned.source read allocated _ out at tail
  have buffer : lookup allocated "cells" = some ⟨.buffer base 44, none⟩ := by
    simp only [allocated, Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]
  have inputs : ∀ i, lookup allocated (headerNames i) = some ⟨.scalar (header i), none⟩ := by
    intro i
    fin_cases i <;> exact parameters _
  have preserved : lookup allocated "defer" = some ⟨.scalar deferred, none⟩ := pointer
  obtain ⟨written0, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored0 := header_store Dsl.Pinned.source read allocated base 44 0 3987 "seed_0" (header 0)
    buffer (inputs 0) (by decide) written0
  obtain ⟨written1, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored1 := header_store Dsl.Pinned.source read allocated base 44 1 3988 "seed_1" (header 1)
    buffer (inputs 1) (by decide) written1
  obtain ⟨written2, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored2 := header_store Dsl.Pinned.source read allocated base 44 2 3989 "xd_0" (header 2)
    buffer (inputs 2) (by decide) written2
  obtain ⟨written3, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored3 := header_store Dsl.Pinned.source read allocated base 44 3 3990 "xd_1" (header 3)
    buffer (inputs 3) (by decide) written3
  obtain ⟨written4, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored4 := header_store Dsl.Pinned.source read allocated base 44 4 3991 "sd_0" (header 4)
    buffer (inputs 4) (by decide) written4
  obtain ⟨written5, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored5 := header_store Dsl.Pinned.source read allocated base 44 5 3992 "sd_1" (header 5)
    buffer (inputs 5) (by decide) written5
  obtain ⟨written6, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored6 := header_store Dsl.Pinned.source read allocated base 44 6 3993 "da_0" (header 6)
    buffer (inputs 6) (by decide) written6
  obtain ⟨written7, tail⟩ := store_tail _ _ _ _ _ _ _ _ _ tail
  have stored7 := header_store Dsl.Pinned.source read allocated base 44 7 3994 "da_1" (header 7)
    buffer (inputs 7) (by decide) written7
  have unroll : ∀ outcome, Dsl.Statement Dsl.Pinned.source read allocated
      (.unroll 3995 "p" (.lit 0) (.lit 12) StatementPacking.packingBody) outcome →
      ∃ after, ∃ pairs : Fin 12 → E × E, outcome = .next after ∧
        lookup after "cells" = some ⟨.buffer base 44, none⟩ ∧
        ∀ p, StatementPacking.PairAt read base deferred p.val (pairs p).1 (pairs p).2 := by
    intro outcome statement
    cases statement with
    | unroll left right _ unrolled =>
      have lo : integer Dsl.Pinned.source allocated (.lit 0) = some 0 := rfl
      have hi : integer Dsl.Pinned.source allocated (.lit 12) = some 12 := rfl
      cases Option.some.inj (left.symm.trans lo)
      cases Option.some.inj (right.symm.trans hi)
      obtain ⟨after, pairs, outcome, finalBuffer, _, actual⟩ :=
        StatementPacking.unroll_pairs read allocated base deferred _ buffer preserved unrolled
      exact ⟨after, pairs, outcome, finalBuffer, actual⟩
  cases tail with
  | returned statement =>
    obtain ⟨_, _, impossible, _⟩ := unroll _ statement
    cases impossible
  | next statement tail =>
    obtain ⟨after, pairs, same, finalBuffer, actual⟩ := unroll _ statement
    cases same
    let cells := List.ofFn header ++ StatementPacking.messageCells (List.ofFn pairs)
    have payload := payload_words read base deferred (List.ofFn pairs) 0 (by
      intro p
      simpa only [Nat.zero_add, List.getElem_ofFn] using actual ⟨p.val, by
        simpa only [List.length_ofFn] using p.isLt⟩)
    simp only [List.length_ofFn, Nat.mul_zero, Nat.add_zero] at payload
    have message : words read (.buffer base 44) = some cells := by
      rw [words, show List.range 44 = [0,1,2,3,4,5,6,7] ++ List.range' 8 36 by decide,
        List.mapM_append]
      simp only [List.mapM_cons, List.mapM_nil, stored0, stored1, stored2, stored3,
        stored4, stored5, stored6, stored7]
      rw [payload]
      rfl
    obtain ⟨canonical, result⟩ := tail_hash read _ base cells out finalBuffer message tail
    have canonicalHeader : ∀ cell ∈ List.ofFn header, IsCanonical128 cell := by
      intro cell member
      exact canonical cell (List.mem_append_left _ member)
    let headerBytes : ByteArray := ⟨((List.ofFn header).flatMap Translation.Dsl.cellBytes).toArray⟩
    have encodedHeader := HashBytes.cells_serialized (List.ofFn header) canonicalHeader
    have encoded := encoded_message (List.ofFn header) (List.ofFn pairs) headerBytes encodedHeader
    have exactBytes := Except.ok.inj ((HashBytes.cells_serialized cells canonical).symm.trans encoded)
    rw [exactBytes] at result
    exact ⟨base, pairs, headerBytes, actual, encodedHeader, result⟩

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

/-- The actual original invocation returns the hash of its exact ordered header and all twenty-four payload words. -/
theorem invoke_hash (read : K → Option E) (caller : Env)
    (headerExpr : Fin 8 → Expr) (header : Fin 8 → E) (deferredExpr : Expr)
    (deferred : E) (result : List Value)
    (headerValue : ∀ i value, Eval Dsl.Pinned.source read caller (headerExpr i) value → value = .scalar (header i))
    (deferredValue : ∀ value, Eval Dsl.Pinned.source read caller deferredExpr value → value = .scalar deferred)
    (checked : Invoke Dsl.Pinned.source read caller "statement_digest"
      (List.ofFn headerExpr ++ [deferredExpr]) result) :
    ∃ base, ∃ pairs : Fin 12 → E × E, ∃ headerBytes : ByteArray,
      (∀ p, StatementPacking.PairAt read base deferred p.val (pairs p).1 (pairs p).2) ∧
      ((List.ofFn header).foldlM (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok headerBytes ∧
      result = (Commit.digestScalars (Commit.hash (headerBytes ++
        Commit.leafBytes (Commit.extensionLeaf (StatementPacking.inputWords (List.ofFn pairs)))))).map Value.scalar := by
  have expected : Dsl.Pinned.source.function "statement_digest" = some Dsl.Pinned.function97 := rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found params specialized source transfers _ resultWidth =>
    cases Option.some.inj (found.symm.trans expected)
    change some Dsl.Pinned.function97.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | runtime evaluated transfer rest =>
      rw [headerValue 0 _ evaluated] at transfer
      cases transfer_scalar read (header 0) _ transfer
      cases rest with
      | runtime evaluated transfer rest =>
        rw [headerValue 1 _ evaluated] at transfer
        cases transfer_scalar read (header 1) _ transfer
        cases rest with
        | runtime evaluated transfer rest =>
          rw [headerValue 2 _ evaluated] at transfer
          cases transfer_scalar read (header 2) _ transfer
          cases rest with
          | runtime evaluated transfer rest =>
            rw [headerValue 3 _ evaluated] at transfer
            cases transfer_scalar read (header 3) _ transfer
            cases rest with
            | runtime evaluated transfer rest =>
              rw [headerValue 4 _ evaluated] at transfer
              cases transfer_scalar read (header 4) _ transfer
              cases rest with
              | runtime evaluated transfer rest =>
                rw [headerValue 5 _ evaluated] at transfer
                cases transfer_scalar read (header 5) _ transfer
                cases rest with
                | runtime evaluated transfer rest =>
                  rw [headerValue 6 _ evaluated] at transfer
                  cases transfer_scalar read (header 6) _ transfer
                  cases rest with
                  | runtime evaluated transfer rest =>
                    rw [headerValue 7 _ evaluated] at transfer
                    cases transfer_scalar read (header 7) _ transfer
                    cases rest with
                    | runtime evaluated transfer rest =>
                      rw [deferredValue _ evaluated] at transfer
                      cases transfer_scalar read deferred _ transfer
                      cases rest
                      obtain ⟨base, pairs, headerBytes, actual, encoded, outcome⟩ :=
                        body_hash read _ header deferred _ (by intro i; fin_cases i <;> rfl) (by rfl) source
                      have same := Outcome.returned.inj outcome
                      rw [same] at transfers
                      exact ⟨base, pairs, headerBytes, actual, encoded,
                        transfer_results read _ _ result resultWidth transfers⟩

end LeanVmSecurity.Recursion.GuestReader.StatementHash
