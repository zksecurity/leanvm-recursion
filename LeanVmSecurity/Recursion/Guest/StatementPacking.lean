/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.PairPacking

/-! The statement helper packs its twenty-four actual deferred words in their original order. -/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.StatementPacking
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The original source97 packing loop body, before its iteration index is substituted. -/
def packingBody : List Stmt :=
  match Dsl.Pinned.function97.body[9]? with
  | some (Stmt.unroll _ _ _ _ body) => body
  | _ => []

/-- One pair's actual source reads and its three consecutive packed destination cells. -/
structure PairAt (read : K → Option E) (base : K) (deferred : E) (p : Nat) (s t : E) : Prop where
  /-- The first actual source read certifies its product address. -/
  firstAddress : IsInK (deferred * ofK (gpow (2 * p)))
  /-- The second actual source read certifies its product address. -/
  secondAddress : IsInK (deferred * ofK (gpow (2 * p + 1)))
  /-- The first input is the exact even-indexed deferred word. -/
  firstRead : read ((deferred * ofK (gpow (2 * p))).limb 0) = some s
  /-- The second input is the exact odd-indexed deferred word. -/
  secondRead : read ((deferred * ofK (gpow (2 * p + 1))).limb 0) = some t
  /-- The first cell contains the first input's two low limbs. -/
  stored0 : read (base * gpow (8 + 3 * p)) = some (E.ofLimbs (s.limb 0) (s.limb 1) 0)
  /-- The second cell crosses the input boundary without dropping the high limb. -/
  stored1 : read (base * gpow (8 + 3 * p + 1)) = some (E.ofLimbs (s.limb 2) (t.limb 0) 0)
  /-- The third cell contains the second input's remaining limbs. -/
  stored2 : read (base * gpow (8 + 3 * p + 2)) = some (E.ofLimbs (t.limb 1) (t.limb 2) 0)

/-- A distinct binding preserves the source pointer and destination buffer. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- The newest binding retains its exact source value and integer metadata. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- Literal integer evaluation retains its bounded natural value. -/
private theorem integer_lit (env : Env) (n : Nat) (bound : n < 2 ^ 128) :
    integer Dsl.Pinned.source env (.lit n) = some n := by
  simp only [integer, Dsl.bounded, bound, ↓reduceIte]

/-- Integer multiplication preserves the actual compile-time arithmetic. -/
private theorem integer_mul (env : Env) (a b : Expr) (x y : Nat)
    (left : integer Dsl.Pinned.source env a = some x)
    (right : integer Dsl.Pinned.source env b = some y) (bound : x * y < 2 ^ 128) :
    integer Dsl.Pinned.source env (.mul a b) = some (x * y) := by
  change (integer Dsl.Pinned.source env a >>= fun u =>
    integer Dsl.Pinned.source env b >>= fun v => Dsl.bounded (u * v)) = some _
  rw [left, right]
  change Dsl.bounded (x * y) = some (x * y)
  simp only [Dsl.bounded, bound, ↓reduceIte]

/-- Integer addition preserves the actual compile-time arithmetic. -/
private theorem integer_add (env : Env) (a b : Expr) (x y : Nat)
    (left : integer Dsl.Pinned.source env a = some x)
    (right : integer Dsl.Pinned.source env b = some y) (bound : x + y < 2 ^ 128) :
    integer Dsl.Pinned.source env (.add a b) = some (x + y) := by
  change (integer Dsl.Pinned.source env a >>= fun u =>
    integer Dsl.Pinned.source env b >>= fun v => Dsl.bounded (u + v)) = some _
  rw [left, right]
  change Dsl.bounded (x + y) = some (x + y)
  simp only [Dsl.bounded, bound, ↓reduceIte]

/-- The original even input index evaluates to twice the current iteration. -/
private theorem even_integer (env : Env) (p : Nat) (bound : p < 12) :
    integer Dsl.Pinned.source env (.mul (.lit 2) (.lit p)) = some (2 * p) :=
  integer_mul _ _ _ _ _ (integer_lit _ _ (by decide)) (integer_lit _ _ (by omega)) (by omega)

/-- The original odd input index evaluates to the successor of twice the iteration. -/
private theorem odd_integer (env : Env) (p : Nat) (bound : p < 12) :
    integer Dsl.Pinned.source env (.add (.mul (.lit 2) (.lit p)) (.lit 1)) = some (2 * p + 1) :=
  integer_add _ _ _ _ _ (even_integer env p bound) (integer_lit _ _ (by decide)) (by omega)

/-- The actual output offset skips all eight header cells and advances by three. -/
private theorem offset_integer (env : Env) (p : Nat) (bound : p < 12) :
    integer Dsl.Pinned.source env (.add (.lit 8) (.mul (.lit 3) (.lit p))) = some (8 + 3 * p) :=
  integer_add _ _ _ _ _ (integer_lit _ _ (by decide))
    (integer_mul _ _ _ _ _ (integer_lit _ _ (by decide)) (integer_lit _ _ (by omega)) (by omega)) (by omega)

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

/-- The exact deferred read establishes its addressability and full scalar value. -/
private theorem deferred_read (read : K → Option E) (env : Env) (deferred : E)
    (index : Expr) (n : Nat) (value : Value)
    (pointer : lookup env "defer" = some ⟨.scalar deferred, none⟩)
    (number : integer Dsl.Pinned.source env index = some n)
    (checked : Eval Dsl.Pinned.source read env (.index (.var "defer") (.genPow index)) value) :
    ∃ x, value = .scalar x ∧ IsInK (deferred * ofK (gpow n)) ∧
      read ((deferred * ofK (gpow n)).limb 0) = some x := by
  cases checked with
  | stackIndex selected _ _ _ | arrayIndex selected _ _ =>
    cases variable_value _ _ _ _ _ _ pointer selected
  | heapIndex selected offset inside accessed =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ pointer selected)
    cases offset with
    | genPow actual _ =>
      cases Option.some.inj (actual.symm.trans number)
      exact ⟨_, rfl, inside, accessed⟩
    | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Every iteration selects the real odd-indexed word; its zero branch has no valid index. -/
private theorem odd_branch (read : K → Option E) (env : Env) (p : Nat) (bound : p < 12)
    (out : Outcome)
    (checked : Dsl.Statement Dsl.Pinned.source read env
      (.if_ 3997 true (.add (.mul (.lit 2) (.lit p)) (.lit 1)) (.lit 24)
        [.let_ 3998 "t" (.lit 0)]
        [.let_ 4000 "t" (.index (.var "defer") (.genPow (.add (.mul (.lit 2) (.lit p)) (.lit 1))))] true) out) :
    Block Dsl.Pinned.source read env
      [.let_ 4000 "t" (.index (.var "defer") (.genPow (.add (.mul (.lit 2) (.lit p)) (.lit 1))))] out := by
  have left := odd_integer env p bound
  have right := integer_lit env 24 (by decide)
  have different : 2 * p + 1 ≠ 24 := by omega
  cases checked with
  | ifConst actualLeft actualRight arm =>
    cases Option.some.inj (actualLeft.symm.trans left)
    cases Option.some.inj (actualRight.symm.trans right)
    simpa only [beq_eq_false_iff_ne.mpr different, Bool.false_eq_true, Bool.false_beq, Bool.not_true, ↓reduceIte] using arm
  | ifFieldConst missing _ _ _ =>
    rcases missing with missing | missing
    · rw [left] at missing; cases missing
    · rw [right] at missing; cases missing

/-- A real iteration packs its two original inputs and retains both enclosing bindings. -/
theorem iteration (read : K → Option E) (env : Env) (base : K) (deferred : E)
    (p : Nat) (bound : p < 12) (out : Outcome)
    (buffer : lookup env "cells" = some ⟨.buffer base 44, none⟩)
    (pointer : lookup env "defer" = some ⟨.scalar deferred, none⟩)
    (checked : Block Dsl.Pinned.source read env (substituteBlock "p" (.lit p) packingBody) out) :
    ∃ after s t, out = .next after ∧ lookup after "cells" = some ⟨.buffer base 44, none⟩ ∧
      lookup after "defer" = some ⟨.scalar deferred, none⟩ ∧ PairAt read base deferred p s t := by
  simp only [packingBody, Dsl.Pinned.function97, List.getElem?_cons_zero, List.getElem?_cons_succ,
    substituteBlock, Stmt.substitute, Stmt.binds,
    Expr.substitute, List.map_cons, List.map_nil] at checked
  dsimp at checked
  obtain ⟨sValue, sEval, tail⟩ := let_tail _ _ 3996 "s" _ _ _ (by intro es h; cases h) checked
  obtain ⟨s, rfl, sAddress, sRead⟩ := deferred_read read env deferred _ _ sValue pointer
    (even_integer env p bound) sEval
  let afterS := bind env "s" (.scalar s) none
  change Block Dsl.Pinned.source read afterS _ out at tail
  have sPointer : lookup afterS "defer" = some ⟨.scalar deferred, none⟩ := pointer
  cases tail with
  | returned statement =>
    have arm := odd_branch _ _ _ bound _ statement
    obtain ⟨_, _, rest⟩ := let_tail _ _ _ _ _ _ _ (by intro es h; cases h) arm
    cases rest
  | next statement tail =>
    have arm := odd_branch _ _ _ bound _ statement
    obtain ⟨tValue, tEval, rest⟩ := let_tail _ _ 4000 "t" _ _ _ (by intro es h; cases h) arm
    cases rest
    obtain ⟨t, rfl, tAddress, tRead⟩ := deferred_read read afterS deferred _ _ tValue sPointer
      (odd_integer afterS p bound) tEval
    let afterT := bind afterS "t" (.scalar t) none
    change Block Dsl.Pinned.source read afterT _ out at tail
    have tBuffer : lookup afterT "cells" = some ⟨.buffer base 44, none⟩ := buffer
    have tPointer : lookup afterT "defer" = some ⟨.scalar deferred, none⟩ := pointer
    have sBinding : lookup afterT "s" = some ⟨.scalar s, none⟩ :=
      (lookup_other _ "t" "s" _ _ (by decide)).trans (lookup_self ..)
    have tBinding : lookup afterT "t" = some ⟨.scalar t, none⟩ := lookup_self ..
    cases tail with
    | returned statement => cases statement
    | next statement tail =>
      cases statement with
      | intrinsic _ relation =>
        simp only [Intrinsic, KeccakCall] at relation
        contradiction
      | call invoked =>
        cases tail
        have selected : constArgument Dsl.Pinned.source afterT
            (.add (.lit 8) (.mul (.lit 3) (.lit p))) = some (.lit (8 + 3 * p)) := by
          simp only [constArgument, offset_integer afterT p bound]
          change ((guard (8 + 3 * p < 2 ^ 32) : Option Unit) >>= fun _ => some (Expr.lit (8 + 3 * p))) = _
          simp only [guard, show 8 + 3 * p < 2 ^ 32 by omega, ↓reduceIte]
          rfl
        obtain ⟨_, r0, r1, r2⟩ := PairPacking.invoke_stores read afterT _ _ _ _ base 44 (8 + 3 * p) s t _
          (fun _ evaluated => variable_value _ _ _ _ _ _ tBuffer evaluated)
          (fun _ evaluated => variable_value _ _ _ _ _ _ sBinding evaluated)
          (fun _ evaluated => variable_value _ _ _ _ _ _ tBinding evaluated) selected invoked
        exact ⟨afterT, s, t, rfl, tBuffer, tPointer, sAddress, tAddress, sRead, tRead, r0, r1, r2⟩


/-- Every executed iteration retains the original bindings and certifies its two input words and three stores. -/
theorem unroll_range (read : K → Option E) (env : Env) (base : K) (deferred : E)
    (lo hi : Nat) (upper : hi ≤ 12) (out : Outcome)
    (buffer : lookup env "cells" = some ⟨.buffer base 44, none⟩)
    (pointer : lookup env "defer" = some ⟨.scalar deferred, none⟩)
    (checked : Unroll Dsl.Pinned.source read env "p" packingBody lo hi out) :
    ∃ after, out = .next after ∧ lookup after "cells" = some ⟨.buffer base 44, none⟩ ∧
      lookup after "defer" = some ⟨.scalar deferred, none⟩ ∧
      ∀ p, lo ≤ p → p < hi → ∃ s t, PairAt read base deferred p s t := by
  suffices bounded : ∀ count lo hi env out, hi - lo = count → hi ≤ 12 →
      lookup env "cells" = some ⟨.buffer base 44, none⟩ →
      lookup env "defer" = some ⟨.scalar deferred, none⟩ →
      Unroll Dsl.Pinned.source read env "p" packingBody lo hi out →
      ∃ after, out = .next after ∧ lookup after "cells" = some ⟨.buffer base 44, none⟩ ∧
        lookup after "defer" = some ⟨.scalar deferred, none⟩ ∧
        ∀ p, lo ≤ p → p < hi → ∃ s t, PairAt read base deferred p s t by
    exact bounded (hi - lo) lo hi env out rfl upper buffer pointer checked
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro lo hi env out gap upper buffer pointer checked
    cases checked with
    | done => exact ⟨env, rfl, buffer, pointer, fun _ left right => (by omega)⟩
    | step active first tail =>
      obtain ⟨middle, s, t, same, nextBuffer, nextPointer, firstPair⟩ :=
        iteration read env base deferred lo (by omega) _ buffer pointer first
      cases same
      obtain ⟨after, outcome, finalBuffer, finalPointer, remaining⟩ :=
        ih (hi - (lo + 1)) (by omega) (lo + 1) hi _ out rfl upper nextBuffer nextPointer tail
      refine ⟨after, outcome, finalBuffer, finalPointer, ?_⟩
      intro p left right
      by_cases same : p = lo
      · exact same ▸ ⟨s, t, firstPair⟩
      · exact remaining p (by omega) right
    | returned active first =>
      obtain ⟨_, _, _, impossible, _⟩ := iteration read env base deferred lo (by omega) _ buffer pointer first
      cases impossible

/-- Adjacent input pairs retain the full twenty-four-word order of the deferred statement. -/
def inputWords (pairs : List (E × E)) : List E := pairs.flatMap fun pair => [pair.1, pair.2]

/-- Each input pair contributes exactly three canonical message cells. -/
def messageCells (pairs : List (E × E)) : List E := pairs.flatMap fun pair => PairPacking.cells pair.1 pair.2

/-- Packing a list of pairs preserves every input limb in its original byte order. -/
theorem message_bytes (pairs : List (E × E)) :
    ((messageCells pairs).foldlM (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok (Commit.leafBytes (Commit.extensionLeaf (inputWords pairs))) := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    change ((PairPacking.cells pair.1 pair.2 ++ messageCells pairs).foldlM _ _ : Except String ByteArray) = _
    rw [List.foldlM_append, PairPacking.cells_extension_bytes]
    change (messageCells pairs).foldlM _ (Commit.leafBytes (Commit.extensionLeaf [pair.1, pair.2])) = _
    rw [cellBytes_foldlM_prefix, ih]
    change Except.ok (Commit.leafBytes (Commit.extensionLeaf [pair.1, pair.2]) ++
      Commit.leafBytes (Commit.extensionLeaf (inputWords pairs))) = _
    rw [← leafBytes_append]
    apply congrArg Except.ok
    apply congrArg Commit.leafBytes
    exact List.flatMap_append.symm

/-- Every message cell is canonical, with no constraint on any input's high limb. -/
theorem message_canonical (pairs : List (E × E)) : ∀ cell ∈ messageCells pairs, IsCanonical128 cell := by
  intro cell member
  obtain ⟨pair, _, member⟩ := List.mem_flatMap.mp member
  exact PairPacking.cells_canonical pair.1 pair.2 cell member

/-- Three cells are stored for every source pair. -/
theorem message_length (pairs : List (E × E)) : (messageCells pairs).length = 3 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    change (PairPacking.cells pair.1 pair.2 ++ messageCells pairs).length = _
    rw [List.length_append, ih]
    change 3 + 3 * pairs.length = 3 * (pairs.length + 1)
    omega

/-- Each source pair retains two complete extension-field input words. -/
theorem input_length (pairs : List (E × E)) : (inputWords pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    change ([pair.1, pair.2] ++ inputWords pairs).length = _
    rw [List.length_append, ih]
    change 2 + 2 * pairs.length = 2 * (pairs.length + 1)
    omega

/-- The byte count includes all six limbs of every pair. -/
theorem message_bytes_size (pairs : List (E × E)) :
    (Commit.leafBytes (Commit.extensionLeaf (inputWords pairs))).size = 48 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    change (Commit.leafBytes (Commit.extensionLeaf ([pair.1, pair.2] ++ inputWords pairs))).size = _
    rw [Commit.extensionLeaf, List.flatMap_append, leafBytes_append, ByteArray.size_append]
    change (Commit.leafBytes (Commit.extensionLeaf [pair.1, pair.2])).size +
      (Commit.leafBytes (Commit.extensionLeaf (inputWords pairs))).size = _
    rw [PairPacking.pair_bytes_size, ih]
    change 48 + 48 * pairs.length = 48 * (pairs.length + 1)
    omega

/-- The full source97 unroll supplies all twelve pairs from its actual twenty-four input reads. -/
theorem unroll_pairs (read : K → Option E) (env : Env) (base : K) (deferred : E) (out : Outcome)
    (buffer : lookup env "cells" = some ⟨.buffer base 44, none⟩)
    (pointer : lookup env "defer" = some ⟨.scalar deferred, none⟩)
    (checked : Unroll Dsl.Pinned.source read env "p" packingBody 0 12 out) :
    ∃ after, ∃ pairs : Fin 12 → E × E, out = .next after ∧
      lookup after "cells" = some ⟨.buffer base 44, none⟩ ∧
      lookup after "defer" = some ⟨.scalar deferred, none⟩ ∧
      ∀ p, PairAt read base deferred p.val (pairs p).1 (pairs p).2 := by
  obtain ⟨after, outcome, finalBuffer, finalPointer, allPairs⟩ :=
    unroll_range read env base deferred 0 12 (by omega) out buffer pointer checked
  have all : ∀ p : Fin 12, ∃ pair : E × E, PairAt read base deferred p.val pair.1 pair.2 := by
    intro p
    obtain ⟨s, t, pair⟩ := allPairs p.val (by omega) p.isLt
    exact ⟨(s, t), pair⟩
  choose pairs facts using all
  exact ⟨after, pairs, outcome, finalBuffer, finalPointer, facts⟩

/-- The actual unroll produces thirty-six canonical cells encoding all twenty-four source words in 576 bytes. -/
theorem unroll_bytes (read : K → Option E) (env : Env) (base : K) (deferred : E) (out : Outcome)
    (buffer : lookup env "cells" = some ⟨.buffer base 44, none⟩)
    (pointer : lookup env "defer" = some ⟨.scalar deferred, none⟩)
    (checked : Unroll Dsl.Pinned.source read env "p" packingBody 0 12 out) :
    ∃ pairs : Fin 12 → E × E,
      (∀ p, PairAt read base deferred p.val (pairs p).1 (pairs p).2) ∧
      (messageCells (List.ofFn pairs)).length = 36 ∧ (inputWords (List.ofFn pairs)).length = 24 ∧
      (∀ cell ∈ messageCells (List.ofFn pairs), IsCanonical128 cell) ∧
      ((messageCells (List.ofFn pairs)).foldlM
        (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell)) ByteArray.empty : Except String ByteArray) =
        .ok (Commit.leafBytes (Commit.extensionLeaf (inputWords (List.ofFn pairs)))) ∧
      (Commit.leafBytes (Commit.extensionLeaf (inputWords (List.ofFn pairs)))).size = 576 := by
  obtain ⟨_, pairs, _, _, _, facts⟩ := unroll_pairs read env base deferred out buffer pointer checked
  refine ⟨pairs, facts, ?_, ?_, message_canonical _, message_bytes _, ?_⟩
  · rw [message_length, List.length_ofFn]
  · rw [input_length, List.length_ofFn]
  · rw [message_bytes_size, List.length_ofFn]


/-- The original message allocation exposes its physical buffer without an addressability assumption. -/
private theorem stack_let_tail (read : K → Option E) (env : Env) (line : Nat)
    (name : String) (width : Nat) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.let_ line name (.stackBuf width) :: rest) out) :
    ∃ base, Block Dsl.Pinned.source read (bind env name (.buffer base width) none) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases evaluated with
      | stack => exact ⟨_, tail⟩
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A successful header store leaves the lexical environment unchanged. -/
private theorem store_rest (read : K → Option E) (env : Env) (line : Nat)
    (dest index value : Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block Dsl.Pinned.source read env (.store line dest index value :: rest) out) :
    Block Dsl.Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail => cases statement <;> exact tail

/-- The complete original statement helper necessarily executes its twelve packing iterations. -/
theorem body_pairs (read : K → Option E) (env : Env) (deferred : E) (out : Outcome)
    (pointer : lookup env "defer" = some ⟨.scalar deferred, none⟩)
    (checked : Block Dsl.Pinned.source read env Dsl.Pinned.function97.body out) :
    ∃ base, ∃ pairs : Fin 12 → E × E,
      ∀ p, PairAt read base deferred p.val (pairs p).1 (pairs p).2 := by
  obtain ⟨base, tail⟩ := stack_let_tail _ _ 3986 "cells" 44 _ _ checked
  let allocated := bind env "cells" (.buffer base 44) none
  change Block Dsl.Pinned.source read allocated _ out at tail
  have buffer : lookup allocated "cells" = some ⟨.buffer base 44, none⟩ := lookup_self ..
  have preserved : lookup allocated "defer" = some ⟨.scalar deferred, none⟩ := pointer
  have tail := store_rest _ _ 3987 _ _ _ _ _ tail
  have tail := store_rest _ _ 3988 _ _ _ _ _ tail
  have tail := store_rest _ _ 3989 _ _ _ _ _ tail
  have tail := store_rest _ _ 3990 _ _ _ _ _ tail
  have tail := store_rest _ _ 3991 _ _ _ _ _ tail
  have tail := store_rest _ _ 3992 _ _ _ _ _ tail
  have tail := store_rest _ _ 3993 _ _ _ _ _ tail
  have tail := store_rest _ _ 3994 _ _ _ _ _ tail
  have actual : ∀ outcome, Dsl.Statement Dsl.Pinned.source read allocated
      (.unroll 3995 "p" (.lit 0) (.lit 12) packingBody) outcome →
      ∃ pairs : Fin 12 → E × E, ∀ p, PairAt read base deferred p.val (pairs p).1 (pairs p).2 := by
    intro outcome statement
    cases statement with
    | unroll left right _ unrolled =>
      have lo := integer_lit allocated 0 (by decide)
      have hi := integer_lit allocated 12 (by decide)
      cases Option.some.inj (left.symm.trans lo)
      cases Option.some.inj (right.symm.trans hi)
      obtain ⟨_, pairs, _, _, _, facts⟩ := unroll_pairs read allocated base deferred outcome buffer preserved unrolled
      exact ⟨pairs, facts⟩
  cases tail with
  | returned statement => exact ⟨base, actual _ statement⟩
  | next statement _ => exact ⟨base, actual _ statement⟩

/-- Original statement-helper execution fixes the complete carried-message byte string in its physical buffer. -/
theorem body_bytes (read : K → Option E) (env : Env) (deferred : E) (out : Outcome)
    (pointer : lookup env "defer" = some ⟨.scalar deferred, none⟩)
    (checked : Block Dsl.Pinned.source read env Dsl.Pinned.function97.body out) :
    ∃ base, ∃ pairs : Fin 12 → E × E,
      (∀ p, PairAt read base deferred p.val (pairs p).1 (pairs p).2) ∧
      (messageCells (List.ofFn pairs)).length = 36 ∧ (inputWords (List.ofFn pairs)).length = 24 ∧
      (∀ cell ∈ messageCells (List.ofFn pairs), IsCanonical128 cell) ∧
      ((messageCells (List.ofFn pairs)).foldlM
        (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell)) ByteArray.empty : Except String ByteArray) =
        .ok (Commit.leafBytes (Commit.extensionLeaf (inputWords (List.ofFn pairs)))) ∧
      (Commit.leafBytes (Commit.extensionLeaf (inputWords (List.ofFn pairs)))).size = 576 := by
  obtain ⟨base, pairs, facts⟩ := body_pairs read env deferred out pointer checked
  refine ⟨base, pairs, facts, ?_, ?_, message_canonical _, message_bytes _, ?_⟩
  · rw [message_length, List.length_ofFn]
  · rw [input_length, List.length_ofFn]
  · rw [message_bytes_size, List.length_ofFn]


/-- Scalar parameter transfer preserves the complete deferred pointer. -/
private theorem transfer_scalar (read : K → Option E) (actual : E) (formal : Value)
    (checked : Transfer read .scalar (.scalar actual) formal) : formal = .scalar actual := by
  cases formal with
  | scalar value => exact congrArg Value.scalar checked.symm
  | buffer | heapRun | array | keyword => cases checked

/-- The actual statement-digest invocation supplies all carried reads and packed cells from its ninth argument. -/
theorem invoke_pairs (read : K → Option E) (caller : Env) (header : Fin 8 → Expr)
    (deferredExpr : Expr) (deferred : E) (result : List Value)
    (deferredValue : ∀ value, Eval Dsl.Pinned.source read caller deferredExpr value → value = .scalar deferred)
    (checked : Invoke Dsl.Pinned.source read caller "statement_digest"
      (List.ofFn header ++ [deferredExpr]) result) :
    ∃ base, ∃ pairs : Fin 12 → E × E,
      ∀ p, PairAt read base deferred p.val (pairs p).1 (pairs p).2 := by
  have expected : Dsl.Pinned.source.function "statement_digest" = some Dsl.Pinned.function97 := by rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found params specialized source _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    change some Dsl.Pinned.function97.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | runtime _ _ rest =>
      cases rest with
      | runtime _ _ rest =>
        cases rest with
        | runtime _ _ rest =>
          cases rest with
          | runtime _ _ rest =>
            cases rest with
            | runtime _ _ rest =>
              cases rest with
              | runtime _ _ rest =>
                cases rest with
                | runtime _ _ rest =>
                  cases rest with
                  | runtime _ _ rest =>
                    cases rest with
                    | runtime evaluated transfer rest =>
                      rw [deferredValue _ evaluated] at transfer
                      cases transfer_scalar read deferred _ transfer
                      apply body_pairs read _ deferred _ ?_ source
                      rfl

end LeanVmSecurity.Recursion.GuestReader.StatementPacking
