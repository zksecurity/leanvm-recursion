/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Counts
public import LeanVmSecurity.Recursion.Guest.StatementEncoding
public import LeanVmSecurity.Recursion.Guest.Translation.Packing
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! The original pair-packing helper stores all six limbs in three canonical cells. -/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.PairPacking
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The high-limb expression checked by the original pair-packing helper. -/
def upper (word low middle : E) : E := ((word + low) * towerInv + middle) * towerInv

/-- Three checked base-field limbs reconstruct the entire input, including its high limb. -/
theorem upper_limbs (word low middle : E) (lowInK : IsInK low) (middleInK : IsInK middle)
    (highInK : IsInK (upper word low middle)) :
    low = ofK (word.limb 0) ∧ middle = ofK (word.limb 1) ∧
      upper word low middle = ofK (word.limb 2) := by
  obtain ⟨a, ha⟩ := (isInK_iff low).mp lowInK
  obtain ⟨b, hb⟩ := (isInK_iff middle).mp middleInK
  obtain ⟨c, hc⟩ := (isInK_iff (upper word low middle)).mp highInK
  have cancel : upper word low middle * tower * tower = word + low + middle * tower := by
    unfold upper
    rw [mul_assoc _ towerInv tower, towerInv_mul_tower, mul_one,
      add_mul, mul_assoc _ towerInv tower, towerInv_mul_tower, mul_one]
  have rebuild : word = E.ofLimbs a b c := by
    rw [hc, ha, hb] at cancel
    rw [ofLimbs_eq, ← tower_eq_y]
    calc word = (word + ofK a + ofK b * tower) + ofK a + ofK b * tower := by
           simp only [add_assoc, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
         _ = ofK c * tower * tower + ofK a + ofK b * tower := by rw [← cancel]
         _ = ofK a + ofK b * tower + ofK c * tower ^ 2 := by ring
  have l0 := congrArg (fun x : E => x.limb 0) rebuild
  have l1 := congrArg (fun x : E => x.limb 1) rebuild
  have l2 := congrArg (fun x : E => x.limb 2) rebuild
  simp only [limb_ofLimbs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at l0 l1 l2
  exact ⟨ha.trans (congrArg ofK l0.symm), hb.trans (congrArg ofK l1.symm),
    hc.trans (congrArg ofK l2.symm)⟩

/-- The three cells retain both inputs' limbs in wire order. -/
def cells (s t : E) : List E :=
  [E.ofLimbs (s.limb 0) (s.limb 1) 0,
   E.ofLimbs (s.limb 2) (t.limb 0) 0,
   E.ofLimbs (t.limb 1) (t.limb 2) 0]

/-- Every cell in the pair encoding has exactly two limbs. -/
theorem cells_canonical (s t : E) : ∀ cell ∈ cells s t, IsCanonical128 cell := by
  intro cell member
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact limb_ofLimbs _ _ _ 2

/-- Serializing the three pair cells retains all six original 64-bit limbs in order. -/
theorem cells_bytes (s t : E) :
    ((cells s t).foldlM (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
      ByteArray.empty : Except String ByteArray) =
    .ok (Commit.leafBytes [s.limb 0, s.limb 1, s.limb 2, t.limb 0, t.limb 1, t.limb 2]) := by
  simp only [cells, List.foldlM_cons, List.foldlM_nil, cellBytes_ofLimbs]
  change Except.ok ((Commit.leafBytes [_, _] ++ Commit.leafBytes [_, _]) ++
    Commit.leafBytes [_, _]) = Except.ok _
  rw [← leafBytes_append, ← leafBytes_append]
  rfl

/-- A distinct lexical binding preserves an existing input. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- The most recent binding supplies its exact value and integer metadata. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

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

/-- A two-lane assertion enforces the exact scalar arguments in the original source. -/
private theorem assert_lanes (read : K → Option E) (env : Env) (a b : E)
    (aBinding : lookup env "a" = some ⟨.scalar a, none⟩)
    (bBinding : lookup env "b" = some ⟨.scalar b, none⟩)
    (checked : Dsl.Statement Dsl.Pinned.source read env
      (.call 531 "assert_in_k" [.var "a", .var "b"]) (.next env)) : IsInK a ∧ IsInK b := by
  cases checked with
  | call invoked =>
    have absent : Dsl.Pinned.source.function "assert_in_k" = none := by rfl
    cases invoked with
    | body found _ _ _ _ _ _ | fallthrough found _ _ _ _ => rw [absent] at found; cases found
  | intrinsic args relation =>
    cases args with
    | cons first args =>
      cases args with
      | cons second args =>
        cases args
        cases variable_value _ _ _ _ _ _ aBinding first
        cases variable_value _ _ _ _ _ _ bBinding second
        exact relation

/-- The actual two-lane helper checks both inputs and returns their exact packed value. -/
private theorem pack_body (read : K → Option E) (env : Env) (a b : E) (out : Outcome)
    (aBinding : lookup env "a" = some ⟨.scalar a, none⟩)
    (bBinding : lookup env "b" = some ⟨.scalar b, none⟩)
    (checked : Block Dsl.Pinned.source read env Dsl.Pinned.function0.body out) :
    IsInK a ∧ IsInK b ∧ out = .returned [.scalar (a + tower * b)] := by
  obtain ⟨asserted, tail⟩ := call_tail _ _ _ _ _ _ _ checked
  obtain ⟨aInK, bInK⟩ := assert_lanes read env a b aBinding bBinding asserted
  cases tail with
  | next statement _ => cases statement
  | returned statement =>
    cases statement with
    | return_ args =>
      cases args with
      | cons evaluated args =>
        cases args
        cases evaluated with
        | add left right =>
          cases variable_value _ _ _ _ _ _ aBinding left
          cases right with
          | mul literalEval right =>
            cases variable_value _ _ _ _ _ _ bBinding right
            cases literalEval with
            | lit _ => exact ⟨aInK, bInK, rfl⟩
            | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
          | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
        | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Evaluating the original packing call supplies both checked scalar operands. -/
private theorem pack_eval (read : K → Option E) (env : Env) (left right : Expr) (out : E)
    (checked : Eval Dsl.Pinned.source read env (.call "pack64x2" [left, right]) (.scalar out)) :
    ∃ a b, Eval Dsl.Pinned.source read env left (.scalar a) ∧
      Eval Dsl.Pinned.source read env right (.scalar b) ∧ IsInK a ∧ IsInK b ∧
      out = a + tower * b := by
  generalize nameEq : ("pack64x2" : String) = name at checked
  cases checked with
  | call invoked =>
    cases nameEq
    have expected : Dsl.Pinned.source.function "pack64x2" = some Dsl.Pinned.function0 := by rfl
    cases invoked with
    | body found params specialized source transfer _ _ =>
      cases Option.some.inj (found.symm.trans expected)
      change some Dsl.Pinned.function0.body = some _ at specialized
      rw [← Option.some.inj specialized] at source
      cases params with
      | inlineScalar leftEval params =>
        cases params with
        | inlineScalar rightEval params =>
          cases params
          -- Assertion operands force inline scalar aliases to be actual scalars.
          obtain ⟨asserted, tail⟩ := call_tail _ _ _ _ _ _ _ source
          cases asserted with
          | call invoked =>
            have absent : Dsl.Pinned.source.function "assert_in_k" = none := by rfl
            cases invoked with
            | body found _ _ _ _ _ _ | fallthrough found _ _ _ _ => rw [absent] at found; cases found
          | intrinsic args relation =>
            cases args with
            | cons aEval args =>
              cases args with
              | cons bEval args =>
                cases args
                have aSame := variable_value _ _ _ _ _ _ (lookup_self ..) aEval
                have bSame := variable_value _ _ _ _ _ _
                  ((lookup_other _ "a" "b" _ _ (by decide)).trans (lookup_self ..)) bEval
                cases aSame
                cases bSame
                rename_i av bv
                cases av <;> cases bv <;> simp only [Intrinsic, KeccakCall] at relation
                all_goals try contradiction
                obtain ⟨ha, hb, result⟩ := pack_body read _ _ _ _ (lookup_self ..)
                  ((lookup_other _ "a" "b" _ _ (by decide)).trans (lookup_self ..)) source
                cases result
                change _ = [Value.scalar out] at transfer
                cases transfer
                exact ⟨_, _, leftEval, rightEval, ha, hb, rfl⟩
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  | hintLog _ => simp only [String.reduceEq] at nameEq


/-- A stack allocation exposes its actual buffer and continuation. -/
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

/-- A successful store to the actual output buffer supplies its bounds and exact physical read. -/
private theorem store_tail (read : K → Option E) (env : Env) (base : K) (width line : Nat)
    (index value : Expr) (rest : List Stmt) (out : Outcome)
    (buffer : lookup env "out" = some ⟨.buffer base width, none⟩)
    (checked : Block Dsl.Pinned.source read env (.store line (.var "out") index value :: rest) out) :
    ∃ k x, integer Dsl.Pinned.source env index = some k ∧ k < width ∧
      Eval Dsl.Pinned.source read env value (.scalar x) ∧ read (base * gpow k) = some x ∧
      Block Dsl.Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | storeStack evaluated selected actual bound accessed =>
      obtain ⟨rfl, rfl⟩ := Value.buffer.inj (variable_value _ _ _ _ _ _ buffer selected)
      exact ⟨_, _, actual, bound, evaluated, accessed, tail⟩
    | storeHeap _ selected _ _ _ => cases variable_value _ _ _ _ _ _ buffer selected

/-- A successful bounded integer is its original natural value. -/
private theorem bounded_value (n k : Nat) (checked : Dsl.bounded n = some k) : k = n := by
  unfold Dsl.bounded at checked
  split at checked
  · exact (Option.some.inj checked).symm
  · cases checked

/-- Evaluating a literal stack index returns its original natural value. -/
private theorem literal_index (env : Env) (n k : Nat)
    (checked : integer Dsl.Pinned.source env (.lit n) = some k) : k = n :=
  bounded_value n k checked

/-- Integer addition in the two subsequent store indices retains the ordinary offset. -/
private theorem added_index (env : Env) (n d k : Nat)
    (checked : integer Dsl.Pinned.source env (.add (.lit n) (.lit d)) = some k) : k = n + d := by
  change (Dsl.bounded n >>= fun a => Dsl.bounded d >>= fun b => Dsl.bounded (a + b)) = some k at checked
  obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases bounded_value n a ha
  cases bounded_value d b hb
  exact bounded_value _ _ rest

/-- Reading an advised two-cell buffer recovers the same fixed-memory value at every occurrence. -/
private theorem index_read (read : K → Option E) (env : Env) (name : String)
    (base : K) (i : Fin 2) (x : E)
    (buffer : lookup env name = some ⟨.buffer base 2, none⟩)
    (checked : Eval Dsl.Pinned.source read env (.index (.var name) (.lit i.val)) (.scalar x)) :
    read (base * gpow i.val) = some x := by
  exact (source_stack_read _ _ _ _ _ base 2 i.val _ x buffer rfl
    (by simp only [integer, Dsl.bounded, show i.val < 2 ^ 128 by omega, ↓reduceIte]) checked).2

/-- The literal inverse expression evaluates to the exact tower inverse. -/
private theorem inverse_eval (read : K → Option E) (env : Env) (x : E)
    (checked : Eval Dsl.Pinned.source read env
      (.call "f192" [.lit 1, .lit 0, .lit 1]) (.scalar x)) : x = towerInv := by
  generalize nameEq : ("f192" : String) = name at checked
  cases checked with
  | f192 _ _ _ => rfl
  | call invoked =>
    cases nameEq
    have absent : Dsl.Pinned.source.function "f192" = none := by rfl
    cases invoked with
    | body found _ _ _ _ _ _ => rw [absent] at found; cases found
  | hintLog _ => simp only [String.reduceEq] at nameEq
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The source expression computes the high limb from its two actual advised reads. -/
def upperExpr (word lanes : String) : Expr :=
  .mul (.add (.mul (.add (.var word) (.index (.var lanes) (.lit 0)))
    (.call "f192" [.lit 1, .lit 0, .lit 1])) (.index (.var lanes) (.lit 1)))
    (.call "f192" [.lit 1, .lit 0, .lit 1])

/-- The original high-limb expression uses the exact input and both fixed advised cells. -/
private theorem upper_eval (read : K → Option E) (env : Env) (name lanes : String)
    (word low middle value : E) (base : K)
    (original : lookup env name = some ⟨.scalar word, none⟩)
    (buffer : lookup env lanes = some ⟨.buffer base 2, none⟩)
    (lowRead : read (base * gpow 0) = some low)
    (middleRead : read (base * gpow 1) = some middle)
    (checked : Eval Dsl.Pinned.source read env (upperExpr name lanes) (.scalar value)) :
    value = upper word low middle := by
  cases checked with
  | mul first inverse =>
    rw [inverse_eval _ _ _ inverse]
    cases first with
    | add first mid =>
      have midSame := Option.some.inj ((index_read read env lanes base 1 _ buffer mid).symm.trans middleRead)
      rw [midSame]
      cases first with
      | mul first inverse =>
        rw [inverse_eval _ _ _ inverse]
        cases first with
        | add originalEval lowEval =>
          have originalSame := Value.scalar.inj (variable_value _ _ _ _ _ _ original originalEval)
          have lowSame := Option.some.inj ((index_read read env lanes base 0 _ buffer lowEval).symm.trans lowRead)
          rw [originalSame, lowSame]
          rfl
        | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
    | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The exact pair-packing source body after its offset parameter is specialized. -/
def body (offset : Nat) : List Stmt :=
  substituteBlock "at" (.lit offset) Dsl.Pinned.function3.body

/-- The original source stores all three pair cells into its actual destination buffer. -/
theorem body_stores (read : K → Option E) (env : Env) (base : K) (width offset : Nat)
    (s t : E) (out : Outcome)
    (buffer : lookup env "out" = some ⟨.buffer base width, none⟩)
    (first : lookup env "s" = some ⟨.scalar s, none⟩)
    (second : lookup env "t" = some ⟨.scalar t, none⟩)
    (checked : Block Dsl.Pinned.source read env (body offset) out) :
    offset + 2 < width ∧
      read (base * gpow offset) = some (E.ofLimbs (s.limb 0) (s.limb 1) 0) ∧
      read (base * gpow (offset + 1)) = some (E.ofLimbs (s.limb 2) (t.limb 0) 0) ∧
      read (base * gpow (offset + 2)) = some (E.ofLimbs (t.limb 1) (t.limb 2) 0) := by
  simp only [body, Dsl.Pinned.function3, substituteBlock, Stmt.substitute, Stmt.binds,
    Expr.substitute, List.map_cons, List.map_nil] at checked
  dsimp at checked
  obtain ⟨sBase, tail⟩ := stack_let_tail _ _ 559 "s_lo" 2 _ _ checked
  obtain ⟨tBase, tail⟩ := stack_let_tail _ _ 560 "t_lo" 2 _ _ tail
  let current := bind (bind env "s_lo" (.buffer sBase 2) none) "t_lo" (.buffer tBase 2) none
  change Block Dsl.Pinned.source read current _ out at tail
  have outBinding : lookup current "out" = some ⟨.buffer base width, none⟩ := buffer
  have sBinding : lookup current "s" = some ⟨.scalar s, none⟩ := first
  have tBinding : lookup current "t" = some ⟨.scalar t, none⟩ := second
  have sBuffer : lookup current "s_lo" = some ⟨.buffer sBase 2, none⟩ :=
    (lookup_other _ "t_lo" "s_lo" _ _ (by decide)).trans (lookup_self ..)
  have tBuffer : lookup current "t_lo" = some ⟨.buffer tBase 2, none⟩ := lookup_self ..
  obtain ⟨_, tail⟩ := call_tail _ _ 561 _ _ _ _ tail
  obtain ⟨_, tail⟩ := call_tail _ _ 562 _ _ _ _ tail
  obtain ⟨i0, c0, hi0, _, c0Eval, stored0, tail⟩ := store_tail _ _ base width 563 _ _ _ _ outBinding tail
  cases literal_index current offset i0 hi0
  obtain ⟨s0, s1, s0Eval, s1Eval, s0InK, s1InK, c0Same⟩ := pack_eval _ _ _ _ c0 c0Eval
  have s0Read := index_read read current "s_lo" sBase 0 s0 sBuffer s0Eval
  have s1Read := index_read read current "s_lo" sBase 1 s1 sBuffer s1Eval
  obtain ⟨i1, c1, hi1, _, c1Eval, stored1, tail⟩ := store_tail _ _ base width 564 _ _ _ _ outBinding tail
  cases added_index current offset 1 i1 hi1
  obtain ⟨s2, t0, s2Eval, t0Eval, s2InK, t0InK, c1Same⟩ := pack_eval _ _ _ _ c1 c1Eval
  have s2Same := upper_eval read current "s" "s_lo" s s0 s1 s2 sBase sBinding sBuffer s0Read s1Read s2Eval
  have t0Read := index_read read current "t_lo" tBase 0 t0 tBuffer t0Eval
  obtain ⟨i2, c2, hi2, bound, c2Eval, stored2, _⟩ := store_tail _ _ base width 565 _ _ _ _ outBinding tail
  cases added_index current offset 2 i2 hi2
  obtain ⟨t1, t2, t1Eval, t2Eval, t1InK, t2InK, c2Same⟩ := pack_eval _ _ _ _ c2 c2Eval
  have t1Read := index_read read current "t_lo" tBase 1 t1 tBuffer t1Eval
  have t2Same := upper_eval read current "t" "t_lo" t t0 t1 t2 tBase tBinding tBuffer t0Read t1Read t2Eval
  obtain ⟨s0Same, s1Same, sHigh⟩ := upper_limbs s s0 s1 s0InK s1InK (s2Same ▸ s2InK)
  obtain ⟨t0Same, t1Same, tHigh⟩ := upper_limbs t t0 t1 t0InK t1InK (t2Same ▸ t2InK)
  have packed0 := pack64x2_sound (a := s0) (b := s1) (out := c0)
    (by simp only [pack64x2, s0InK, s1InK, and_self, ↓reduceIte, c0Same])
  have packed1 := pack64x2_sound (a := s2) (b := t0) (out := c1)
    (by simp only [pack64x2, s2InK, t0InK, and_self, ↓reduceIte, c1Same])
  have packed2 := pack64x2_sound (a := t1) (b := t2) (out := c2)
    (by simp only [pack64x2, t1InK, t2InK, and_self, ↓reduceIte, c2Same])
  rw [packed0.1, s0Same, s1Same] at stored0
  rw [packed1.1, s2Same.trans sHigh, t0Same] at stored1
  rw [packed2.1, t1Same, t2Same.trans tHigh] at stored2
  simpa only [limb_ofK, Fin.val_zero, ↓reduceIte] using And.intro bound (And.intro stored0 (And.intro stored1 stored2))


/-- An actual invocation stores all six original limbs in the three destination cells. -/
theorem invoke_stores (read : K → Option E) (caller : Env) (dest index first second : Expr)
    (base : K) (width offset : Nat) (s t : E) (result : List Value)
    (destination : ∀ value, Eval Dsl.Pinned.source read caller dest value → value = .buffer base width)
    (firstValue : ∀ value, Eval Dsl.Pinned.source read caller first value → value = .scalar s)
    (secondValue : ∀ value, Eval Dsl.Pinned.source read caller second value → value = .scalar t)
    (selected : constArgument Dsl.Pinned.source caller index = some (.lit offset))
    (checked : Invoke Dsl.Pinned.source read caller "pack_pair" [dest, index, first, second] result) :
    offset + 2 < width ∧
      read (base * gpow offset) = some (E.ofLimbs (s.limb 0) (s.limb 1) 0) ∧
      read (base * gpow (offset + 1)) = some (E.ofLimbs (s.limb 2) (t.limb 0) 0) ∧
      read (base * gpow (offset + 2)) = some (E.ofLimbs (t.limb 1) (t.limb 2) 0) := by
  have expected : Dsl.Pinned.source.function "pack_pair" = some Dsl.Pinned.function3 := by rfl
  cases checked with
  | body found params specialized source _ _ _ | fallthrough found _ params specialized source =>
    cases Option.some.inj (found.symm.trans expected)
    change (constArgument Dsl.Pinned.source caller index >>= fun replacement =>
      some (substituteBlock "at" replacement Dsl.Pinned.function3.body)) = some _ at specialized
    rw [selected] at specialized
    change some (body offset) = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | inlineScalar destEval params =>
      cases destination _ destEval
      cases params with
      | const _ params =>
        cases params with
        | inlineScalar firstEval params =>
          cases firstValue _ firstEval
          cases params with
          | inlineScalar secondEval params =>
            cases secondValue _ secondEval
            apply body_stores read _ base width offset s t _ ?_ ?_ ?_ source
            · exact lookup_self ..
            · exact (lookup_other _ "out" "s" _ _ (by decide)).trans
                ((lookup_other _ "at" "s" _ _ (by decide)).trans (lookup_self ..))
            · exact (lookup_other _ "out" "t" _ _ (by decide)).trans
                ((lookup_other _ "at" "t" _ _ (by decide)).trans
                  ((lookup_other _ "s" "t" _ _ (by decide)).trans (lookup_self ..)))
      | constGPow found _ =>
        have impossible := Option.some.inj (found.symm.trans selected)
        cases impossible


/-- The packed byte string agrees with the carried statement's full extension-field encoding. -/
theorem cells_extension_bytes (s t : E) :
    ((cells s t).foldlM (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
      ByteArray.empty : Except String ByteArray) = .ok (Commit.leafBytes (Commit.extensionLeaf [s, t])) := by
  exact cells_bytes s t

/-- The pair's full extension-field encoding occupies exactly forty-eight bytes. -/
theorem pair_bytes_size (s t : E) : (Commit.leafBytes (Commit.extensionLeaf [s, t])).size = 48 := by
  simp only [Commit.leafBytes, Commit.extensionLeaf, ByteArray.size, List.size_toArray,
    List.length_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Commit.wordBytes_length, List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append]
  rfl

/-- A successful source invocation binds the canonical forty-eight-byte encoding to actual memory cells. -/
theorem invoke_bytes (read : K → Option E) (caller : Env) (dest index first second : Expr)
    (base : K) (width offset : Nat) (s t : E) (result : List Value)
    (destination : ∀ value, Eval Dsl.Pinned.source read caller dest value → value = .buffer base width)
    (firstValue : ∀ value, Eval Dsl.Pinned.source read caller first value → value = .scalar s)
    (secondValue : ∀ value, Eval Dsl.Pinned.source read caller second value → value = .scalar t)
    (selected : constArgument Dsl.Pinned.source caller index = some (.lit offset))
    (checked : Invoke Dsl.Pinned.source read caller "pack_pair" [dest, index, first, second] result) :
    ∃ c0 c1 c2,
      offset + 2 < width ∧ read (base * gpow offset) = some c0 ∧
      read (base * gpow (offset + 1)) = some c1 ∧ read (base * gpow (offset + 2)) = some c2 ∧
      (∀ cell ∈ [c0, c1, c2], IsCanonical128 cell) ∧
      (([c0, c1, c2].foldlM (fun bytes cell => do return bytes ++ (← GuestReader.cellBytes cell))
        ByteArray.empty : Except String ByteArray) = .ok (Commit.leafBytes (Commit.extensionLeaf [s, t]))) := by
  obtain ⟨bound, r0, r1, r2⟩ := invoke_stores read caller dest index first second base width offset s t result
    destination firstValue secondValue selected checked
  exact ⟨_, _, _, bound, r0, r1, r2, cells_canonical s t, cells_extension_bytes s t⟩

end LeanVmSecurity.Recursion.GuestReader.PairPacking
