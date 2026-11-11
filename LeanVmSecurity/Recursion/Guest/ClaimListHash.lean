/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.HashStream
public import LeanVmSecurity.Recursion.Guest.ClaimListLast

/-! Original claim-list block loops absorb chronological cells into their actual physical state chain. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ClaimListHash
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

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
private theorem state_keyword (read : K → Option E) (env : Env) (name : String) (pointer : E) (actual : Value)
    (found : lookup env name = some ⟨.scalar pointer, none⟩)
    (checked : Eval Pinned.source read env
      (.call "__kw_state" [.slice (.var name) (.lit 0) (.lit 13)]) actual) :
    actual = .keyword "state" (.heapRun pointer 13) := by
  generalize nameEq : ("__kw_state" : String) = name at checked
  cases checked with
  | keyword _ evaluated =>
    cases nameEq
    cases slice_value read env name pointer 13 (by decide) _ found evaluated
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
private theorem final_keyword (read : K → Option E) (env : Env) (actual : Value)
    (checked : Eval Pinned.source read env (.call "__kw_final" [.lit 0]) actual) :
    actual = .keyword "final" (.scalar 0) := by
  generalize nameEq : ("__kw_final" : String) = name at checked
  cases checked with
  | keyword _ evaluated =>
    cases nameEq
    cases evaluated with
    | lit _ =>
      rw [show ("__kw_final".drop 5).toString = "final" by
        rw [String.Slice.toString_eq]
        apply String.ext
        rw [String.toList_copy_drop]
        rfl]
      rfl
    | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  | call invoked =>
    cases nameEq
    have absent : Pinned.source.function "__kw_final" = none := rfl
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

/-- Scalar multiplication preserves both actual evaluated operands. -/
private theorem mul_value (read : K → Option E) (env : Env) (left right : Expr) (a b : E)
    (leftValue : ∀ value, Eval Pinned.source read env left value → value = .scalar a)
    (rightValue : ∀ value, Eval Pinned.source read env right value → value = .scalar b)
    (value : Value) (checked : Eval Pinned.source read env (.mul left right) value) :
    value = .scalar (a * b) := by
  cases checked with
  | mul first second =>
    cases Value.scalar.inj (leftValue _ first)
    cases Value.scalar.inj (rightValue _ second)
    rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A bounded static power retains the exact field exponent. -/
private theorem pow_value (read : K → Option E) (env : Env) (expr exponent : Expr) (x : E) (n : Nat)
    (number : integer Pinned.source env exponent = some n)
    (input : ∀ value, Eval Pinned.source read env expr value → value = .scalar x)
    (value : Value) (checked : Eval Pinned.source read env (.pow expr exponent) value) :
    value = .scalar (x ^ n) := by
  cases checked with
  | pow first count _ =>
    cases Value.scalar.inj (input _ first)
    cases Option.some.inj (count.symm.trans number)
    rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A pure scalar assignment exposes its original continuation and exact integer metadata. -/
private theorem let_tail (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (rhs : Expr) (x : E) (rest : List Stmt) (out : Outcome)
    (notList : ∀ es, rhs ≠ .listLit es)
    (integerValue : bindingInteger Pinned.source env rhs = none)
    (value : ∀ actual, Eval Pinned.source read env rhs actual → actual = .scalar x)
    (checked : Block Pinned.source read env (.let_ line name rhs :: rest) out) :
    Block Pinned.source read (bind env name (.scalar x) none) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases value _ evaluated
      rw [integerValue] at tail
      exact tail
    | letList evaluated stores => exact False.elim (notList _ rfl)

/-- One exact source block-loop body, parameterized by its original line and claim count. -/
def round (line count : Nat) (chain entries : String) : List Stmt :=
  [.let_ line "st" (.mul (.var chain) (.pow (.var "xq") (.lit 13))),
   .let_ (line + 1) "nxt" (.mul (.var "st") (.gpow 13)),
   .let_ (line + 2) "blk" (.mul (.var entries) (.pow (.var "xq") (.mul (.lit 4) (.lit count)))),
   .unroll (line + 3) "j" (.lit 0) (.lit count)
     [.hintWitness (line + 4) (.slice (.var "blk") (.mul (.lit 4) (.var "j"))
       (.add (.mul (.lit 4) (.var "j")) (.lit 4))) "claims"],
   .call (line + 5) "keccak_cells" [.slice (.var "blk") (.lit 0) (.mul (.lit 4) (.lit count)),
     .slice (.var "nxt") (.lit 0) (.lit 13),
     .call "__kw_state" [.slice (.var "st") (.lit 0) (.lit 13)], .call "__kw_final" [.lit 0]]]

/-- A full unpadded source call exposes the actual message, previous state and all thirteen next-state reads. -/
private theorem unpadded_output (read : K → Option E) (block previous next : E) (width : Nat)
    (checked : KeccakCall read "keccak_cells" [.heapRun block width, .heapRun next 13,
      .keyword "state" (.heapRun previous 13), .keyword "final" (.scalar 0)]) :
    ∃ cells prior, words read (.heapRun block width) = some cells ∧ cells ≠ [] ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun previous 13) = some prior ∧
      prior.length = 13 ∧ (∀ x ∈ prior, IsCanonical128 x) ∧
      ∀ i : Fin 13, readField read (next * ofK (gpow i.val)) = some
        (sponge cells none (cellsToState false (fun j => prior[j.val]?.getD 0)) i) := by
  simp only [KeccakCall, show "keccak_cells" ≠ "keccak" from by decide, ↓reduceIte] at checked
  obtain ⟨a,b,rest,cells,len,state,final,args,accessed,nonempty,canonical,length,initial,finish,start,starting,output⟩ := checked
  cases args
  change some none = some len at length
  change some (some (.heapRun previous 13)) = some state at initial
  change some (some (.scalar 0)) = some final at finish
  cases Option.some.inj length
  cases Option.some.inj initial
  cases Option.some.inj finish
  obtain ⟨prior, previousRead, previousLength, previousCanonical, rfl⟩ := starting
  change none = none ∧ Output read (.heapRun next 13)
    (sponge cells none (cellsToState false (fun j => prior[j.val]?.getD 0))) at output
  obtain ⟨_,n,allowed,size,reads⟩ := output
  cases size
  exact ⟨cells,prior,accessed,nonempty,canonical,previousRead,previousLength,previousCanonical,
    fun i => reads i i.isLt⟩

/-- The residual message slice covers exactly four cells per source claim. -/
private theorem message_slice (read : K → Option E) (env : Env) (pointer : E)
    (count : Nat) (bound : count ≤ 136) (actual : Value)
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

/-- A statement known to preserve its environment exposes its actual same-environment continuation. -/
private theorem unchanged_tail (read : K → Option E) (env : Env) (stmt : Stmt)
    (rest : List Stmt) (out : Outcome)
    (preserves : ∀ result, Translation.Dsl.Statement Pinned.source read env stmt result → result = .next env)
    (checked : Block Pinned.source read env (stmt :: rest) out) :
    Translation.Dsl.Statement Pinned.source read env stmt (.next env) ∧ Block Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases preserves _ statement
  | next statement tail => cases preserves _ statement; exact ⟨statement, tail⟩

/-- The actual block advice occurrence preserves the lexical environment. -/
private theorem hint_out (read : K → Option E) (env : Env) (line index : Nat) (out : Outcome)
    (checked : Block Pinned.source read env
      (substituteBlock "j" (.lit index)
        [.hintWitness line (.slice (.var "blk") (.mul (.lit 4) (.var "j"))
          (.add (.mul (.lit 4) (.var "j")) (.lit 4))) "claims"]) out) :
    out = .next env := by
  dsimp only [substituteBlock, Stmt.substitute, Stmt.binds] at checked
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement
    cases tail
    rfl

/-- Every executed block-advice iteration preserves the original lexical bindings. -/
private theorem unroll_out (read : K → Option E) (env : Env) (line lo hi : Nat) (out : Outcome)
    (checked : Unroll Pinned.source read env "j"
      [.hintWitness line (.slice (.var "blk") (.mul (.lit 4) (.var "j"))
        (.add (.mul (.lit 4) (.var "j")) (.lit 4))) "claims"] lo hi out) : out = .next env := by
  suffices bounded : ∀ count lo hi env out, hi-lo=count → Unroll Pinned.source read env "j"
      [.hintWitness line (.slice (.var "blk") (.mul (.lit 4) (.var "j"))
        (.add (.mul (.lit 4) (.var "j")) (.lit 4))) "claims"] lo hi out → out = .next env by
    exact bounded (hi-lo) lo hi env out rfl checked
  intro count
  induction count using Nat.strong_induction_on with
  | h count ih =>
    intro lo hi env out gap checked
    cases checked with
    | done => rfl
    | step bound first rest =>
      cases hint_out read env line lo _ first
      exact ih (hi-(lo+1)) (by omega) (lo+1) hi env out rfl rest
    | returned bound first => cases hint_out read env line lo _ first

/-- The exact block precompile call supplies all actual state-chain and message accesses. -/
private theorem block_call (read : K → Option E) (env : Env) (line count : Nat)
    (bound : count ≤ 136) (previous next block : E) (out : Outcome)
    (state : lookup env "st" = some ⟨.scalar previous, none⟩)
    (dest : lookup env "nxt" = some ⟨.scalar next, none⟩)
    (message : lookup env "blk" = some ⟨.scalar block, none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.call line "keccak_cells" [.slice (.var "blk") (.lit 0) (.mul (.lit 4) (.lit count)),
        .slice (.var "nxt") (.lit 0) (.lit 13),
        .call "__kw_state" [.slice (.var "st") (.lit 0) (.lit 13)], .call "__kw_final" [.lit 0]]) out) :
    out = .next env ∧ ∃ cells prior,
      words read (.heapRun block (4 * count)) = some cells ∧ cells ≠ [] ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun previous 13) = some prior ∧
      prior.length = 13 ∧ (∀ x ∈ prior, IsCanonical128 x) ∧
      ∀ i : Fin 13, readField read (next * ofK (gpow i.val)) = some
        (sponge cells none (cellsToState false (fun j => prior[j.val]?.getD 0)) i) := by
  obtain ⟨rfl, values, args, actual⟩ := intrinsic read env line _ out checked
  refine ⟨rfl, ?_⟩
  cases args with
  | cons first rest =>
    cases message_slice read env block count bound _ message first
    cases rest with
    | cons second rest =>
      cases slice_value read env "nxt" next 13 (by decide) _ dest second
      cases rest with
      | cons third rest =>
        cases state_keyword read env "st" previous _ state third
        cases rest with
        | cons fourth rest =>
          cases final_keyword read env _ fourth
          cases rest
          exact unpadded_output read block previous next _ actual

/-- One actual big/group iteration absorbs its exact chronological cells into the next physical state. -/
theorem round_hash (read : K → Option E) (env : Env) (line count : Nat) (bound : count ≤ 136)
    (chainName entriesName : String) (chain entries counter : E) (out : Outcome)
    (freshSt : "st" ≠ entriesName) (freshNext : "nxt" ≠ entriesName)
    (state : lookup env chainName = some ⟨.scalar chain, none⟩)
    (message : lookup env entriesName = some ⟨.scalar entries, none⟩)
    (index : lookup env "xq" = some ⟨.scalar counter, none⟩)
    (checked : Block Pinned.source read env (round line count chainName entriesName) out) :
    ∃ after cells prior, out = .next after ∧
      words read (.heapRun (entries * counter ^ (4 * count)) (4 * count)) = some cells ∧ cells ≠ [] ∧
      (∀ x ∈ cells, IsCanonical128 x) ∧ words read (.heapRun (chain * counter ^ 13) 13) = some prior ∧
      prior.length = 13 ∧ (∀ x ∈ prior, IsCanonical128 x) ∧
      ∀ i : Fin 13, readField read ((chain * counter ^ 13 * ofK (gpow 13)) * ofK (gpow i.val)) = some
        (sponge cells none (cellsToState false (fun j => prior[j.val]?.getD 0)) i) := by
  simp only [round] at checked
  have stateInteger : bindingInteger Pinned.source env
      (.mul (.var chainName) (.pow (.var "xq") (.lit 13))) = none := by
    simp only [bindingInteger, integer, state, Option.bind_some]
    rfl
  have first := let_tail read env line "st" _ (chain * counter ^ 13) _ out
    (by intro es equal; cases equal) stateInteger
    (mul_value read env _ _ chain (counter ^ 13)
      (fun value checked => variable_value _ _ _ _ _ value state checked)
      (pow_value read env _ _ counter 13 (integer_lit env 13 (by decide))
        (fun value checked => variable_value _ _ _ _ _ value index checked))) checked
  let st := chain * counter ^ 13
  let withState := bind env "st" (.scalar st) none
  change Block Pinned.source read withState _ out at first
  have stateBinding : lookup withState "st" = some ⟨.scalar st, none⟩ := lookup_self ..
  have nextInteger : bindingInteger Pinned.source withState (.mul (.var "st") (.gpow 13)) = none := by
    simp only [bindingInteger, integer, stateBinding, Option.bind_some]
    rfl
  have second := let_tail read withState (line+1) "nxt" _ (st * ofK (gpow 13)) _ out
    (by intro es equal; cases equal) nextInteger
    (mul_value read withState _ _ st (ofK (gpow 13))
      (fun value checked => variable_value _ _ _ _ _ value stateBinding checked) (by
        intro value checked
        cases checked with
        | gpow => rfl
        | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h)) first
  let withNext := bind withState "nxt" (.scalar (st * ofK (gpow 13))) none
  change Block Pinned.source read withNext _ out at second
  have entryBinding : lookup withNext entriesName = some ⟨.scalar entries, none⟩ :=
    (lookup_other _ _ _ _ _ freshNext).trans ((lookup_other _ _ _ _ _ freshSt).trans message)
  have indexBinding : lookup withNext "xq" = some ⟨.scalar counter, none⟩ :=
    (lookup_other _ "nxt" "xq" _ _ (by decide)).trans
      ((lookup_other _ "st" "xq" _ _ (by decide)).trans index)
  have blockInteger : bindingInteger Pinned.source withNext
      (.mul (.var entriesName) (.pow (.var "xq") (.mul (.lit 4) (.lit count)))) = none := by
    simp only [bindingInteger, integer, entryBinding, Option.bind_some]
    rfl
  have number : integer Pinned.source withNext (.mul (.lit 4) (.lit count)) = some (4*count) := by
    change (integer Pinned.source withNext (.lit 4) >>= fun a =>
      integer Pinned.source withNext (.lit count) >>= fun b => Translation.Dsl.bounded (a*b)) = _
    rw [integer_lit withNext 4 (by decide), integer_lit withNext count (by omega)]
    change Translation.Dsl.bounded (4*count) = some (4*count)
    simp only [Translation.Dsl.bounded, show 4*count < 2^128 by omega, ↓reduceIte]
  have third := let_tail read withNext (line+2) "blk" _ (entries * counter ^ (4*count)) _ out
    (by intro es equal; cases equal) blockInteger
    (mul_value read withNext _ _ entries (counter ^ (4*count))
      (fun value checked => variable_value _ _ _ _ _ value entryBinding checked)
      (pow_value read withNext _ _ counter (4*count) number
        (fun value checked => variable_value _ _ _ _ _ value indexBinding checked))) second
  let current := bind withNext "blk" (.scalar (entries * counter ^ (4*count))) none
  change Block Pinned.source read current _ out at third
  have preserves : ∀ result, Translation.Dsl.Statement Pinned.source read current
      (.unroll (line+3) "j" (.lit 0) (.lit count)
        [.hintWitness (line+4) (.slice (.var "blk") (.mul (.lit 4) (.var "j"))
          (.add (.mul (.lit 4) (.var "j")) (.lit 4))) "claims"]) result → result = .next current := by
    intro result checked
    cases checked with
    | unroll _ _ _ actual => exact unroll_out read current (line+4) _ _ result actual
  obtain ⟨_, tail⟩ := unchanged_tail read current _ _ out preserves third
  have stateNow : lookup current "st" = some ⟨.scalar st, none⟩ :=
    (lookup_other _ "blk" "st" _ _ (by decide)).trans
      ((lookup_other _ "nxt" "st" _ _ (by decide)).trans stateBinding)
  have nextNow : lookup current "nxt" = some ⟨.scalar (st * ofK (gpow 13)), none⟩ := by
    exact (lookup_other _ "blk" "nxt" _ _ (by decide)).trans (lookup_self ..)
  have blockNow : lookup current "blk" = some ⟨.scalar (entries * counter ^ (4*count)), none⟩ := lookup_self ..
  obtain ⟨step, tail⟩ := unchanged_tail read current _ [] out
    (fun result actual => (block_call read current (line+5) count bound _ _ _ result stateNow nextNow blockNow actual).1) tail
  obtain ⟨_,cells,prior,reads,nonempty,canonical,previousRead,width,priorCanonical,output⟩ :=
    block_call read current (line+5) count bound _ _ _ _ stateNow nextNow blockNow step
  cases tail
  exact ⟨current,cells,prior,rfl,reads,nonempty,canonical,previousRead,width,priorCanonical,output⟩

/-- Guarded physical state reads retain the complete source sponge state. -/
def StateAt (read : K → Option E) (pointer : E) (state : KeccakState) : Prop :=
  ∀ i : Fin 13, readField read (pointer * ofK (gpow i.val)) = some (stateToCells false state i)

/-- Successful optional reads over a list preserve its exact mapped values. -/
private theorem map_reads {α β : Type} (input : List α) (read : α → Option β) (value : α → β)
    (actual : ∀ i ∈ input, read i = some (value i)) : input.mapM read = some (input.map value) := by
  induction input with
  | nil => rfl
  | cons first rest ih =>
    rw [List.mapM_cons, actual first (List.mem_cons_self ..),
      ih (fun i member => actual i (List.mem_cons_of_mem _ member))]
    rfl

/-- Actual reads of a finite heap state materialize all thirteen cells in order. -/
theorem state_words (read : K → Option E) (pointer : E) (cells : Fin 13 → E)
    (actual : ∀ i : Fin 13, readField read (pointer * ofK (gpow i.val)) = some (cells i)) :
    words read (.heapRun pointer 13) = some (List.ofFn cells) := by
  let values : Nat → E := fun i => if h : i < 13 then cells ⟨i,h⟩ else 0
  have reads := map_reads (List.range 13) (fun i => readField read (pointer * ofK (gpow i))) values (by
    intro i member
    have bound : i < 13 := List.mem_range.mp member
    simpa only [values, bound, ↓reduceDIte] using actual ⟨i,bound⟩)
  have same : (List.range 13).map values = List.ofFn cells := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_ofFn]
    · intro i left right
      have bound : i < 13 := by simpa only [List.length_ofFn] using right
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, values, bound, ↓reduceDIte]
  exact reads.trans (congrArg some same)

/-- Exact thirteen-cell state materialization reconstructs the entire lane state. -/
theorem state_initial (state : KeccakState) :
    cellsToState false (fun i => (List.ofFn (stateToCells false state))[i.val]?.getD 0) = state := by
  have values : (fun i : Fin 13 => (List.ofFn (stateToCells false state))[i.val]?.getD 0) =
      stateToCells false state := by
    funext i
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
  rw [values, cellsToState_stateToCells]

/-- Consecutive heap slices concatenate without changing their guarded physical addresses. -/
theorem heap_append (read : K → Option E) (pointer : E) (first rest : Nat) :
    words read (.heapRun pointer (first + rest)) =
      (do let left ← words read (.heapRun pointer first)
          let right ← words read (.heapRun (pointer * ofK (gpow first)) rest)
          pure (left ++ right)) := by
  have addresses : (fun i => readField read (pointer * ofK (gpow (first+i)))) =
      (fun i => readField read ((pointer * ofK (gpow first)) * ofK (gpow i))) := by
    funext i
    rw [show gpow (first+i) = gpow first * gpow i from pow_add g first i, ofK_mul, mul_assoc]
  simp only [words, List.range_add, List.mapM_append, List.mapM_map, Function.comp_def, addresses]

/-- Successful heap materialization retains its exact declared width. -/
private theorem heap_length (read : K → Option E) (pointer : E) (width : Nat) (cells : List E)
    (actual : words read (.heapRun pointer width) = some cells) : cells.length = width := by
  have length {α β : Type} (input : List α) (f : α → Option β) (values : List β)
      (actual : input.mapM f = some values) : values.length = input.length := by
    induction input generalizing values with
    | nil => cases actual; rfl
    | cons first rest ih =>
      simp only [List.mapM_cons] at actual
      obtain ⟨value, _, actual⟩ := Option.bind_eq_some_iff.mp actual
      obtain ⟨tail, read, same⟩ := Option.bind_eq_some_iff.mp actual
      cases same
      exact congrArg Nat.succ (ih tail read)
  exact (length (List.range width) _ cells actual).trans List.length_range

/-- Reconstructing and repacking an unpadded source result preserves all thirteen cells. -/
theorem sponge_repack (cells : List E) (initial : KeccakState) :
    stateToCells false (cellsToState false (sponge cells none initial)) = sponge cells none initial := by
  unfold sponge
  rw [cellsToState_stateToCells]

/-- Absorbing no cells without padding preserves the complete initial state. -/
theorem unpadded_empty (initial : KeccakState) :
    cellsToState false (sponge [] none initial) = initial := by
  change cellsToState false (stateToCells false initial) = initial
  exact cellsToState_stateToCells false initial

/-- One actual iteration advances the entire physical state from its exact initial lanes. -/
theorem round_state (read : K → Option E) (env : Env) (line count : Nat) (bound : count ≤ 136)
    (chainName entriesName : String) (chain entries counter : E) (initial : KeccakState) (out : Outcome)
    (freshSt : "st" ≠ entriesName) (freshNext : "nxt" ≠ entriesName)
    (state : lookup env chainName = some ⟨.scalar chain, none⟩)
    (message : lookup env entriesName = some ⟨.scalar entries, none⟩)
    (index : lookup env "xq" = some ⟨.scalar counter, none⟩)
    (before : StateAt read (chain * counter ^ 13) initial)
    (checked : Block Pinned.source read env (round line count chainName entriesName) out) :
    ∃ after cells, out = .next after ∧
      words read (.heapRun (entries * counter ^ (4*count)) (4*count)) = some cells ∧
      cells.length = 4*count ∧ (∀ x ∈ cells, IsCanonical128 x) ∧
      StateAt read (chain * counter ^ 13 * ofK (gpow 13)) (cellsToState false (sponge cells none initial)) := by
  obtain ⟨after,cells,prior,outcome,reads,_,canonical,previousRead,_,_,output⟩ :=
    round_hash read env line count bound chainName entriesName chain entries counter out freshSt freshNext state message index checked
  have previous := state_words read (chain * counter ^ 13) (stateToCells false initial) before
  cases Option.some.inj (previousRead.symm.trans previous)
  rw [state_initial] at output
  refine ⟨after,cells,outcome,reads,heap_length read _ _ cells reads,canonical,?_⟩
  intro i
  rw [sponge_repack]
  exact output i

/-- A loop counter's static field power advances by its exact natural cell stride. -/
private theorem counter_power (i stride : Nat) :
    (ofK (gpow i) : E) ^ stride = ofK (gpow (stride*i)) := by
  change (ofK (g ^ i)) ^ stride = ofK (g ^ (stride*i))
  rw [Nat.mul_comm stride i, pow_mul]
  exact (map_pow (algebraMap K E) (gpow i) stride).symm

/-- Appending a natural address offset retains the exact field-valued pointer product. -/
private theorem pointer_add (pointer : E) (first rest : Nat) :
    pointer * ofK (gpow (first+rest)) = (pointer * ofK (gpow first)) * ofK (gpow rest) := by
  rw [show gpow (first+rest) = gpow first * gpow rest from pow_add g first rest, ofK_mul, mul_assoc]

/-- A successful runtime loop at its exact stopping counter executes no further iterations. -/
private theorem loop_done (read : K → Option E) (env : Env) (body : List Stmt) (stop : K) (out : Outcome)
    (checked : Loop Pinned.source read env "xq" body stop stop out) : out = .next env := by
  cases checked with
  | done => rfl
  | step nonfinal _ _ | returned nonfinal _ => exact False.elim (nonfinal rfl)

/-- A nonfinal runtime counter exposes the actual first iteration and its successful continuation or return. -/
private theorem loop_next (read : K → Option E) (env : Env) (body : List Stmt)
    (current stop : K) (out : Outcome) (nonfinal : current ≠ stop)
    (checked : Loop Pinned.source read env "xq" body current stop out) :
    (∃ middle, Block Pinned.source read (bind env "xq" (.scalar (ofK current)) none) body (.next middle) ∧
      Loop Pinned.source read env "xq" body (current*g) stop out) ∨
    (∃ values, out = .returned values ∧
      Block Pinned.source read (bind env "xq" (.scalar (ofK current)) none) body (.returned values)) := by
  cases checked with
  | done => exact False.elim (nonfinal rfl)
  | step _ first rest => exact Or.inl ⟨_,first,rest⟩
  | returned _ first => exact Or.inr ⟨_,rfl,first⟩

/-- Every actual full-block loop absorbs precisely its bounded chronological region into the physical final state. -/
theorem loop_state (read : K → Option E) (env : Env) (line chunk : Nat) (chunkBound : chunk ≤ 136)
    (aligned : chunk % 17 = 0) (chainName entriesName : String) (chain entries : E)
    (freshChain : "xq" ≠ chainName) (freshEntry : "xq" ≠ entriesName)
    (freshSt : "st" ≠ entriesName) (freshNext : "nxt" ≠ entriesName)
    (state : lookup env chainName = some ⟨.scalar chain, none⟩)
    (message : lookup env entriesName = some ⟨.scalar entries, none⟩)
    (start stop : Nat) (ordered : start ≤ stop) (stopBound : stop < 2^64-1)
    (initial : KeccakState) (out : Outcome)
    (before : StateAt read (chain * ofK (gpow (13*start))) initial)
    (checked : Loop Pinned.source read env "xq" (round line chunk chainName entriesName)
      (gpow start) (gpow stop) out) :
    out = .next env ∧ ∃ cells,
      words read (.heapRun (entries * ofK (gpow (4*chunk*start))) (4*chunk*(stop-start))) = some cells ∧
      cells.length = 4*chunk*(stop-start) ∧ (∀ x ∈ cells, IsCanonical128 x) ∧
      StateAt read (chain * ofK (gpow (13*stop))) (cellsToState false (sponge cells none initial)) := by
  suffices all : ∀ remaining start, stop-start=remaining → start ≤ stop → ∀ initial out,
      StateAt read (chain * ofK (gpow (13*start))) initial →
      Loop Pinned.source read env "xq" (round line chunk chainName entriesName) (gpow start) (gpow stop) out →
      out = .next env ∧ ∃ cells,
        words read (.heapRun (entries * ofK (gpow (4*chunk*start))) (4*chunk*(stop-start))) = some cells ∧
        cells.length = 4*chunk*(stop-start) ∧ (∀ x ∈ cells, IsCanonical128 x) ∧
        StateAt read (chain * ofK (gpow (13*stop))) (cellsToState false (sponge cells none initial)) by
    exact all (stop-start) start rfl ordered initial out before checked
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
    intro start gap ordered initial out before checked
    by_cases finished : start = stop
    · subst start
      refine ⟨loop_done read env _ _ out checked, [], ?_, ?_, ?_, ?_⟩
      · simp only [Nat.sub_self, Nat.mul_zero, words, List.range_zero, List.mapM_nil]
        rfl
      · simp only [List.length_nil, Nat.sub_self, Nat.mul_zero]
      · intro x member; cases member
      · rw [unpadded_empty]; exact before
    · have nonfinal : gpow start ≠ gpow stop := by
        intro same
        exact finished (gpow_injOn (by change start < 2^64-1; omega) stopBound same)
      have stateBinding : lookup (bind env "xq" (.scalar (ofK (gpow start))) none) chainName =
          some ⟨.scalar chain, none⟩ := (lookup_other _ _ _ _ _ freshChain).trans state
      have entryBinding : lookup (bind env "xq" (.scalar (ofK (gpow start))) none) entriesName =
          some ⟨.scalar entries, none⟩ := (lookup_other _ _ _ _ _ freshEntry).trans message
      have initialRead : StateAt read (chain * (ofK (gpow start))^13) initial := by
        rw [counter_power]; exact before
      rcases loop_next read env _ _ _ out nonfinal checked with ⟨middle,first,rest⟩ | ⟨values,rfl,first⟩
      · obtain ⟨after,cells,_,reads,width,canonical,nextState⟩ :=
          round_state read _ line chunk chunkBound chainName entriesName chain entries (ofK (gpow start)) initial _
            freshSt freshNext stateBinding entryBinding (lookup_self ..) initialRead first
        simp only [counter_power] at reads nextState
        have nextAddress : chain * ofK (gpow (13*start)) * ofK (gpow 13) =
            chain * ofK (gpow (13*(start+1))) := by
          rw [← pointer_add, Nat.mul_add, Nat.mul_one]
        rw [nextAddress] at nextState
        have successor : gpow start * g = gpow (start+1) := by rw [gpow_succ,mul_comm]
        rw [successor] at rest
        obtain ⟨outcome,tail,tailReads,tailWidth,tailCanonical,finalState⟩ :=
          ih (stop-(start+1)) (by omega) (start+1) rfl (by omega) _ out nextState rest
        have sizes : 4*chunk + 4*chunk*(stop-(start+1)) = 4*chunk*(stop-start) := by
          rw [show stop-start = 1+(stop-(start+1)) by omega, Nat.mul_add, Nat.mul_one]
        have pointer : (entries * ofK (gpow (4*chunk*start))) * ofK (gpow (4*chunk)) =
            entries * ofK (gpow (4*chunk*(start+1))) := by
          rw [← pointer_add, Nat.mul_add, Nat.mul_one]
        have whole : words read (.heapRun (entries * ofK (gpow (4*chunk*start))) (4*chunk*(stop-start))) =
            some (cells++tail) := by
          rw [← sizes, heap_append, reads, pointer, tailReads]
          rfl
        have cellAligned : cells.length % 17 = 0 := by
          rw [width, Nat.mul_mod, aligned, Nat.mul_zero, Nat.zero_mod]
        rw [← HashStream.unpadded_append cells tail cellAligned] at finalState
        refine ⟨outcome,cells++tail,whole,?_,?_,finalState⟩
        · rw [List.length_append,width,tailWidth,sizes]
        · intro x member
          rcases List.mem_append.mp member with left | right
          · exact canonical x left
          · exact tailCanonical x right
      · obtain ⟨after,cells,impossible,_⟩ :=
          round_state read _ line chunk chunkBound chainName entriesName chain entries (ofK (gpow start)) initial _
            freshSt freshNext stateBinding entryBinding (lookup_self ..) initialRead first
        cases impossible

end LeanVmSecurity.Recursion.GuestReader.ClaimListHash
