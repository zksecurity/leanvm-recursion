/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.HashStream
public import LeanVmSecurity.Recursion.Guest.ClaimListHash
public import LeanVmSecurity.Recursion.Guest.ZeroState
public import LeanVmSecurity.Recursion.Guest.ListSplitSource
public import LeanVmSecurity.Recursion.Guest.ClaimListEmpty
public import LeanVmSecurity.Recursion.Guest.ClaimListTail
public import LeanVmSecurity.Recursion.Guest.ClaimWords

/-! The original complete claim-list helper supplies its exact ordered digest and successful reader input. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ClaimListSource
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

/-- The original nonempty source arm, including both loops and residual dispatch. -/
def nonempty : List Stmt :=
  match (Pinned.function100.body[1]? : Option Stmt) with
  | some (.if_ _ _ _ _ _ no _) => no
  | _ => []

/-- The exact list-split ABI binds its bounded three-way decomposition before the actual continuation. -/
private theorem split_tail (read : K → Option E) (env : Env) (count : Nat)
    (bound : count < 2^64-1) (rest : List Stmt) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar (ofK (gpow count)), none⟩)
    (checked : Block Pinned.source read env (.letTuple 4047 ["bigs","groups","rest"] "list_split" [.var "n_g"] :: rest) out) :
    ∃ b q r, b < 65536 ∧ q < 8 ∧ r < 17 ∧ count=136*b+17*q+r ∧
      Block Pinned.source read
        (bind (bind (bind env "bigs" (.scalar (ofK (gpow b))) none)
          "groups" (.scalar (ofK (gpow q))) none) "rest" (.scalar (ofK (gpow r))) none) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | tuple invoked _ bindings =>
      obtain ⟨b,q,r,bb,qb,rb,reconstructed,returned⟩ :=
        ListSplitSource.invoke_count read env (.var "n_g") count bound _
          (fun value actual => variable_value _ _ _ _ _ value input actual) invoked
      cases returned
      cases bindings with
      | cons bindings =>
        cases bindings with
        | cons bindings =>
          cases bindings with
          | cons bindings =>
            cases bindings
            exact ⟨b,q,r,bb,qb,rb,reconstructed,tail⟩

/-- Dynamic source heap allocation exposes its actual scalar chain pointer. -/
private theorem heap_tail (read : K → Option E) (env : Env) (size : Expr) (rest : List Stmt) (out : Outcome)
    (checked : Block Pinned.source read env (.let_ 4048 "chain" (.heapBufDyn size) :: rest) out) :
    ∃ chain, Block Pinned.source read (bind env "chain" (.scalar chain) none) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases evaluated with
      | heapDyn _ => exact ⟨_,tail⟩
      | intOnly _ shape => obtain ⟨_,_,h|h|h⟩ := shape <;> cases h

/-- The original initializer's physical stores establish all lanes of the actual zero state. -/
private theorem zero_call (read : K → Option E) (env : Env) (chain : E) (out : Outcome)
    (binding : lookup env "chain" = some ⟨.scalar chain, none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env (.call 4049 "zero_state" [.var "chain"]) out) :
    out = .next env ∧ ClaimListHash.StateAt read chain (fun _ => 0) := by
  cases checked with
  | call invoked =>
    obtain ⟨_,actual,_⟩ := ZeroState.invoke_words read env (.var "chain") chain _
      (fun value checked => variable_value _ _ _ _ _ value binding checked) invoked
    refine ⟨rfl,?_⟩
    intro i
    have zero : stateToCells false (fun _ => 0) i = 0 := by
      simp only [stateToCells, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl
    rw [zero]
    simp only [readField,guard,(actual i).1,↓reduceIte]
    exact (actual i).2
  | intrinsic args actual =>
    cases args with
    | cons first rest =>
      cases variable_value _ _ _ _ _ _ binding first
      cases rest
      change False at actual
      exact actual.elim

/-- An actual dynamic full-block loop preserves the enclosing environment and supplies its ordered cells and final state. -/
theorem for_hash (read : K → Option E) (env : Env) (line chunk : Nat) (chunkBound : chunk ≤ 136)
    (aligned : chunk%17=0) (chainName entriesName limitName : String) (chain entries : E)
    (count : Nat) (bound : count < 2^64-1) (initial : KeccakState) (out : Outcome)
    (freshChain : "xq" ≠ chainName) (freshEntry : "xq" ≠ entriesName)
    (freshSt : "st" ≠ entriesName) (freshNext : "nxt" ≠ entriesName)
    (state : lookup env chainName = some ⟨.scalar chain,none⟩)
    (message : lookup env entriesName = some ⟨.scalar entries,none⟩)
    (limit : lookup env limitName = some ⟨.scalar (ofK (gpow count)),none⟩)
    (before : ClaimListHash.StateAt read chain initial)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.for_ line "xq" 0 (.runtime (.var limitName)) (ClaimListHash.round (line+1) chunk chainName entriesName)) out) :
    out = .next env ∧ ∃ cells, words read (.heapRun entries (4*chunk*count)) = some cells ∧
      cells.length = 4*chunk*count ∧ (∀ x ∈ cells, IsCanonical128 x) ∧
      ClaimListHash.StateAt read (chain * ofK (gpow (13*count))) (cellsToState false (sponge cells none initial)) := by
  cases checked with
  | forRuntime evaluated loop =>
    cases ofK_injective (Value.scalar.inj (variable_value _ _ _ _ _ _ limit evaluated))
    have initialRead : ClaimListHash.StateAt read (chain * ofK (gpow (13*0))) initial := by
      simpa only [Nat.mul_zero, show ofK (gpow 0)=(1:E) from rfl,mul_one] using before
    have actual := ClaimListHash.loop_state read env (line+1) chunk chunkBound aligned chainName entriesName chain entries
      freshChain freshEntry freshSt freshNext state message 0 count (Nat.zero_le _) bound initial out initialRead loop
    simpa only [Nat.mul_zero, Nat.sub_zero, show ofK (gpow 0)=(1:E) from rfl,mul_one] using actual

/-- A statement known to preserve its environment exposes its actual same-environment continuation. -/
private theorem unchanged_tail (read : K → Option E) (env : Env) (stmt : Stmt)
    (rest : List Stmt) (out : Outcome)
    (preserves : ∀ result, Translation.Dsl.Statement Pinned.source read env stmt result → result = .next env)
    (checked : Block Pinned.source read env (stmt :: rest) out) :
    Translation.Dsl.Statement Pinned.source read env stmt (.next env) ∧ Block Pinned.source read env rest out := by
  cases checked with
  | returned statement => cases preserves _ statement
  | next statement tail => cases preserves _ statement; exact ⟨statement, tail⟩

/-- Exact lexical bindings established by the source split and dynamic chain allocation. -/
def allocated (env : Env) (b q r : Nat) (chain : E) : Env :=
  bind (bind (bind (bind env "bigs" (.scalar (ofK (gpow b))) none)
    "groups" (.scalar (ofK (gpow q))) none) "rest" (.scalar (ofK (gpow r))) none)
    "chain" (.scalar chain) none

/-- The first three statements are the actual split, allocation and zero initialization. -/
private theorem nonempty_head : nonempty =
    .letTuple 4047 ["bigs","groups","rest"] "list_split" [.var "n_g"] ::
    .let_ 4048 "chain" (.heapBufDyn (.pow (.mul (.mul (.var "bigs") (.var "groups")) .gen) (.lit 13))) ::
    .call 4049 "zero_state" [.var "chain"] :: nonempty.drop 3 := by rfl

/-- Actual nonempty helper execution supplies the ordinary split, original scalar chain and zero-initialized continuation. -/
theorem prelude (read : K → Option E) (env : Env) (count : Nat) (bound : count < 2^64-1) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar (ofK (gpow count)),none⟩)
    (checked : Block Pinned.source read env nonempty out) :
    ∃ b q r chain, b < 65536 ∧ q < 8 ∧ r < 17 ∧ count=136*b+17*q+r ∧
      ClaimListHash.StateAt read chain (fun _ => 0) ∧
      Block Pinned.source read (allocated env b q r chain) (nonempty.drop 3) out := by
  rw [nonempty_head] at checked
  obtain ⟨b,q,r,bb,qb,rb,reconstructed,tail⟩ := split_tail read env count bound _ out input checked
  obtain ⟨chain,tail⟩ := heap_tail read _ _ _ out tail
  change Block Pinned.source read (allocated env b q r chain) _ out at tail
  have chainBinding : lookup (allocated env b q r chain) "chain" = some ⟨.scalar chain,none⟩ := lookup_self ..
  obtain ⟨step,tail⟩ := unchanged_tail read _ _ _ out
    (fun result actual => (zero_call read _ chain result chainBinding actual).1) tail
  exact ⟨b,q,r,chain,bb,qb,rb,reconstructed,(zero_call read _ chain _ chainBinding step).2,tail⟩

/-- An unrelated original lexical binding survives the split and chain allocation. -/
theorem allocated_lookup (env : Env) (b q r : Nat) (chain : E) (name : String)
    (bFresh : "bigs" ≠ name) (qFresh : "groups" ≠ name) (rFresh : "rest" ≠ name) (chainFresh : "chain" ≠ name) :
    lookup (allocated env b q r chain) name = lookup env name :=
  (lookup_other _ _ _ _ _ chainFresh).trans ((lookup_other _ _ _ _ _ rFresh).trans
    ((lookup_other _ _ _ _ _ qFresh).trans (lookup_other _ _ _ _ _ bFresh)))

/-- The actual split's big count remains available to its first loop. -/
theorem allocated_bigs (env : Env) (b q r : Nat) (chain : E) :
    lookup (allocated env b q r chain) "bigs" = some ⟨.scalar (ofK (gpow b)),none⟩ :=
  (lookup_other _ _ _ _ _ (by decide : "chain" ≠ "bigs")).trans
    ((lookup_other _ _ _ _ _ (by decide : "rest" ≠ "bigs")).trans
      ((lookup_other _ _ _ _ _ (by decide : "groups" ≠ "bigs")).trans (lookup_self ..)))

/-- The actual split's group count survives allocation. -/
theorem allocated_groups (env : Env) (b q r : Nat) (chain : E) :
    lookup (allocated env b q r chain) "groups" = some ⟨.scalar (ofK (gpow q)),none⟩ :=
  (lookup_other _ _ _ _ _ (by decide : "chain" ≠ "groups")).trans
    ((lookup_other _ _ _ _ _ (by decide : "rest" ≠ "groups")).trans (lookup_self ..))

/-- The actual bounded residual count survives allocation. -/
theorem allocated_rest (env : Env) (b q r : Nat) (chain : E) :
    lookup (allocated env b q r chain) "rest" = some ⟨.scalar (ofK (gpow r)),none⟩ :=
  (lookup_other _ _ _ _ _ (by decide : "chain" ≠ "rest")).trans (lookup_self ..)

/-- The actual allocated scalar chain is the pointer initialized by zero_state. -/
theorem allocated_chain (env : Env) (b q r : Nat) (chain : E) :
    lookup (allocated env b q r chain) "chain" = some ⟨.scalar chain,none⟩ := lookup_self ..

/-- A bounded literal keeps its exact natural interpretation. -/
private theorem integer_lit (env : Env) (n : Nat) (bound : n < 2 ^ 128) :
    integer Pinned.source env (.lit n) = some n := by
  simp only [integer, Translation.Dsl.bounded, bound, ↓reduceIte]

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

/-- Embedded counter powers retain their exact ordinary cell strides. -/
private theorem embedded_power (i stride : Nat) : (ofK (gpow i) : E)^stride = ofK (gpow (stride*i)) := by
  change (ofK (g^i))^stride = ofK (g^(stride*i))
  rw [Nat.mul_comm stride i,pow_mul]
  exact (map_pow (algebraMap K E) (gpow i) stride).symm

/-- A scalar source product assignment preserves its original pointer and counter power. -/
private theorem power_let (read : K → Option E) (env : Env) (line : Nat) (name left counter : String)
    (a : E) (i n : Nat) (exponent : Expr) (rest : List Stmt) (out : Outcome)
    (leftBinding : lookup env left = some ⟨.scalar a,none⟩)
    (counterBinding : lookup env counter = some ⟨.scalar (ofK (gpow i)),none⟩)
    (number : integer Pinned.source env exponent = some n)
    (checked : Block Pinned.source read env (.let_ line name (.mul (.var left) (.pow (.var counter) exponent)) :: rest) out) :
    Block Pinned.source read (bind env name (.scalar (a * ofK (gpow (n*i)))) none) rest out := by
  have metadata : bindingInteger Pinned.source env (.mul (.var left) (.pow (.var counter) exponent)) = none := by
    simp only [bindingInteger,integer,leftBinding,Option.bind_some]
    rfl
  apply let_tail read env line name _ _ rest out (by intro es equal; cases equal) metadata _ checked
  intro value actual
  have same := mul_value read env _ _ a ((ofK (gpow i))^n)
    (fun value checked => variable_value _ _ _ _ _ value leftBinding checked)
    (pow_value read env _ _ (ofK (gpow i)) n number
      (fun value checked => variable_value _ _ _ _ _ value counterBinding checked)) value actual
  simpa only [embedded_power] using same

/-- Two consecutive source pointer offsets compose in chronological order. -/
private theorem pointer_add (pointer : E) (a b : Nat) :
    pointer * ofK (gpow (a+b)) = pointer * ofK (gpow a) * ofK (gpow b) := by
  rw [show gpow (a+b) = gpow a * gpow b from pow_add g a b,ofK_mul,mul_assoc]

/-- The remaining original arm executes the big loop, two middle pointers, the group loop and residual dispatch. -/
private theorem nonempty_suffix : nonempty.drop 3 =
    .for_ 4050 "xq" 0 (.runtime (.var "bigs")) (ClaimListHash.round 4051 136 "chain" "entries_ptr") ::
    .let_ 4057 "mid" (.mul (.var "chain") (.pow (.var "bigs") (.lit 13))) ::
    .let_ 4058 "mid_entries" (.mul (.var "entries_ptr") (.pow (.var "bigs") (.mul (.lit 4) (.lit 136)))) ::
    .for_ 4059 "xq" 0 (.runtime (.var "groups")) (ClaimListHash.round 4060 17 "mid" "mid_entries") ::
    .let_ 4066 "last" (.mul (.var "mid") (.pow (.var "groups") (.lit 13))) :: ClaimListTail.tail := by rfl

/-- The two original middle-pointer assignments retain all enclosing source bindings. -/
private def middle (env : Env) (chain entries : E) (b : Nat) : Env :=
  bind (bind env "mid" (.scalar (chain * ofK (gpow (13*b)))) none)
    "mid_entries" (.scalar (entries * ofK (gpow (544*b)))) none

/-- A middle-pointer assignment leaves unrelated original bindings unchanged. -/
private theorem middle_lookup (env : Env) (chain entries : E) (b : Nat) (name : String)
    (first : "mid" ≠ name) (second : "mid_entries" ≠ name) :
    lookup (middle env chain entries b) name = lookup env name :=
  (lookup_other _ _ _ _ _ second).trans (lookup_other _ _ _ _ _ first)

/-- Original nonempty helper execution materializes every claim cell and stores the exact digest of their chronological concatenation. -/
theorem nonempty_hash (read : K → Option E) (env : Env) (entries : E) (count : Nat)
    (bound : count < 2^64-1) (dest : K) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar (ofK (gpow count)),none⟩)
    (pointer : lookup env "entries_ptr" = some ⟨.scalar entries,none⟩)
    (destination : lookup env "digest" = some ⟨.buffer dest 13,none⟩)
    (checked : Block Pinned.source read env nonempty out) :
    ∃ after cells, out = .next after ∧ words read (.heapRun entries (4*count)) = some cells ∧
      cells.length = 4*count ∧ (∀ x ∈ cells, IsCanonical128 x) ∧
      read (dest*gpow 0) = some (sponge cells (some (16*cells.length)) (fun _ => 0) 0) ∧
      read (dest*gpow 1) = some (sponge cells (some (16*cells.length)) (fun _ => 0) 1) := by
  obtain ⟨b,q,r,chain,bb,qb,rb,reconstructed,initial,tail⟩ := prelude read env count bound out input checked
  let baseEnv := allocated env b q r chain
  change Block Pinned.source read baseEnv _ out at tail
  have chainBinding : lookup baseEnv "chain" = some ⟨.scalar chain,none⟩ := allocated_chain ..
  have bBinding : lookup baseEnv "bigs" = some ⟨.scalar (ofK (gpow b)),none⟩ := allocated_bigs ..
  have qBinding : lookup baseEnv "groups" = some ⟨.scalar (ofK (gpow q)),none⟩ := allocated_groups ..
  have rBinding : lookup baseEnv "rest" = some ⟨.scalar (ofK (gpow r)),none⟩ := allocated_rest ..
  have entryBinding : lookup baseEnv "entries_ptr" = some ⟨.scalar entries,none⟩ :=
    (allocated_lookup env b q r chain _ (by decide) (by decide) (by decide) (by decide)).trans pointer
  have buffer : lookup baseEnv "digest" = some ⟨.buffer dest 13,none⟩ :=
    (allocated_lookup env b q r chain _ (by decide) (by decide) (by decide) (by decide)).trans destination
  rw [nonempty_suffix] at tail
  have bigProof := fun result actual => for_hash read baseEnv 4050 136 (by decide) (by decide)
    "chain" "entries_ptr" "bigs" chain entries b (by omega) (fun _ => 0) result
      (by decide) (by decide) (by decide) (by decide) chainBinding entryBinding bBinding initial actual
  obtain ⟨bigStep,tail⟩ := unchanged_tail read baseEnv _ _ out (fun result actual => (bigProof result actual).1) tail
  obtain ⟨_,big,bigReads,bigWidth,bigCanonical,bigState⟩ := bigProof _ bigStep
  have tail := power_let read baseEnv 4057 "mid" "chain" "bigs" chain b 13 (.lit 13) _ out
    chainBinding bBinding (integer_lit _ 13 (by decide)) tail
  let withMid := bind baseEnv "mid" (.scalar (chain * ofK (gpow (13*b)))) none
  change Block Pinned.source read withMid _ out at tail
  have entryMid : lookup withMid "entries_ptr" = some ⟨.scalar entries,none⟩ :=
    (lookup_other _ _ _ _ _ (by decide : "mid" ≠ "entries_ptr")).trans entryBinding
  have bMid : lookup withMid "bigs" = some ⟨.scalar (ofK (gpow b)),none⟩ :=
    (lookup_other _ _ _ _ _ (by decide : "mid" ≠ "bigs")).trans bBinding
  have upper : integer Pinned.source withMid (.mul (.lit 4) (.lit 136)) = some 544 := rfl
  have tail := power_let read withMid 4058 "mid_entries" "entries_ptr" "bigs" entries b 544 _ _ out entryMid bMid upper tail
  let midEnv := middle baseEnv chain entries b
  change Block Pinned.source read midEnv _ out at tail
  have midBinding : lookup midEnv "mid" = some ⟨.scalar (chain * ofK (gpow (13*b))),none⟩ :=
    (lookup_other _ "mid_entries" "mid" _ _ (by decide)).trans (lookup_self ..)
  have midEntries : lookup midEnv "mid_entries" = some ⟨.scalar (entries * ofK (gpow (544*b))),none⟩ := lookup_self ..
  have qMid : lookup midEnv "groups" = some ⟨.scalar (ofK (gpow q)),none⟩ :=
    (middle_lookup _ _ _ _ _ (by decide) (by decide)).trans qBinding
  have groupProof := fun result actual => for_hash read midEnv 4059 17 (by decide) (by decide)
    "mid" "mid_entries" "groups" (chain * ofK (gpow (13*b))) (entries * ofK (gpow (544*b))) q (by omega)
      (cellsToState false (sponge big none (fun _ => 0))) result (by decide) (by decide) (by decide) (by decide)
      midBinding midEntries qMid bigState actual
  obtain ⟨groupStep,tail⟩ := unchanged_tail read midEnv _ _ out (fun result actual => (groupProof result actual).1) tail
  obtain ⟨_,group,groupReads,groupWidth,groupCanonical,groupState⟩ := groupProof _ groupStep
  have tail := power_let read midEnv 4066 "last" "mid" "groups" (chain * ofK (gpow (13*b))) q 13 (.lit 13) _ out
    midBinding qMid (integer_lit _ 13 (by decide)) tail
  let finalEnv := bind midEnv "last" (.scalar (chain * ofK (gpow (13*b)) * ofK (gpow (13*q)))) none
  change Block Pinned.source read finalEnv ClaimListTail.tail out at tail
  have lastBinding : lookup finalEnv "last" = some ⟨.scalar (chain * ofK (gpow (13*b)) * ofK (gpow (13*q))),none⟩ := lookup_self ..
  have lastEntries : lookup finalEnv "mid_entries" = some ⟨.scalar (entries * ofK (gpow (544*b))),none⟩ :=
    (lookup_other _ "last" "mid_entries" _ _ (by decide)).trans midEntries
  have qLast : lookup finalEnv "groups" = some ⟨.scalar (ofK (gpow q)),none⟩ :=
    (lookup_other _ "last" "groups" _ _ (by decide)).trans qMid
  have rLast : lookup finalEnv "rest" = some ⟨.scalar (ofK (gpow r)),none⟩ :=
    (lookup_other _ "last" "rest" _ _ (by decide)).trans
      ((middle_lookup _ _ _ _ _ (by decide) (by decide)).trans rBinding)
  have lastBuffer : lookup finalEnv "digest" = some ⟨.buffer dest 13,none⟩ :=
    (lookup_other _ "last" "digest" _ _ (by decide)).trans
      ((middle_lookup _ _ _ _ _ (by decide) (by decide)).trans buffer)
  obtain ⟨suffix,previous,suffixReads,suffixWidth,suffixCanonical,previousRead,_,_,outcome,read0,read1⟩ :=
    ClaimListTail.tail_hash read finalEnv _ _ _ r rb dest out lastBinding lastEntries qLast rLast lastBuffer tail
  let front := big++group
  have bigAligned : big.length%17=0 := by omega
  have frontAligned : front.length%17=0 := by simp only [front,List.length_append]; omega
  have frontState : ClaimListHash.StateAt read
      (chain * ofK (gpow (13*b)) * ofK (gpow (13*q)))
      (cellsToState false (sponge front none (fun _ => 0))) := by
    rw [HashStream.unpadded_append big group bigAligned]
    exact groupState
  have prior := ClaimListHash.state_words read _ _ frontState
  cases Option.some.inj (previousRead.symm.trans prior)
  rw [ClaimListHash.state_initial] at read0 read1
  have suffixAddress : (entries * ofK (gpow (544*b))) * (ofK (gpow q))^68 =
      entries * ofK (gpow (544*b+68*q)) := by rw [embedded_power,←pointer_add]
  rw [suffixAddress] at suffixReads
  have frontReads : words read (.heapRun entries (544*b+68*q)) = some front := by
    rw [ClaimListHash.heap_append,bigReads,groupReads]
    rfl
  have total : 4*count = 544*b+68*q+4*r := by omega
  have whole : words read (.heapRun entries (4*count)) = some (front++suffix) := by
    rw [total,ClaimListHash.heap_append,frontReads,suffixReads]
    rfl
  have composed := HashStream.sponge_append front suffix frontAligned (fun _ => 0)
  rw [←composed] at read0 read1
  refine ⟨_,front++suffix,outcome,whole,?_,?_,read0,read1⟩
  · simp only [List.length_append,front,bigWidth,groupWidth,suffixWidth]
    omega
  · intro x member
    simp only [front,List.mem_append] at member
    rcases member with (left|middle) | right
    · exact bigCanonical x left
    · exact groupCanonical x middle
    · exact suffixCanonical x right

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

/-- Literal evaluation fixes its actual scalar value. -/
private theorem literal_value (read : K → Option E) (env : Env) (n : Nat) (value : Value)
    (checked : Eval Pinned.source read env (.lit n) value) : value = .scalar (literal n) := by
  cases checked with
  | lit _ => rfl
  | intOnly _ shape => obtain ⟨_,_,h|h|h⟩ := shape <;> cases h

/-- A nonzero bounded count selects the original nonempty source arm through its actual field comparison. -/
private theorem selected_nonempty (read : K → Option E) (env : Env) (count : Nat)
    (bound : count < 2^64-1) (nonzero : count ≠ 0) (yes : List Stmt) (x y : E) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar (ofK (gpow count)),none⟩)
    (left : Eval Pinned.source read env (.var "n_g") (.scalar x))
    (right : Eval Pinned.source read env (.lit 1) (.scalar y))
    (selected : Block Pinned.source read env (if decide (x=y) == true then yes else nonempty) out) :
    Block Pinned.source read env nonempty out := by
  cases Value.scalar.inj (variable_value _ _ _ _ _ _ input left)
  cases Value.scalar.inj (literal_value read env 1 _ right)
  have different : ofK (gpow count) ≠ (1:E) := by
    intro same
    have exactPower : gpow count = gpow 0 := ofK_injective same
    exact nonzero (gpow_injOn bound (by decide : 0 < 2^64-1) exactPower)
  change Block Pinned.source read env (if decide (ofK (gpow count) = (1:E)) == true then yes else nonempty) out at selected
  rw [show decide (ofK (gpow count) = (1:E)) = false from decide_eq_false_iff_not.mpr different] at selected
  exact selected

/-- The actual original nonempty branch stores the complete chronological digest and preserves the outer environment. -/
private theorem branch_hash (read : K → Option E) (env : Env) (entries : E) (count : Nat)
    (bound : count < 2^64-1) (nonzero : count ≠ 0) (dest : K) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar (ofK (gpow count)),none⟩)
    (pointer : lookup env "entries_ptr" = some ⟨.scalar entries,none⟩)
    (destination : lookup env "digest" = some ⟨.buffer dest 13,none⟩)
    (checked : Translation.Dsl.Statement Pinned.source read env
      (.if_ 4044 true (.var "n_g") (.lit 1)
        [.call 4045 "keccak" [.listLit [.lit 0,.lit 0],.listLit [.lit 0,.lit 0],
          .var "digest",.call "__kw_len" [.lit 0]]] nonempty false) out) :
    out = .next env ∧ ∃ cells, words read (.heapRun entries (4*count)) = some cells ∧
      cells.length = 4*count ∧ (∀ x ∈ cells, IsCanonical128 x) ∧
      read (dest*gpow 0) = some (sponge cells (some (16*cells.length)) (fun _ => 0) 0) ∧
      read (dest*gpow 1) = some (sponge cells (some (16*cells.length)) (fun _ => 0) 1) := by
  cases checked with
  | ifConst left _ _ =>
    have absent : integer Pinned.source env (.var "n_g") = none := by
      simp only [integer,input,Option.bind_some]
    rw [absent] at left
    cases left
  | ifRuntime _ left right selected =>
    have actual := selected_nonempty read env count bound nonzero _ _ _ _ input left right selected
    obtain ⟨_,cells,_,reads,width,canonical,read0,read1⟩ :=
      nonempty_hash read env entries count bound dest _ input pointer destination actual
    exact ⟨rfl,cells,reads,width,canonical,read0,read1⟩
  | ifReturn _ left right selected =>
    have actual := selected_nonempty read env count bound nonzero _ _ _ _ input left right selected
    obtain ⟨_,_,impossible,_⟩ := nonempty_hash read env entries count bound dest _ input pointer destination actual
    cases impossible

/-- Actual complete helper execution returns the padded digest of all and only its ordered canonical claim cells. -/
theorem body_hash (read : K → Option E) (env : Env) (entries : E) (count : Nat)
    (bound : count < 2^64-1) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar (ofK (gpow count)),none⟩)
    (pointer : lookup env "entries_ptr" = some ⟨.scalar entries,none⟩)
    (checked : Block Pinned.source read env Pinned.function100.body out) :
    ∃ cells, words read (.heapRun entries (4*count)) = some cells ∧
      cells.length = 4*count ∧ (∀ x ∈ cells, IsCanonical128 x) ∧
      out = .returned [.scalar (sponge cells (some (16*cells.length)) (fun _ => 0) 0),
        .scalar (sponge cells (some (16*cells.length)) (fun _ => 0) 1)] := by
  by_cases zero : count=0
  · subst count
    obtain ⟨_,_,outcome⟩ := ClaimListEmpty.body_hash read env out (by exact input) checked
    rw [←ClaimListEmpty.empty_digest] at outcome
    refine ⟨[],rfl,rfl,?_,outcome⟩
    intro x member
    cases member
  · obtain ⟨dest,tail⟩ := stack_let_tail read env 4043 "digest" 13 _ out checked
    let current := bind env "digest" (.buffer dest 13) none
    change Block Pinned.source read current _ out at tail
    have buffer : lookup current "digest" = some ⟨.buffer dest 13,none⟩ := lookup_self ..
    have countBinding : lookup current "n_g" = some ⟨.scalar (ofK (gpow count)),none⟩ :=
      (lookup_other _ "digest" "n_g" _ _ (by decide)).trans input
    have entryBinding : lookup current "entries_ptr" = some ⟨.scalar entries,none⟩ :=
      (lookup_other _ "digest" "entries_ptr" _ _ (by decide)).trans pointer
    obtain ⟨step,tail⟩ := unchanged_tail read current _ _ out
      (fun result actual => (branch_hash read current entries count bound zero dest result countBinding entryBinding buffer actual).1) tail
    obtain ⟨_,cells,reads,width,canonical,read0,read1⟩ :=
      branch_hash read current entries count bound zero dest _ countBinding entryBinding buffer step
    exact ⟨cells,reads,width,canonical,ClaimListTail.return_values read current dest _ _ out buffer read0 read1 tail⟩

/-- Actual complete helper execution supplies successful ordered claim decoding and returns that exact claim-list digest. -/
theorem body_claims {κ : Nat} (image : MemImage κ) (small : κ < 64) (env : Env) (entries : E)
    (count : Nat) (bound : count < 2^64-1) (out : Outcome)
    (input : lookup env "n_g" = some ⟨.scalar (ofK (gpow count)),none⟩)
    (pointer : lookup env "entries_ptr" = some ⟨.scalar entries,none⟩)
    (checked : Block Pinned.source image.read env Pinned.function100.body out) :
    ∃ claims, readClaims (Memory.mk (imageBytes image) κ) entries 0 count = .ok claims ∧
      claims.length = count ∧ out = .returned ((Commit.digestScalars (claimListDigest claims)).map Value.scalar) := by
  obtain ⟨cells,reads,_,canonical,outcome⟩ := body_hash image.read env entries count bound out input pointer checked
  have shifted : words image.read (.heapRun (entries * ofK (gpow (4*0))) (4*count)) = some cells := by
    simpa only [Nat.mul_zero,show ofK (gpow 0)=(1:E) from rfl,mul_one] using reads
  obtain ⟨claims,decoded,width,digest⟩ := ClaimWords.source_digest image small entries 0 count cells shifted canonical
  refine ⟨claims,decoded,width,?_⟩
  rw [←digest]
  exact outcome

/-- A scalar ABI transfer retains its exact field value. -/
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

/-- Transferring a two-cell digest retains its exact scalar list without evaluating its hash. -/
private theorem transfer_digest (read : K → Option E) (digest : Commit.Digest) (result : List Value)
    (width : result.length=2)
    (checked : List.Forall₂ (fun shape values => Transfer read shape values.1 values.2)
      [.scalar,.scalar] (((Commit.digestScalars digest).map Value.scalar).zip result)) :
    result = (Commit.digestScalars digest).map Value.scalar :=
  transfer_results read _ _ result width checked

/-- The actual original invocation supplies successful ordered claim decoding and returns precisely its decoded claim-list digest. -/
theorem invoke_claims {κ : Nat} (image : MemImage κ) (small : κ < 64) (caller : Env)
    (entriesExpr countExpr : Expr) (entries : E) (count : Nat) (bound : count < 2^64-1) (result : List Value)
    (entryValue : ∀ value, Eval Pinned.source image.read caller entriesExpr value → value = .scalar entries)
    (countValue : ∀ value, Eval Pinned.source image.read caller countExpr value → value = .scalar (ofK (gpow count)))
    (checked : Invoke Pinned.source image.read caller "claim_list_digest" [entriesExpr,countExpr] result) :
    ∃ claims, readClaims (Memory.mk (imageBytes image) κ) entries 0 count = .ok claims ∧
      claims.length = count ∧ result = (Commit.digestScalars (claimListDigest claims)).map Value.scalar := by
  have expected : Pinned.source.function "claim_list_digest" = some Pinned.function100 := rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found params specialized source transfers _ resultWidth =>
    cases Option.some.inj (found.symm.trans expected)
    change some Pinned.function100.body = some _ at specialized
    rw [← Option.some.inj specialized] at source
    cases params with
    | runtime evaluated transfer rest =>
      rw [entryValue _ evaluated] at transfer
      cases transfer_scalar image.read entries _ transfer
      cases rest with
      | runtime evaluated transfer rest =>
        rw [countValue _ evaluated] at transfer
        cases transfer_scalar image.read (ofK (gpow count)) _ transfer
        cases rest
        obtain ⟨claims,decoded,width,outcome⟩ := body_claims image small _ entries count bound _
          ((lookup_other _ "entries_ptr" "n_g" _ _ (by decide)).trans (lookup_self ..)) (lookup_self ..) source
        rw [Outcome.returned.inj outcome] at transfers
        exact ⟨claims,decoded,width,transfer_digest image.read _ result resultWidth transfers⟩

end LeanVmSecurity.Recursion.GuestReader.ClaimListSource
