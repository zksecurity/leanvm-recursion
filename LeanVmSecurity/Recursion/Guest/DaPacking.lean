/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.FsPacking
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expansion

/-! The original DA verifier returns the two physical cells constrained by its challenge-packing call. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.DaPacking
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A distinct lexical binding preserves the challenge buffer. -/
private theorem lookup_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- The latest binding fixes its actual value and metadata. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value,n⟩ := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- Tuple assignment preserves every name outside its result list. -/
private theorem bindings_keep (read : K → Option E) (key : String) (env final : Env)
    (names : List String) (values : List Value) (source : Bindings Pinned.source read env names values final)
    (absent : key ∉ names) : lookup final key = lookup env key := by
  induction names generalizing env values with
  | nil => cases source; rfl
  | cons name names ih =>
    cases source with
    | cons rest =>
      rw [ih _ _ rest (fun member => absent (List.mem_cons_of_mem _ member))]
      apply lookup_other
      intro same
      exact absent (by rw [same]; exact List.mem_cons_self ..)

/-- An empty block falls through with its original challenge binding. -/
private theorem nil_safe (read : K → Option E) (env : Env) (out : Outcome)
    (source : Block Pinned.source read env [] out) :
    ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells" := by
  cases source
  exact ⟨env,rfl,rfl⟩

/-- Two safe blocks compose without an early return or challenge-buffer rebinding. -/
private theorem cons_safe (read : K → Option E) (stmt : Stmt) (rest : List Stmt)
    (head : ∀ env out, Dsl.Statement Pinned.source read env stmt out →
      ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells")
    (tail : ∀ env out, Block Pinned.source read env rest out →
      ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells")
    (env : Env) (out : Outcome) (source : Block Pinned.source read env (stmt::rest) out) :
    ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells" := by
  cases source with
  | returned step => obtain ⟨_,same,_⟩ := head _ _ step; cases same
  | next step rest =>
    obtain ⟨middle,same,first⟩ := head _ _ step
    cases same
    obtain ⟨final,same,last⟩ := tail _ _ rest
    exact ⟨final,same,last.trans first⟩

/-- A differently named let cannot return and preserves the challenge buffer. -/
private theorem let_safe (read : K → Option E) (line : Nat) (name : String) (expr : Expr)
    (different : name ≠ "z_cells") (env : Env) (out : Outcome)
    (source : Dsl.Statement Pinned.source read env (.let_ line name expr) out) :
    ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells" := by
  cases source <;> exact ⟨_,rfl,lookup_other _ _ _ _ _ different⟩

/-- A tuple call cannot return from its caller and preserves unrelated names. -/
private theorem tuple_safe (read : K → Option E) (line : Nat) (names : List String)
    (name : String) (args : List Expr) (absent : "z_cells" ∉ names) (env : Env) (out : Outcome)
    (source : Dsl.Statement Pinned.source read env (.letTuple line names name args) out) :
    ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells" := by
  cases source with
  | tuple _ _ bindings => exact ⟨_,rfl,bindings_keep read "z_cells" _ _ _ _ bindings absent⟩

/-- A loop whose actual body never returns restores its enclosing environment. -/
private theorem loop_next (read : K → Option E) (env : Env) (name : String) (body : List Stmt)
    (current stop : K) (out : Outcome) (source : Loop Pinned.source read env name body current stop out) :
    (∀ env values, Block Pinned.source read env body (.returned values) → False) → out=.next env := by
  apply Loop.rec
    (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ => True) (motive_6 := fun _ _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ => True) (motive_8 := fun _ _ _ _ => True)
    (motive_9 := fun _ _ _ _ _ => True) (motive_10 := fun _ _ _ _ => True)
    (motive_11 := fun _ _ _ _ _ => True) (motive_13 := fun _ _ _ _ _ _ _ => True)
    (motive_12 := fun env _ body _ _ out _ =>
      (∀ env values, Block Pinned.source read env body (.returned values) → False) → out=.next env)
    (t := source)
  all_goals intros
  all_goals try trivial
  all_goals try (apply_assumption; assumption)
  rename_i noReturn
  exact (noReturn _ _ (by assumption)).elim

/-- Each complete runtime loop restores the challenge binding when its body cannot return. -/
private theorem for_safe (read : K → Option E) (line lo : Nat) (name : String) (hi : Bound) (body : List Stmt)
    (safe : ∀ env out, Block Pinned.source read env body out →
      ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells")
    (env : Env) (out : Outcome)
    (source : Dsl.Statement Pinned.source read env (.for_ line name lo hi body) out) :
    ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells" := by
  have noReturn : ∀ env values, Block Pinned.source read env body (.returned values) → False := by
    intro current values source
    obtain ⟨_,same,_⟩ := safe _ _ source
    cases same
  cases source with
  | forConst loop | forRuntime _ loop => exact ⟨env,loop_next read env name body _ _ out loop noReturn,rfl⟩

/-- The final match only binds its two root values. -/
private theorem match_safe (read : K → Option E) (line : Nat) (value : Expr) (arms : List Expr)
    (env : Env) (out : Outcome)
    (source : Dsl.Statement Pinned.source read env (.match_ line [.var "r0",.var "r1"] value arms) out) :
    ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells" := by
  cases source with
  | match_ _ _ _ targets =>
    cases targets with
    | name rest =>
      cases rest with
      | name rest =>
        cases rest
        exact ⟨_,rfl,(lookup_other _ "r1" "z_cells" _ _ (by decide)).trans
          (lookup_other _ "r0" "z_cells" _ _ (by decide))⟩

/-- Statements after challenge packing and before the original return. -/
def suffix : List Stmt := (Pinned.function109.body.drop 8).take 9

/-- The exact DA suffix falls through while retaining its original challenge allocation. -/
private theorem suffix_safe (read : K → Option E) :
    ∀ env out, Block Pinned.source read env suffix out →
      ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells" := by
  dsimp only [suffix, Pinned.function109, Array.toList, List.take, List.drop]
  repeat' first
    | apply cons_safe
    | exact nil_safe read
    | (apply let_safe; decide)
    | (apply tuple_safe; decide)
    | apply for_safe
    | exact match_safe read _ _ _
    | (intro env out source; cases source; all_goals exact ⟨_,rfl,rfl⟩)

/-- The original DA verifier's statements before scalar challenge advice. -/
private def before : List Stmt := Pinned.function109.body.take 5

/-- Every statement before challenge advice falls through. -/
private theorem prefix_safe (read : K → Option E) :
    ∀ env out, Block Pinned.source read env before out →
      ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells" := by
  dsimp only [before, Pinned.function109, Array.toList, List.take]
  repeat' first
    | apply cons_safe
    | exact nil_safe read
    | (apply let_safe; decide)
    | (apply tuple_safe; decide)
    | (intro env out source; cases source; all_goals exact ⟨_,rfl,rfl⟩)

/-- The actual function body has its original challenge setup, preserved suffix and final return. -/
private theorem body_eq : Pinned.function109.body = before ++
    [.letHintWitness 4249 "z" "da_challenge",.let_ 4250 "z_cells" (.stackBuf 2),
     .call 4251 "fs_pack" [.var "z_cells",.lit 0,.var "z",.lit 0]] ++
    suffix ++ [.return_ 4278 [.var "r0",.var "r1",.index (.var "z_cells") (.lit 0),
      .index (.var "z_cells") (.lit 1)]] := by rfl

/-- A safe prefix reaches its actual continuation without returning early. -/
private theorem split_safe (read : K → Option E) (env : Env) (first rest : List Stmt) (out : Outcome)
    (safe : ∀ env out, Block Pinned.source read env first out →
      ∃ final, out=.next final ∧ lookup final "z_cells"=lookup env "z_cells")
    (checked : Block Pinned.source read env (first++rest) out) :
    ∃ middle, Block Pinned.source read env first (.next middle) ∧
      lookup middle "z_cells"=lookup env "z_cells" ∧ Block Pinned.source read middle rest out := by
  rcases Block.append_cases first rest out checked with ⟨middle,front,back⟩ | ⟨values,_,front⟩
  · obtain ⟨final,same,kept⟩ := safe _ _ front
    cases same
    exact ⟨middle,front,kept,back⟩
  · obtain ⟨_,same,_⟩ := safe _ _ front
    cases same

/-- The challenge buffer allocation fixes its actual physical base. -/
private theorem stack_tail (read : K → Option E) (env : Env) (rest : List Stmt) (out : Outcome)
    (checked : Block Pinned.source read env (.let_ 4250 "z_cells" (.stackBuf 2)::rest) out) :
    ∃ base, Block Pinned.source read (bind env "z_cells" (.buffer base 2) none) rest out := by
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | let_ _ evaluated =>
      cases evaluated with
      | stack => exact ⟨_,tail⟩
      | intOnly _ shape => obtain ⟨_,_,h|h|h⟩ := shape <;> cases h

/-- The original packing statement supplies both physical challenge cells. -/
private theorem pack_call (read : K → Option E) (env : Env) (base : K) (word : E) (out : Outcome)
    (buffer : lookup env "z_cells"=some ⟨.buffer base 2,none⟩)
    (input : lookup env "z"=some ⟨.scalar word,none⟩)
    (checked : Dsl.Statement Pinned.source read env
      (.call 4251 "fs_pack" [.var "z_cells",.lit 0,.var "z",.lit 0]) out) :
    out=.next env ∧ ∃ high, IsInK high ∧ read (base*gpow 0)=some (FsPacking.low word high) ∧
      read (base*gpow 1)=some high := by
  cases checked with
  | call invoked =>
    obtain ⟨high,inside,_,first,second⟩ := FsPacking.invoke_stores read env (.var "z_cells") (.var "z")
      base 2 word _ (fun value evaluated => variable_value _ _ _ _ _ _ buffer evaluated)
      (fun value evaluated => variable_value _ _ _ _ _ _ input evaluated) invoked
    exact ⟨rfl,high,inside,first,second⟩
  | intrinsic _ relation => cases relation

/-- Reading the original returned stack index supplies its exact physical value. -/
private theorem index_value (read : K → Option E) (env : Env) (base : K) (i : Nat)
    (small : i<2^128) (expected : E) (actual : Value)
    (buffer : lookup env "z_cells"=some ⟨.buffer base 2,none⟩)
    (accessed : read (base*gpow i)=some expected)
    (checked : Eval Pinned.source read env (.index (.var "z_cells") (.lit i)) actual) :
    actual=.scalar expected := by
  cases checked with
  | stackIndex selected number _ found =>
    obtain ⟨rfl,rfl⟩ := Value.buffer.inj (variable_value _ _ _ _ _ _ buffer selected)
    have literal : integer Pinned.source env (.lit i)=some i := by
      simp only [integer,Dsl.bounded,small,↓reduceIte]
    cases Option.some.inj (number.symm.trans literal)
    cases Option.some.inj (found.symm.trans accessed)
    rfl
  | arrayIndex selected _ _ | heapIndex selected _ _ _ =>
    cases variable_value _ _ _ _ _ _ buffer selected
  | intOnly _ shape => obtain ⟨_,_,h|h|h⟩ := shape <;> cases h

/-- Complete original DA execution returns the exact two cells constrained by its actual packing call. -/
theorem body_packed (read : K → Option E) (env : Env) (out : Outcome)
    (checked : Block Pinned.source read env Pinned.function109.body out) :
    ∃ (word high : E) (first second : Value), IsInK high ∧
      out=.returned [first,second,.scalar (FsPacking.low word high),.scalar high] := by
  rw [body_eq,List.append_assoc,List.append_assoc] at checked
  obtain ⟨advised,_,_,checked⟩ := split_safe read env before _ out (prefix_safe read) checked
  cases checked with
  | returned statement => cases statement
  | next statement tail =>
    cases statement with
    | letHint =>
      rename_i word
      obtain ⟨base,tail⟩ := stack_tail read _ _ out tail
      let current := bind (bind advised "z" (.scalar word) none) "z_cells" (.buffer base 2) none
      change Block Pinned.source read current _ out at tail
      have buffer : lookup current "z_cells"=some ⟨.buffer base 2,none⟩ := lookup_self ..
      have input : lookup current "z"=some ⟨.scalar word,none⟩ :=
        (lookup_other _ "z_cells" "z" _ _ (by decide)).trans (lookup_self ..)
      cases tail with
      | returned statement => obtain ⟨same,_⟩ := pack_call read current base word _ buffer input statement; cases same
      | next statement tail =>
        obtain ⟨same,high,inside,read0,read1⟩ := pack_call read current base word _ buffer input statement
        cases same
        obtain ⟨final,_,kept,tail⟩ := split_safe read current suffix _ out (suffix_safe read) tail
        have finalBuffer := kept.trans buffer
        cases tail with
        | next statement _ => cases statement
        | returned statement =>
          cases statement with
          | return_ args =>
            cases args with
            | cons _ rest =>
              cases rest with
              | cons _ rest =>
                cases rest with
                | cons evaluated rest =>
                  cases index_value read final base 0 (by decide) _ _ finalBuffer read0 evaluated
                  cases rest with
                  | cons evaluated rest =>
                    cases index_value read final base 1 (by decide) _ _ finalBuffer read1 evaluated
                    cases rest
                    exact ⟨word,high,_,_,inside,rfl⟩

/-- A scalar return transfer preserves its actual field value on both sides. -/
private theorem transfer_pair (read : K → Option E) (actual formal : Value)
    (checked : Transfer read .scalar actual formal) :
    ∃ word, actual=.scalar word ∧ formal=.scalar word := by
  cases actual <;> cases formal <;> try cases checked
  exact ⟨_,rfl,rfl⟩

/-- The four-scalar return ABI preserves the packed physical challenge cells. -/
private theorem transfer_packed (read : K → Option E) (word high : E) (first second : Value)
    (result : List Value) (width : result.length=4)
    (checked : List.Forall₂ (fun shape values => Transfer read shape values.1 values.2)
      [.scalar,.scalar,.scalar,.scalar]
      ([first,second,.scalar (FsPacking.low word high),.scalar high].zip result)) :
    ∃ root0 root1, result=[.scalar root0,.scalar root1,.scalar (FsPacking.low word high),.scalar high] := by
  rcases result with _ | ⟨a,result⟩
  · cases width
  rcases result with _ | ⟨b,result⟩
  · cases width
  rcases result with _ | ⟨c,result⟩
  · cases width
  rcases result with _ | ⟨d,result⟩
  · cases width
  have empty : result=[] := by
    cases result with
    | nil => rfl
    | cons _ _ => simp only [List.length_cons] at width; omega
  subst result
  cases checked with
  | cons first tail =>
    cases tail with
    | cons second tail =>
      cases tail with
      | cons low tail =>
        cases tail with
        | cons high _ =>
          obtain ⟨root0,_,rfl⟩ := transfer_pair read _ _ first
          obtain ⟨root1,_,rfl⟩ := transfer_pair read _ _ second
          obtain ⟨lo,same,rfl⟩ := transfer_pair read _ _ low
          cases Value.scalar.inj same
          obtain ⟨hi,same,rfl⟩ := transfer_pair read _ _ high
          cases Value.scalar.inj same
          exact ⟨root0,root1,rfl⟩

/-- Actual DA invocation returns its two root scalars and both challenge cells, without trusting limb advice. -/
theorem invoke_packed (read : K → Option E) (caller : Env) (squaresExpr : Expr) (result : List Value)
    (checked : Invoke Pinned.source read caller "da_verify" [squaresExpr] result) :
    ∃ word high root0 root1, IsInK high ∧
      result=[.scalar root0,.scalar root1,.scalar (FsPacking.low word high),.scalar high] := by
  have expected : Pinned.source.function "da_verify"=some Pinned.function109 := rfl
  cases checked with
  | fallthrough found returns _ _ _ =>
    cases Option.some.inj (found.symm.trans expected)
    cases returns
  | body found _ specialized source transfers _ width =>
    cases Option.some.inj (found.symm.trans expected)
    change some Pinned.function109.body=some _ at specialized
    rw [←Option.some.inj specialized] at source
    obtain ⟨word,high,first,second,inside,outcome⟩ := body_packed read _ _ source
    rw [Outcome.returned.inj outcome] at transfers
    obtain ⟨root0,root1,result⟩ := transfer_packed read word high first second result width transfers
    exact ⟨word,high,root0,root1,inside,result⟩

end LeanVmSecurity.Recursion.GuestReader.DaPacking
