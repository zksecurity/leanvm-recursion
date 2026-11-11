/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.StatementHelper
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramValidation

/-! Main's final statement hash consumes the two seed cells of its checked physical allocation. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MainStatement
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open LeanVmSecurity.Recursion.Translation.Dsl

/-- An unrelated local binding preserves the exact queried binding. -/
private theorem bind_other (env : Env) (name key : String) (value : Value) (n : Option Nat)
    (different : name ≠ key) : lookup (bind env name value n) key = lookup env key := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_eq_false_iff_ne.mpr different]

/-- A complete fallthrough block factors at any syntactic boundary. -/
private theorem split (read : K → Option E) (env final : Env) (first rest : List Stmt)
    (source : Block Pinned.source read env (first ++ rest) (.next final)) :
    ∃ middle, Block Pinned.source read env first (.next middle) ∧
      Block Pinned.source read middle rest (.next final) := by
  induction first generalizing env with
  | nil => exact ⟨env, .nil, source⟩
  | cons stmt first ih =>
    cases source with
    | next step tail =>
      obtain ⟨middle, front, back⟩ := ih _ tail
      exact ⟨middle, .next step front, back⟩

/-- Successful runtime loops restore their original lexical environment. -/
private theorem loop_env (read : K → Option E) (env : Env) (name : String) (body : List Stmt)
    (current stop : K) (out : Outcome) (source : Loop Pinned.source read env name body current stop out) :
    ∀ final, out = .next final → final = env := by
  apply Loop.rec
    (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ _ => True) (motive_6 := fun _ _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ => True) (motive_8 := fun _ _ _ _ => True)
    (motive_9 := fun _ _ _ _ _ => True) (motive_10 := fun _ _ _ _ => True)
    (motive_11 := fun _ _ _ _ _ => True) (motive_13 := fun _ _ _ _ _ _ _ => True)
    (motive_12 := fun env _ _ _ _ out _ => ∀ final, out = .next final → final = env)
    (t := source)
  all_goals intros
  all_goals try trivial
  all_goals try (apply_assumption; assumption)
  rename_i final same
  cases same
  rfl

/-- Tuple assignment preserves any name outside its result list. -/
private theorem bindings_keep (read : K → Option E) (key : String) (env final : Env)
    (names : List String) (values : List Value) (source : Bindings Pinned.source read env names values final)
    (absent : key ∉ names) : lookup final key = lookup env key := by
  induction names generalizing env values with
  | nil => cases source; rfl
  | cons name names ih =>
    cases source with
    | cons rest =>
      rw [ih _ _ rest (fun member => absent (List.mem_cons_of_mem _ member))]
      apply bind_other
      intro same
      exact absent (by rw [same]; exact List.mem_cons_self ..)

/-- A scalar or buffer let preserves every differently named binding. -/
private theorem let_keep (read : K → Option E) (key name : String) (line : Nat) (expr : Expr)
    (different : name ≠ key) (env final : Env)
    (source : Dsl.Statement Pinned.source read env (.let_ line name expr) (.next final)) :
    lookup final key = lookup env key := by
  cases source <;> exact bind_other _ _ _ _ _ different

/-- A tuple call preserves names outside its actual result tuple. -/
private theorem tuple_keep (read : K → Option E) (key : String) (line : Nat)
    (names : List String) (name : String) (args : List Expr) (absent : key ∉ names) (env final : Env)
    (source : Dsl.Statement Pinned.source read env (.letTuple line names name args) (.next final)) :
    lookup final key = lookup env key := by
  cases source with
  | tuple _ _ bindings => exact bindings_keep read key env final names _ bindings absent

/-- Runtime iteration does not export its iteration-local bindings. -/
private theorem for_keep (read : K → Option E) (key : String) (line lo : Nat) (name : String)
    (hi : Bound) (body : List Stmt) (env final : Env)
    (source : Dsl.Statement Pinned.source read env (.for_ line name lo hi body) (.next final)) :
    lookup final key = lookup env key := by
  cases source with
  | forConst loop | forRuntime _ loop => rw [loop_env read env name body _ _ _ loop final rfl]

/-- Static unrolling preserves a binding preserved by every actual substituted iteration. -/
private theorem unroll_keep (read : K → Option E) (key name : String) (body : List Stmt)
    (iterations : ∀ i env final, Block Pinned.source read env (substituteBlock name (.lit i) body) (.next final) →
      lookup final key = lookup env key) (lo hi : Nat) (env final : Env)
    (source : Unroll Pinned.source read env name body lo hi (.next final)) :
    lookup final key = lookup env key := by
  generalize gap : hi - lo = count
  induction count using Nat.strong_induction_on generalizing lo env with
  | h count ih =>
    cases source with
    | done => rfl
    | step bound first rest =>
      exact (ih (hi - (lo + 1)) (by omega) (lo + 1) _ rest rfl).trans (iterations lo _ _ first)

/-- Both selected static branches preserve a binding when each complete arm does. -/
private theorem if_keep (read : K → Option E) (key : String) (line : Nat) (eq force : Bool)
    (a b : Expr) (yes no : List Stmt)
    (left : ∀ env final, Block Pinned.source read env yes (.next final) → lookup final key = lookup env key)
    (right : ∀ env final, Block Pinned.source read env no (.next final) → lookup final key = lookup env key)
    (env final : Env)
    (source : Dsl.Statement Pinned.source read env (.if_ line eq a b yes no force) (.next final)) :
    lookup final key = lookup env key := by
  cases source with
  | ifConst _ _ arm | ifFieldConst _ _ _ arm =>
    split at arm
    · exact left _ _ arm
    · exact right _ _ arm
  | ifRuntime => rfl

/-- An unroll statement inherits preservation from every substituted iteration. -/
private theorem unroll_stmt_keep (read : K → Option E) (key name : String) (line : Nat)
    (lo hi : Expr) (body : List Stmt)
    (iterations : ∀ i env final, Block Pinned.source read env (substituteBlock name (.lit i) body) (.next final) →
      lookup final key = lookup env key) (env final : Env)
    (source : Dsl.Statement Pinned.source read env (.unroll line name lo hi body) (.next final)) :
    lookup final key = lookup env key := by
  cases source with
  | unroll _ _ _ loop => exact unroll_keep read key name body iterations _ _ env final loop

/-- The empty source block preserves every binding. -/
private theorem nil_keep (read : K → Option E) (key : String) (env final : Env)
    (source : Block Pinned.source read env [] (.next final)) : lookup final key = lookup env key := by
  cases source
  rfl

/-- Binding preservation composes through one fallthrough source statement. -/
private theorem cons_keep (read : K → Option E) (key : String) (stmt : Stmt) (rest : List Stmt)
    (head : ∀ env final, Dsl.Statement Pinned.source read env stmt (.next final) → lookup final key = lookup env key)
    (tail : ∀ env final, Block Pinned.source read env rest (.next final) → lookup final key = lookup env key)
    (env final : Env) (source : Block Pinned.source read env (stmt :: rest) (.next final)) :
    lookup final key = lookup env key := by
  cases source with
  | next first rest => exact (tail _ _ rest).trans (head _ _ first)

/-- Scalar advice preserves every differently named local. -/
private theorem hint_keep (read : K → Option E) (key name : String) (line : Nat) (stream : String)
    (different : name ≠ key) (env final : Env)
    (source : Dsl.Statement Pinned.source read env (.letHintWitness line name stream) (.next final)) :
    lookup final key = lookup env key := by
  cases source
  exact bind_other _ _ _ _ _ different

/-- Main's statements preceding its final bare return. -/
def statements : List Stmt := Pinned.function118.body.take 61

/-- The original main has exactly its fallthrough statements and final bare return. -/
theorem main_body : Pinned.function118.body = statements ++ [.return_ 4582 []] := by rfl

/-- The portion between both seed loads and the final statement-digest call. -/
private def between : List Stmt := (statements.drop 26).take 31

/-- Every statement between the seed loads and final hash preserves their exact source bindings. -/
private theorem between_keep (read : K → Option E) (key : String)
    (seedName : key = "fs_seed" ∨ key = "seed_0" ∨ key = "seed_1") :
    ∀ env final, Block Pinned.source read env between (.next final) → lookup final key = lookup env key := by
  dsimp only [between, statements, Pinned.function118, Array.toList, List.take, List.drop]
  repeat' first
    | apply cons_keep
    | exact nil_keep read key
    | (apply let_keep; rcases seedName with rfl | rfl | rfl <;> decide)
    | (apply tuple_keep; rcases seedName with rfl | rfl | rfl <;> decide)
    | (apply hint_keep; rcases seedName with rfl | rfl | rfl <;> decide)
    | apply for_keep
    | apply if_keep
    | (apply unroll_stmt_keep; intro i; dsimp only [substituteBlock, Stmt.substitute, Stmt.binds])
    | (intro env final source; cases source; all_goals rfl)

/-- The final digest call and its three following source statements. -/
private def finalTail : List Stmt := statements.drop 57

/-- The final call and public-output assertions retain the original seed buffer. -/
private theorem final_keep (read : K → Option E) :
    ∀ env final, Block Pinned.source read env finalTail (.next final) →
      lookup final "fs_seed" = lookup env "fs_seed" := by
  dsimp only [finalTail, statements, Pinned.function118, Array.toList, List.take, List.drop]
  repeat' first
    | apply cons_keep
    | exact nil_keep read "fs_seed"
    | (apply tuple_keep; decide)
    | (apply let_keep; decide)
    | (intro env final source; cases source; all_goals rfl)

/-- A direct seed-buffer load fixes the complete extension-field value at its physical cell. -/
private theorem seed_load (read : K → Option E) (env : Env) (base : K) (index : Nat)
    (small : index < 2 ^ 128) (buffer : lookup env "fs_seed" = some ⟨.buffer base 2, none⟩)
    (actual : Value) (evaluated : Eval Pinned.source read env (.index (.var "fs_seed") (.lit index)) actual) :
    ∃ value, actual = .scalar value ∧ read (base * gpow index) = some value := by
  cases evaluated with
  | stackIndex selected integer _ accessed =>
    obtain ⟨rfl, rfl⟩ := Value.buffer.inj (variable_value _ _ _ _ _ _ buffer selected)
    have expected : Dsl.integer Pinned.source env (.lit index) = some index := by
      simp only [Dsl.integer, Dsl.bounded, small, ↓reduceIte]
    cases Option.some.inj (expected.symm.trans integer)
    exact ⟨_, rfl, accessed⟩
  | arrayIndex selected _ _ | heapIndex selected _ _ _ =>
    have impossible := variable_value _ _ _ _ _ _ buffer selected
    cases impossible
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The seed loads carry no compile-time integer interpretation in the actual source. -/
private theorem seed_integer (env : Env) (index : Nat) :
    bindingInteger Pinned.source env (.index (.var "fs_seed") (.lit index)) = none := by
  change (Dsl.bounded index).bind (fun _ => (none : Option Nat)) = none
  cases Dsl.bounded index <;> rfl

/-- The most recent scalar or buffer binding has its exact declared value. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (Dsl.bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- The exact other seven arguments of main's final statement-digest invocation. -/
def digestOther : Fin 7 → Expr := ![.var "xd_0", .var "xd_1", .var "sd_0", .var "sd_1",
  .index (.var "da") (.lit 1), .index (.var "da") .gen, .var "defer_stmt"]

/-- Main's actual fallthrough execution reaches its final hash with the exact two loaded seed cells. -/
theorem final_invocation (read : K → Option E) (final : Env)
    (source : Block Pinned.source read [] statements (.next final)) :
    ∃ (caller : Env) (result : List Value) (base : K) (seed0 seed1 : E),
      lookup final "fs_seed" = some ⟨.buffer base 2, none⟩ ∧
      read (base * gpow 0) = some seed0 ∧ read (base * gpow 1) = some seed1 ∧
      lookup caller "seed_0" = some ⟨.scalar seed0, none⟩ ∧
      lookup caller "seed_1" = some ⟨.scalar seed1, none⟩ ∧
      Invoke Pinned.source read caller "statement_digest"
        (.var "seed_0" :: .var "seed_1" :: List.ofFn digestOther) result := by
  have divided : statements = statements.take 22 ++ statements.drop 22 :=
    (List.take_append_drop 22 statements).symm
  rw [divided] at source
  obtain ⟨before, _, source⟩ := split read [] final _ _ source
  change Block Pinned.source read before
    (.let_ 4452 "fs_seed" (.stackBuf 2) :: .hintWitness 4453 (.var "fs_seed") "fs_seed" ::
     .let_ 4454 "seed_0" (.index (.var "fs_seed") (.lit 0)) ::
     .let_ 4455 "seed_1" (.index (.var "fs_seed") (.lit 1)) :: between ++ finalTail) (.next final) at source
  cases source with
  | next allocated source =>
    cases allocated with
    | let_ _ allocation =>
      cases allocation with
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
      | stack =>
        rename_i base
        cases source with
        | next hinted source =>
          cases hinted
          cases source with
          | next first source =>
            cases first with
            | let_ _ loaded0 =>
              obtain ⟨seed0, rfl, read0⟩ := seed_load read _ base 0 (by decide) (lookup_self ..) _ loaded0
              rw [seed_integer] at source
              cases source with
              | next second source =>
                cases second with
                | let_ _ loaded1 =>
                  have buffer : lookup
                      (Dsl.bind (Dsl.bind before "fs_seed" (.buffer base 2) none) "seed_0" (.scalar seed0) none)
                      "fs_seed" = some ⟨.buffer base 2, none⟩ :=
                    (bind_other _ "seed_0" "fs_seed" _ _ (by decide)).trans (lookup_self ..)
                  obtain ⟨seed1, rfl, read1⟩ := seed_load read _ base 1 (by decide) buffer _ loaded1
                  rw [seed_integer] at source
                  obtain ⟨caller, middle, last⟩ := split read _ final between finalTail source
                  have caller0 := (between_keep read "seed_0" (Or.inr (Or.inl rfl)) _ _ middle).trans
                    ((bind_other _ "seed_1" "seed_0" _ _ (by decide)).trans (lookup_self ..))
                  have caller1 := (between_keep read "seed_1" (Or.inr (Or.inr rfl)) _ _ middle).trans (lookup_self ..)
                  have callerBuffer := (between_keep read "fs_seed" (Or.inl rfl) _ _ middle).trans
                    ((bind_other _ "seed_1" "fs_seed" _ _ (by decide)).trans buffer)
                  have finalBuffer := (final_keep read _ _ last).trans callerBuffer
                  cases last with
                  | next digest tail =>
                    cases digest with
                    | tuple invoked _ _ =>
                      exact ⟨caller, _, base, seed0, seed1, finalBuffer, read0, read1, caller0, caller1, invoked⟩

/-- Main's final digest enforces canonicality of the same seed words retained by its final buffer binding. -/
theorem seed_canonical_of_block (read : K → Option E) (final : Env)
    (source : Block Pinned.source read [] statements (.next final)) :
    ∃ (base : K) (seed0 seed1 : E), lookup final "fs_seed" = some ⟨.buffer base 2, none⟩ ∧
      read (base * gpow 0) = some seed0 ∧ read (base * gpow 1) = some seed1 ∧
      IsCanonical128 seed0 ∧ IsCanonical128 seed1 := by
  obtain ⟨caller, result, base, seed0, seed1, buffer, read0, read1, first, second, invoked⟩ :=
    final_invocation read final source
  exact ⟨base, seed0, seed1, buffer, read0, read1,
    StatementHelper.statement_digest_invoke_canonical read caller "seed_0" "seed_1"
      seed0 seed1 digestOther result first second invoked⟩

/-- The checked final seed-buffer location identifies both original loads at main-frame offsets forty-three and forty-four. -/
theorem seed_canonical_of_frame (read : K → Option E) (map : FrameMap) (final : Env)
    (source : Block Pinned.source read [] statements (.next final))
    (represented : map.Represents final read 1)
    (seedBinding : map.lookup "fs_seed" = some ⟨none, .stack 43 2⟩) :
    ∃ seed0 seed1, read (gpow 43) = some seed0 ∧ read (gpow 44) = some seed1 ∧
      IsCanonical128 seed0 ∧ IsCanonical128 seed1 := by
  obtain ⟨base, seed0, seed1, buffer, first, second, canonical⟩ := seed_canonical_of_block read final source
  have physical : lookup final "fs_seed" = some ⟨.buffer (gpow 43) 2, none⟩ := by
    rw [represented "fs_seed", seedBinding]
    simp only [Option.map_some, Compiler.FrameBinding.total, Compiler.Location.eval, one_mul, Option.getD_some]
  have baseSame : base = gpow 43 :=
    (Value.buffer.inj (congrArg Binding.value (Option.some.inj (buffer.symm.trans physical)))).1
  subst base
  refine ⟨seed0, seed1, ?_, ?_, canonical⟩
  · simpa only [gpow, ← pow_add] using first
  · simpa only [gpow, ← pow_add] using second

/-- Actual canonical seed cells make the reader's two-cell digest decoder succeed. -/
theorem cellsDigest_of_canonical_reads (read : K → Option E) (seed : Array E)
    (reads : ∀ i : Fin 2, read (gpow (43 + i.val)) = some seed[i.val]!)
    (width : seed.size = 2) (seed0 seed1 : E)
    (first : read (gpow 43) = some seed0) (second : read (gpow 44) = some seed1)
    (canonical0 : IsCanonical128 seed0) (canonical1 : IsCanonical128 seed1) :
    ∃ digest, cellsDigest seed 0 = .ok digest := by
  have zero : seed[0]! = seed0 := Option.some.inj ((reads 0).symm.trans first)
  have one : seed[1]! = seed1 := Option.some.inj ((reads 1).symm.trans second)
  unfold cellsDigest cellBytes
  simp only [width, zero, one, Nat.zero_add, Nat.reduceLeDiff, ↓reduceIte,
    show seed0.limb 2 = 0 from canonical0, show seed1.limb 2 = 0 from canonical1,
    beq_self_eq_true]
  exact ⟨_, rfl⟩

/-- A complete checked main execution proves canonicality at the reader's two physical seed cells. -/
theorem seed_canonical (read : K → Option E) (input : PublicInput) (map : FrameMap)
    (bound : ProgramValidation.BoundMain Pinned.source read input map)
    (seedBinding : map.lookup "fs_seed" = some ⟨none, .stack 43 2⟩) :
    ∃ seed0 seed1, read (gpow 43) = some seed0 ∧ read (gpow 44) = some seed1 ∧
      IsCanonical128 seed0 ∧ IsCanonical128 seed1 := by
  obtain ⟨main, body, line, final, found, _, _, sourceBody, source, represented, _, _⟩ := bound
  have expected : Pinned.source.function "main" = some Pinned.function118 := by rfl
  have mainSame := Option.some.inj (found.symm.trans expected)
  have exactBody := (congrArg Func.body mainSame).symm.trans sourceBody
  have same := List.append_inj_left' (exactBody.symm.trans main_body) (by rfl)
  rw [same] at source
  exact seed_canonical_of_frame read map final source represented seedBinding

/-- The seed advice's exact physical reads and checked main execution discharge the digest decoder's guards. -/
theorem seed_digest (read : K → Option E) (input : PublicInput) (map : FrameMap)
    (bound : ProgramValidation.BoundMain Pinned.source read input map)
    (seedBinding : map.lookup "fs_seed" = some ⟨none, .stack 43 2⟩)
    (seed : Array E) (width : seed.size = 2)
    (reads : ∀ i : Fin 2, read (gpow (43 + i.val)) = some seed[i.val]!) :
    ∃ digest, cellsDigest seed 0 = .ok digest := by
  obtain ⟨seed0, seed1, first, second, canonical0, canonical1⟩ := seed_canonical read input map bound seedBinding
  exact cellsDigest_of_canonical_reads read seed reads width seed0 seed1 first second canonical0 canonical1

end LeanVmSecurity.Recursion.GuestReader.MainStatement
