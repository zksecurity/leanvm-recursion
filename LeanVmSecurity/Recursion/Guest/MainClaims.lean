/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ClaimListSource
public import LeanVmSecurity.Recursion.Guest.MainOutput

/-! Actual main execution supplies both ordered claim lists and their exact statement-hash header cells. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MainClaims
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

/-- A decoded main claim list retains its count, table pointer and exact two digest bindings. -/
structure ClaimsAt (memory : Memory) (env : Env) (pointerName countName firstName secondName : String) where
  /-- The actual source table pointer. -/
  pointer : E
  /-- The bounded source count. -/
  count : Nat
  /-- The ordered claims decoded from the actual table. -/
  claims : List SignatureClaim
  /-- Main's original count assertion supplies this bound. -/
  bounded : count < 65536
  /-- The table allocation binds the actual pointer. -/
  pointerBinding : lookup env pointerName = some ⟨.scalar pointer, none⟩
  /-- The original count binding retains its integer metadata. -/
  metadata : Option Nat
  /-- The count binding contains the asserted generator power. -/
  countBinding : lookup env countName = some ⟨.scalar (ofK (gpow count)), metadata⟩
  /-- The reader succeeds on the actual source pointer and count. -/
  decoded : readClaims memory pointer 0 count = .ok claims
  /-- The returned list has the asserted count. -/
  length : claims.length = count
  /-- The first source digest cell. -/
  first : E
  /-- The second source digest cell. -/
  second : E
  /-- Both source cells encode the exact ordered claim-list digest. -/
  digest : [first, second] = Commit.digestScalars (claimListDigest claims)
  /-- The first digest result remains in its original source binding. -/
  firstBinding : lookup env firstName = some ⟨.scalar first, none⟩
  /-- The second digest result remains in its original source binding. -/
  secondBinding : lookup env secondName = some ⟨.scalar second, none⟩

/-- The statements after both digest calls preserve all source inputs and outputs of those calls. -/
private theorem after_keep (read : K → Option E) (key : String)
    (member : key ∈ ["n_lx_g", "n_lean_sphincs_g", "lx_table", "lean_sphincs_table", "xd_0", "xd_1", "sd_0", "sd_1"]) :
    ∀ env final, Block Pinned.source read env (MainStatement.statements.drop 31) (.next final) →
      lookup final key = lookup env key := by
  dsimp only [MainStatement.statements, Pinned.function118, Array.toList, List.take, List.drop]
  repeat' first
    | apply cons_keep
    | exact nil_keep read key
    | (apply let_keep; simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    | (apply tuple_keep; simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    | (apply hint_keep; simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    | apply for_keep
    | apply if_keep
    | (apply unroll_stmt_keep; intro i; dsimp only [substituteBlock, Stmt.substitute, Stmt.binds])
    | (intro env final source; cases source; all_goals rfl)

/-- Neither digest call changes its actual count or table-pointer inputs. -/
private theorem calls_keep (read : K → Option E) (key : String)
    (member : key ∈ ["n_lx_g", "n_lean_sphincs_g", "lx_table", "lean_sphincs_table"]) :
    ∀ env final, Block Pinned.source read env (MainStatement.statements.drop 29) (.next final) →
      lookup final key = lookup env key := by
  apply cons_keep
  · apply tuple_keep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide
  · apply cons_keep
    · apply tuple_keep
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> decide
    · apply after_keep read key
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      rcases member with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- All statements after the count assertions preserve the two asserted count bindings. -/
private theorem counts_keep (read : K → Option E) (key : String)
    (member : key = "n_lx_g" ∨ key = "n_lean_sphincs_g") :
    ∀ env final, Block Pinned.source read env (MainStatement.statements.drop 14) (.next final) →
      lookup final key = lookup env key := by
  dsimp only [MainStatement.statements, Pinned.function118, Array.toList, List.take, List.drop]
  repeat' first
    | apply cons_keep
    | exact nil_keep read key
    | (apply let_keep; rcases member with rfl | rfl <;> decide)
    | (apply tuple_keep; rcases member with rfl | rfl <;> decide)
    | (apply hint_keep; rcases member with rfl | rfl <;> decide)
    | apply for_keep
    | apply if_keep
    | (apply unroll_stmt_keep; intro i; dsimp only [substituteBlock, Stmt.substitute, Stmt.binds])
    | (intro env final source; cases source; all_goals rfl)

/-- An evaluated scalar variable has an actual scalar lexical binding. -/
private theorem scalar_binding (read : K → Option E) (env : Env) (name : String) (value : E)
    (evaluated : Eval Pinned.source read env (.var name) (.scalar value)) :
    ∃ metadata, lookup env name = some ⟨.scalar value, metadata⟩ := by
  generalize same : (Value.scalar value) = actual at evaluated
  cases evaluated with
  | var found =>
    rename_i binding
    cases binding with
    | mk v metadata => cases same; exact ⟨metadata, found⟩
  | array => cases same
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A source count assertion supplies a bounded exponent and leaves the continuation unchanged. -/
private theorem count_tail (read : K → Option E) (env : Env) (name : String) (line : Nat)
    (rest : List Stmt) (final : Env)
    (source : Block Pinned.source read env (.assertLt line (.var name) (.const 65536) :: rest) (.next final)) :
    ∃ count metadata, count < 65536 ∧ lookup env name = some ⟨.scalar (ofK (gpow count)), metadata⟩ ∧
      Block Pinned.source read env rest (.next final) := by
  cases source with
  | next step rest =>
    cases step with
    | assertLt evaluated bounded =>
      obtain ⟨metadata, found⟩ := scalar_binding read env name _ evaluated
      exact ⟨_, metadata, bounded, found, rest⟩

/-- The original main count assertions supply both bounded counts in its final lexical environment. -/
theorem final_counts (read : K → Option E) (final : Env)
    (source : Block Pinned.source read [] MainStatement.statements (.next final)) :
    ∃ nx ns mx ms, nx < 65536 ∧ ns < 65536 ∧
      lookup final "n_lx_g" = some ⟨.scalar (ofK (gpow nx)), mx⟩ ∧
      lookup final "n_lean_sphincs_g" = some ⟨.scalar (ofK (gpow ns)), ms⟩ := by
  rw [← List.take_append_drop 10 MainStatement.statements] at source
  obtain ⟨before, _, source⟩ := split read [] final _ _ source
  obtain ⟨nx, mx, nxBound, nxBinding, source⟩ := count_tail read before "n_lx_g" 4433 _ final source
  obtain ⟨_, _, _, _, source⟩ := count_tail read before "n_xdup_g" 4434 _ final source
  obtain ⟨_, _, _, _, source⟩ := count_tail read before "n_raw_x_g" 4435 _ final source
  obtain ⟨ns, ms, nsBound, nsBinding, source⟩ := count_tail read before "n_lean_sphincs_g" 4436 _ final source
  exact ⟨nx, ns, mx, ms, nxBound, nsBound,
    (counts_keep read "n_lx_g" (Or.inl rfl) before final source).trans nxBinding,
    (counts_keep read "n_lean_sphincs_g" (Or.inr rfl) before final source).trans nsBinding⟩

/-- The newest binding supplies its exact value and integer metadata. -/
private theorem lookup_self (env : Env) (name : String) (value : Value) (n : Option Nat) :
    lookup (bind env name value n) name = some ⟨value, n⟩ := by
  simp only [Dsl.lookup, Dsl.bind, List.find?_cons, beq_self_eq_true, Option.map_some]

/-- An actual dynamic table allocation binds its scalar pointer without assuming readable contents. -/
private theorem heap_tail (read : K → Option E) (env : Env) (line : Nat) (name : String)
    (size : Expr) (rest : List Stmt) (final : Env)
    (source : Block Pinned.source read env (.let_ line name (.heapBufDyn size) :: rest) (.next final)) :
    ∃ pointer, Block Pinned.source read (bind env name (.scalar pointer) none) rest (.next final) := by
  cases source with
  | next step rest =>
    cases step with
    | let_ _ evaluated =>
      cases evaluated with
      | heapDyn _ => exact ⟨_, rest⟩
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Digest serialization always supplies exactly two scalar cells. -/
private theorem digest_pair (digest : Commit.Digest) :
    ∃ a b, [a, b] = Commit.digestScalars digest := ⟨_, _, rfl⟩

/-- An actual main tuple call decodes its table and binds the exact two claim-list digest cells. -/
private theorem tuple_claims {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (env after : Env) (line : Nat) (firstName secondName pointerName countName : String)
    (pointer : E) (count : Nat) (bound : count < 65536) (metadata : Option Nat)
    (table : lookup env pointerName = some ⟨.scalar pointer, none⟩)
    (countBinding : lookup env countName = some ⟨.scalar (ofK (gpow count)), metadata⟩)
    (source : Dsl.Statement Pinned.source image.read env
      (.letTuple line [firstName, secondName] "claim_list_digest" [.var pointerName, .var countName]) (.next after)) :
    ∃ claims a b, readClaims (Memory.mk (imageBytes image) κ) pointer 0 count = .ok claims ∧
      claims.length = count ∧ [a, b] = Commit.digestScalars (claimListDigest claims) ∧
      after = bind (bind env firstName (.scalar a) none) secondName (.scalar b) none := by
  cases source with
  | tuple invoked _ bindings =>
    obtain ⟨claims, decoded, length, returned⟩ :=
      ClaimListSource.invoke_claims image small env _ _ pointer count (by omega) _
        (fun value evaluated => variable_value _ _ _ _ _ value table evaluated)
        (fun value evaluated => variable_value _ _ _ _ _ value countBinding evaluated) invoked
    obtain ⟨a, b, digest⟩ := digest_pair (claimListDigest claims)
    rw [← digest] at returned
    simp only [List.map_cons, List.map_nil] at returned
    cases returned
    cases bindings with
    | cons bindings =>
      cases bindings with
      | cons bindings =>
        cases bindings
        exact ⟨claims, a, b, decoded, length, digest, rfl⟩

/-- Main's actual allocations and digest calls supply both ordered decoded lists in its final environment. -/
theorem claims_of_block {κ : Nat} (image : MemImage κ) (small : κ < 64) (final : Env)
    (source : Block Pinned.source image.read [] MainStatement.statements (.next final)) :
    Nonempty (ClaimsAt (Memory.mk (imageBytes image) κ) final "lx_table" "n_lx_g" "xd_0" "xd_1" ×
      ClaimsAt (Memory.mk (imageBytes image) κ) final "lean_sphincs_table" "n_lean_sphincs_g" "sd_0" "sd_1") := by
  obtain ⟨nx, ns, mx, ms, nxBound, nsBound, nxFinal, nsFinal⟩ := final_counts image.read final source
  rw [← List.take_append_drop 27 MainStatement.statements] at source
  obtain ⟨before, _, source⟩ := split image.read [] final _ _ source
  obtain ⟨xptr, source⟩ := heap_tail image.read before 4466 "lx_table" _ _ final source
  obtain ⟨sptr, source⟩ := heap_tail image.read _ 4467 "lean_sphincs_table" _ _ final source
  let caller := bind (bind before "lx_table" (.scalar xptr) none) "lean_sphincs_table" (.scalar sptr) none
  have xPointer : lookup caller "lx_table" = some ⟨.scalar xptr, none⟩ :=
    (bind_other _ "lean_sphincs_table" "lx_table" _ _ (by decide)).trans (lookup_self ..)
  have sPointer : lookup caller "lean_sphincs_table" = some ⟨.scalar sptr, none⟩ := lookup_self ..
  have xCount : lookup caller "n_lx_g" = some ⟨.scalar (ofK (gpow nx)), mx⟩ :=
    (calls_keep image.read "n_lx_g" (by decide) caller final source).symm.trans nxFinal
  have sCount : lookup caller "n_lean_sphincs_g" = some ⟨.scalar (ofK (gpow ns)), ms⟩ :=
    (calls_keep image.read "n_lean_sphincs_g" (by decide) caller final source).symm.trans nsFinal
  have xFinal : lookup final "lx_table" = some ⟨.scalar xptr, none⟩ :=
    (calls_keep image.read "lx_table" (by decide) caller final source).trans xPointer
  have sFinal : lookup final "lean_sphincs_table" = some ⟨.scalar sptr, none⟩ :=
    (calls_keep image.read "lean_sphincs_table" (by decide) caller final source).trans sPointer
  cases source with
  | next xCall source =>
    obtain ⟨xs, xa, xb, xDecoded, xLength, xDigest, same⟩ :=
      tuple_claims image small caller _ 4468 "xd_0" "xd_1" "lx_table" "n_lx_g"
        xptr nx nxBound mx xPointer xCount xCall
    cases same
    let afterX := bind (bind caller "xd_0" (.scalar xa) none) "xd_1" (.scalar xb) none
    have sPointer' : lookup afterX "lean_sphincs_table" = some ⟨.scalar sptr, none⟩ :=
      (bind_other _ "xd_1" "lean_sphincs_table" _ _ (by decide)).trans
        ((bind_other _ "xd_0" "lean_sphincs_table" _ _ (by decide)).trans sPointer)
    have sCount' : lookup afterX "n_lean_sphincs_g" = some ⟨.scalar (ofK (gpow ns)), ms⟩ :=
      (bind_other _ "xd_1" "n_lean_sphincs_g" _ _ (by decide)).trans
        ((bind_other _ "xd_0" "n_lean_sphincs_g" _ _ (by decide)).trans sCount)
    cases source with
    | next sCall source =>
      obtain ⟨ss, sa, sb, sDecoded, sLength, sDigest, same⟩ :=
        tuple_claims image small afterX _ 4469 "sd_0" "sd_1" "lean_sphincs_table" "n_lean_sphincs_g"
          sptr ns nsBound ms sPointer' sCount' sCall
      cases same
      let afterS := bind (bind afterX "sd_0" (.scalar sa) none) "sd_1" (.scalar sb) none
      have xaBound : lookup afterS "xd_0" = some ⟨.scalar xa, none⟩ :=
        (bind_other _ "sd_1" "xd_0" _ _ (by decide)).trans
          ((bind_other _ "sd_0" "xd_0" _ _ (by decide)).trans
            ((bind_other _ "xd_1" "xd_0" _ _ (by decide)).trans (lookup_self ..)))
      have xbBound : lookup afterS "xd_1" = some ⟨.scalar xb, none⟩ :=
        (bind_other _ "sd_1" "xd_1" _ _ (by decide)).trans
          ((bind_other _ "sd_0" "xd_1" _ _ (by decide)).trans (lookup_self ..))
      have saBound : lookup afterS "sd_0" = some ⟨.scalar sa, none⟩ :=
        (bind_other _ "sd_1" "sd_0" _ _ (by decide)).trans (lookup_self ..)
      have sbBound : lookup afterS "sd_1" = some ⟨.scalar sb, none⟩ := lookup_self ..
      exact ⟨⟨⟨xptr, nx, xs, nxBound, xFinal, mx, nxFinal, xDecoded, xLength, xa, xb, xDigest,
        (after_keep image.read "xd_0" (by decide) afterS final source).trans xaBound,
        (after_keep image.read "xd_1" (by decide) afterS final source).trans xbBound⟩,
        ⟨sptr, ns, ss, nsBound, sFinal, ms, nsFinal, sDecoded, sLength, sa, sb, sDigest,
        (after_keep image.read "sd_0" (by decide) afterS final source).trans saBound,
        (after_keep image.read "sd_1" (by decide) afterS final source).trans sbBound⟩⟩⟩

/-- Preserving the four actual source bindings carries the same decoded claims into another environment. -/
def ClaimsAt.transport (memory : Memory) (env next : Env) (p c a b : String)
    (facts : ClaimsAt memory env p c a b)
    (pointer : lookup next p = lookup env p) (count : lookup next c = lookup env c)
    (first : lookup next a = lookup env a) (second : lookup next b = lookup env b) :
    ClaimsAt memory next p c a b :=
  { facts with pointerBinding := pointer.trans facts.pointerBinding
               countBinding := count.trans facts.countBinding
               firstBinding := first.trans facts.firstBinding
               secondBinding := second.trans facts.secondBinding }

/-- Bound main execution supplies both decoded claim lists as the exact headers of its actual public-output hash call. -/
theorem of_bound {κ : Nat} (image : MemImage κ) (small : κ < 64) (input : PublicInput) (map : FrameMap)
    (bound : ProgramValidation.BoundMain Pinned.source image.read input map) :
    ∃ final caller, map.Represents final image.read 1 ∧
      Invoke Pinned.source image.read caller "statement_digest"
        (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther)
        [.scalar input.word0, .scalar input.word1] ∧
      (∀ name, name ≠ "pub_ptr" → name ≠ "own_1" → name ≠ "own_0" →
        lookup caller name = lookup final name) ∧
      Nonempty (ClaimsAt (Memory.mk (imageBytes image) κ) caller "lx_table" "n_lx_g" "xd_0" "xd_1" ×
        ClaimsAt (Memory.mk (imageBytes image) κ) caller "lean_sphincs_table" "n_lean_sphincs_g" "sd_0" "sd_1") := by
  obtain ⟨main, body, line, final, found, _, _, sourceBody, source, represented, first, second⟩ := bound
  have expected : Pinned.source.function "main" = some Pinned.function118 := by rfl
  have mainSame := Option.some.inj (found.symm.trans expected)
  have exactBody := (congrArg Func.body mainSame).symm.trans sourceBody
  have same := List.append_inj_left' (exactBody.symm.trans MainStatement.main_body) (by rfl)
  rw [same] at source
  obtain ⟨⟨xmss, sphincs⟩⟩ := claims_of_block image small final source
  obtain ⟨caller, invoked, preserved⟩ := MainOutput.caller_output image.read input final first second source
  refine ⟨final, caller, represented, invoked, preserved, ⟨?_, ?_⟩⟩
  · exact xmss.transport _ final caller _ _ _ _
      (preserved "lx_table" (by decide) (by decide) (by decide))
      (preserved "n_lx_g" (by decide) (by decide) (by decide))
      (preserved "xd_0" (by decide) (by decide) (by decide))
      (preserved "xd_1" (by decide) (by decide) (by decide))
  · exact sphincs.transport _ final caller _ _ _ _
      (preserved "lean_sphincs_table" (by decide) (by decide) (by decide))
      (preserved "n_lean_sphincs_g" (by decide) (by decide) (by decide))
      (preserved "sd_0" (by decide) (by decide) (by decide))
      (preserved "sd_1" (by decide) (by decide) (by decide))

end LeanVmSecurity.Recursion.GuestReader.MainClaims
