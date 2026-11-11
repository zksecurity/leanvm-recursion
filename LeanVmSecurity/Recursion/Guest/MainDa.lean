/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.DaPacking
public import LeanVmSecurity.Recursion.Guest.MainHash

/-! Actual main DA hashing and selection bind the published digest to its physical source cells. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.MainDa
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

/-- An actual two-variable source list evaluates to its two bound scalar cells. -/
private theorem pair_value (read : K → Option E) (env : Env) (firstName secondName : String)
    (first second : E) (actual : Value)
    (left : lookup env firstName = some ⟨.scalar first, none⟩)
    (right : lookup env secondName = some ⟨.scalar second, none⟩)
    (checked : Eval Pinned.source read env (.listLit [.var firstName, .var secondName]) actual) :
    actual = .array [first, second] := by
  cases checked with
  | list values =>
    cases values with
    | cons a rest =>
      cases Value.scalar.inj (variable_value _ _ _ _ _ _ left a)
      cases rest with
      | cons b rest =>
        cases Value.scalar.inj (variable_value _ _ _ _ _ _ right b)
        cases rest
        rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The actual four-cell byte hash requires canonical inputs and constrains both physical output cells. -/
theorem intrinsic_hash (read : K → Option E) (pointer a b c d : E)
    (checked : KeccakCall read "keccak" [.array [a, b], .array [c, d], .heapRun pointer 2]) :
    (∀ x ∈ [a, b, c, d], IsCanonical128 x) ∧
      ∀ i : Fin 2, readField read (pointer * ofK (gpow i.val)) =
        some (sponge [a, b, c, d] (some 64) (fun _ => 0) ⟨i.val, by omega⟩) := by
  simp only [KeccakCall, ↓reduceIte] at checked
  obtain ⟨first, second, output, rest, cellsA, cellsB, tail, len, cap, args, left, _, right, _,
    tailEq, lenEq, capEq, cellsT, trailing, canonical, output⟩ := checked
  cases args
  change some [a, b] = some cellsA at left
  change some [c, d] = some cellsB at right
  cases Option.some.inj left
  cases Option.some.inj right
  change some none = some tail at tailEq
  change some none = some len at lenEq
  change some none = some cap at capEq
  cases Option.some.inj tailEq
  cases Option.some.inj lenEq
  cases Option.some.inj capEq
  change cellsT = [] at trailing
  cases trailing
  change ∃ n, some 64 = some n ∧ Output read (.heapRun pointer 2)
    (sponge [a, b, c, d] (some n) (fun _ => 0)) at output
  obtain ⟨n, same, width, _, size, actual⟩ := output
  cases Option.some.inj same
  cases size
  exact ⟨canonical, fun i => actual ⟨i.val, by omega⟩ i.isLt⟩

/-- Main's actual direct-DA hash call constrains the four returned cells and both destination reads. -/
theorem hash_call (read : K → Option E) (env : Env) (pointer a b c d : E) (out : Outcome)
    (own : lookup env "own_da" = some ⟨.scalar pointer, none⟩)
    (root0 : lookup env "root_0" = some ⟨.scalar a, none⟩)
    (root1 : lookup env "root_1" = some ⟨.scalar b, none⟩)
    (low : lookup env "z_0" = some ⟨.scalar c, none⟩)
    (high : lookup env "z_1" = some ⟨.scalar d, none⟩)
    (checked : Dsl.Statement Pinned.source read env
      (.call 4520 "keccak" [.listLit [.var "root_0", .var "root_1"],
        .listLit [.var "z_0", .var "z_1"], .slice (.var "own_da") (.lit 0) (.lit 2)]) out) :
    out = .next env ∧ (∀ x ∈ [a, b, c, d], IsCanonical128 x) ∧
      ∀ i : Fin 2, readField read (pointer * ofK (gpow i.val)) =
        some (sponge [a, b, c, d] (some 64) (fun _ => 0) ⟨i.val, by omega⟩) := by
  cases checked with
  | call invoked =>
    have absent : Pinned.source.function "keccak" = none := rfl
    cases invoked with
    | body found _ _ _ _ _ _ | fallthrough found _ _ _ _ => rw [absent] at found; cases found
  | intrinsic args checked =>
    cases args with
    | cons first rest =>
      cases pair_value read env "root_0" "root_1" a b _ root0 root1 first
      cases rest with
      | cons second rest =>
        cases pair_value read env "z_0" "z_1" c d _ low high second
        cases rest with
        | cons output rest =>
          cases slice_value read env "own_da" pointer 2 (by decide) _ own output
          cases rest
          exact ⟨rfl, intrinsic_hash read pointer a b c d checked⟩

/-- Two actual canonical cells make the reader's digest decoder succeed. -/
theorem pair_decodes (a b : E) (left : IsCanonical128 a) (right : IsCanonical128 b) :
    ∃ digest, cellsDigest #[a, b] 0 = .ok digest := by
  change ∃ digest, (cellBytes a >>= fun left => cellBytes b >>= fun right =>
    Except.ok (Vector.ofFn (fun i : Fin 32 => (left ++ right)[i.val]!))) = .ok digest
  simp only [cellBytes, show a.limb 2 = 0 from left, show b.limb 2 = 0 from right,
    beq_self_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Actual canonical DA hash inputs serialize as the root and all three challenge limbs with zero padding. -/
theorem packed_digest (a b word high : E) (inside : IsInK high)
    (canonical : ∀ x ∈ [a, b, FsPacking.low word high, high], IsCanonical128 x) :
    ∃ root, cellsDigest #[a, b] 0 = .ok root ∧
      (FsPacking.low word high).limb 2 = 0 ∧ high.limb 1 = 0 ∧ high.limb 2 = 0 ∧
      E.ofLimbs ((FsPacking.low word high).limb 0) ((FsPacking.low word high).limb 1) (high.limb 0) = word ∧
      [sponge [a, b, FsPacking.low word high, high] (some 64) (fun _ => 0) 0,
       sponge [a, b, FsPacking.low word high, high] (some 64) (fun _ => 0) 1] =
        Commit.digestScalars (daDigest (.some ⟨root, word⟩)) := by
  have ca := canonical a (by simp only [List.mem_cons, true_or])
  have cb := canonical b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have cl := canonical (FsPacking.low word high)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain ⟨exactLow, exactHigh, reconstructed⟩ := FsPacking.reconstruct word high inside cl
  obtain ⟨root, decoded⟩ := pair_decodes a b ca cb
  have encodedRoot := cellsDigest_pair_bytes a b root decoded
  let step := fun bytes cell => do return bytes ++ (← cellBytes cell)
  have rootBytes : ([a, b].foldlM step ByteArray.empty : Except String ByteArray) = .ok ⟨root.toArray⟩ := by
    simpa only [step, List.foldlM_cons, List.foldlM_nil, ByteArray.empty_append, bind_assoc, pure_bind, bind_pure] using encodedRoot
  have suffix : ([FsPacking.low word high, high].foldlM step ⟨root.toArray⟩ : Except String ByteArray) =
      .ok (⟨root.toArray⟩ ++ Commit.leafBytes [word.limb 0, word.limb 1, word.limb 2, 0]) := by
    rw [exactLow, exactHigh, ofK_eq_ofLimbs]
    simp only [List.foldlM_cons, List.foldlM_nil, step, cellBytes_ofLimbs]
    change Except.ok (((⟨root.toArray⟩ : ByteArray) ++ Commit.leafBytes [word.limb 0, word.limb 1]) ++
      Commit.leafBytes [word.limb 2, 0]) = _
    rw [ByteArray.append_assoc, ← leafBytes_append]
    rfl
  have encoded : ([a, b, FsPacking.low word high, high].foldlM step ByteArray.empty : Except String ByteArray) =
      .ok (⟨root.toArray⟩ ++ Commit.leafBytes [word.limb 0, word.limb 1, word.limb 2, 0]) := by
    change (([a, b] ++ [FsPacking.low word high, high]).foldlM step ByteArray.empty : Except String ByteArray) = _
    rw [List.foldlM_append, rootBytes]
    exact suffix
  obtain ⟨bytes, serialized, digest⟩ := HashBytes.canonical_digest [a, b, FsPacking.low word high, high] canonical
  have same := Except.ok.inj (serialized.symm.trans encoded)
  rw [same] at digest
  refine ⟨root, decoded, cl, ?_, ?_, reconstructed, digest⟩
  · rw [exactHigh, limb_ofK]
    rfl
  · rw [exactHigh, limb_ofK]
    rfl

/-- The actual direct-DA consumer discharges packing padding and fixes the exact native DA digest. -/
theorem packed_call (read : K → Option E) (env : Env) (pointer a b word high : E) (out : Outcome)
    (inside : IsInK high)
    (own : lookup env "own_da" = some ⟨.scalar pointer, none⟩)
    (root0 : lookup env "root_0" = some ⟨.scalar a, none⟩)
    (root1 : lookup env "root_1" = some ⟨.scalar b, none⟩)
    (low : lookup env "z_0" = some ⟨.scalar (FsPacking.low word high), none⟩)
    (top : lookup env "z_1" = some ⟨.scalar high, none⟩)
    (checked : Dsl.Statement Pinned.source read env
      (.call 4520 "keccak" [.listLit [.var "root_0", .var "root_1"],
        .listLit [.var "z_0", .var "z_1"], .slice (.var "own_da") (.lit 0) (.lit 2)]) out) :
    ∃ root d0 d1, out = .next env ∧ cellsDigest #[a, b] 0 = .ok root ∧
      (FsPacking.low word high).limb 2 = 0 ∧ high.limb 1 = 0 ∧ high.limb 2 = 0 ∧
      E.ofLimbs ((FsPacking.low word high).limb 0) ((FsPacking.low word high).limb 1) (high.limb 0) = word ∧
      readField read pointer = some d0 ∧ readField read (pointer * ofK g) = some d1 ∧
      [d0, d1] = Commit.digestScalars (daDigest (.some ⟨root, word⟩)) := by
  obtain ⟨outcome, canonical, actual⟩ := hash_call read env pointer a b (FsPacking.low word high) high out
    own root0 root1 low top checked
  obtain ⟨root, decoded, lowZero, highOne, highTwo, reconstructed, digest⟩ :=
    packed_digest a b word high inside canonical
  refine ⟨root, _, _, outcome, decoded, lowZero, highOne, highTwo, reconstructed, ?_, ?_, digest⟩
  · have zero := actual 0
    rw [show (⟨(0 : Fin 2).val, by omega⟩ : Fin 13) = 0 from rfl] at zero
    simpa only [Fin.val_zero, show ofK (gpow 0) = (1 : E) from rfl, mul_one] using zero
  · have one := actual 1
    rw [show (⟨(1 : Fin 2).val, by omega⟩ : Fin 13) = 1 from rfl] at one
    simpa only [show (1 : Fin 2).val = 1 from rfl, gpow, pow_one] using one

/-- The original absent-direct-DA branch stores two actual zero cells. -/
def noDirect : List Stmt :=
  [.store 4522 (.var "own_da") (.lit 1) (.lit 0), .store 4523 (.var "own_da") .gen (.lit 0)]

/-- Literal evaluation fixes its actual scalar value. -/
private theorem literal_value (read : K → Option E) (env : Env) (n : Nat) (value : Value)
    (checked : Eval Pinned.source read env (.lit n) value) : value = .scalar (literal n) := by
  cases checked with
  | lit _ => rfl
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- A checked heap store supplies a guarded physical read at its exact scalar address. -/
private theorem zero_store (read : K → Option E) (env : Env) (line : Nat) (offset : Expr)
    (pointer value : E) (out : Outcome)
    (own : lookup env "own_da" = some ⟨.scalar pointer, none⟩)
    (offsetValue : ∀ actual, Eval Pinned.source read env offset actual → actual = .scalar value)
    (checked : Dsl.Statement Pinned.source read env (.store line (.var "own_da") offset (.lit 0)) out) :
    out = .next env ∧ readField read (pointer * value) = some 0 := by
  cases checked with
  | storeStack _ selected _ _ _ => cases variable_value _ _ _ _ _ _ own selected
  | storeHeap zero selected actual inside accessed =>
    cases Value.scalar.inj (literal_value read env 0 _ zero)
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ own selected)
    cases Value.scalar.inj (offsetValue _ actual)
    refine ⟨rfl, ?_⟩
    simp only [readField, guard, inside, ↓reduceIte]
    exact accessed

/-- Actual execution of the absent direct arm fixes both zero cells without a pointer-read premise. -/
theorem no_direct_reads (read : K → Option E) (env : Env) (pointer : E) (out : Outcome)
    (own : lookup env "own_da" = some ⟨.scalar pointer, none⟩)
    (checked : Block Pinned.source read env noDirect out) :
    out = .next env ∧ readField read pointer = some 0 ∧ readField read (pointer * ofK g) = some 0 := by
  have first := fun result actual => zero_store read env 4522 (.lit 1) pointer 1 result own
    (literal_value read env 1) actual
  have second := fun result actual => zero_store read env 4523 .gen pointer (ofK g) result own
    (by intro value evaluated; cases evaluated with
        | gen => rfl
        | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h) actual
  cases checked with
  | returned step => cases (first _ step).1
  | next step tail =>
    obtain ⟨same, read0⟩ := first _ step
    cases same
    cases tail with
    | returned step => cases (second _ step).1
    | next step tail =>
      obtain ⟨same, read1⟩ := second _ step
      cases same
      cases tail
      exact ⟨rfl, by simpa only [mul_one] using read0, read1⟩

/-- Successful canonical-cell serialization requires the cell's high limb to be zero. -/
private theorem cell_canonical (cell : E) (bytes : ByteArray) (encoded : cellBytes cell = .ok bytes) :
    IsCanonical128 cell := by
  unfold cellBytes at encoded
  split at encoded
  · rename_i canonical
    exact beq_iff_eq.mp canonical
  · cases encoded

/-- Successful ordered header serialization requires every consumed cell to be canonical. -/
private theorem serialized_canonical (cells : List E) (initial bytes : ByteArray)
    (encoded : (cells.foldlM (fun acc cell => do return acc ++ (← cellBytes cell)) initial : Except String ByteArray) = .ok bytes) :
    ∀ cell ∈ cells, IsCanonical128 cell := by
  induction cells generalizing initial with
  | nil => intro cell member; cases member
  | cons first rest ih =>
    simp only [List.foldlM_cons, bind_assoc, pure_bind] at encoded
    change (cellBytes first >>= fun part => rest.foldlM
      (fun acc cell => do return acc ++ (← cellBytes cell)) (initial ++ part)) = .ok bytes at encoded
    cases actual : cellBytes first with
    | error message => rw [actual] at encoded; cases encoded
    | ok part =>
      rw [actual] at encoded
      intro cell member
      rcases List.mem_cons.mp member with rfl | member
      · exact cell_canonical _ part actual
      · exact ih (initial ++ part) encoded cell member

/-- An actual indexed scalar-pointer read checks its field address and reads that exact physical cell. -/
private theorem index_read (read : K → Option E) (env : Env) (pointer offset value : E)
    (metadata : Option Nat) (expr : Expr)
    (binding : lookup env "da" = some ⟨.scalar pointer, metadata⟩)
    (indexValue : ∀ actual, Eval Pinned.source read env expr actual → actual = .scalar offset)
    (evaluated : Eval Pinned.source read env (.index (.var "da") expr) (.scalar value)) :
    readField read (pointer * offset) = some value := by
  cases evaluated with
  | stackIndex selected _ _ _ | arrayIndex selected _ _ =>
    cases variable_value _ _ _ _ _ _ binding selected
  | heapIndex selected actual inside accessed =>
    cases Value.scalar.inj (variable_value _ _ _ _ _ _ binding selected)
    cases Value.scalar.inj (indexValue _ actual)
    simp only [readField, guard, inside, ↓reduceIte]
    exact accessed
  | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The actual final statement hash reads and canonically serializes the selected two-cell DA digest. -/
theorem caller_reads (read : K → Option E) (caller : Env) (pointer : E) (metadata : Option Nat)
    (result : List Value) (binding : lookup caller "da" = some ⟨.scalar pointer, metadata⟩)
    (checked : Invoke Pinned.source read caller "statement_digest"
      (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther) result) :
    ∃ a b digest, readField read pointer = some a ∧ readField read (pointer * ofK g) = some b ∧
      IsCanonical128 a ∧ IsCanonical128 b ∧ cellsDigest #[a, b] 0 = .ok digest := by
  change Invoke Pinned.source read caller "statement_digest"
    (List.ofFn DeferredAdvice.header ++ [.var "defer_stmt"]) result at checked
  obtain ⟨header, _, _, _, bytes, evaluated, _, _, encoded, _⟩ :=
    MainHash.invocation read caller DeferredAdvice.header (.var "defer_stmt") result checked
  have canonical := serialized_canonical (List.ofFn header) ByteArray.empty bytes encoded
  have ca := canonical (header 6) (List.mem_ofFn.mpr ⟨6, rfl⟩)
  have cb := canonical (header 7) (List.mem_ofFn.mpr ⟨7, rfl⟩)
  have first := index_read read caller pointer 1 (header 6) metadata (.lit 1) binding
    (literal_value read caller 1) (evaluated 6)
  have second := index_read read caller pointer (ofK g) (header 7) metadata .gen binding
    (by intro value actual; cases actual with
        | gen => rfl
        | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h) (evaluated 7)
  obtain ⟨digest, decoded⟩ := pair_decodes (header 6) (header 7) ca cb
  exact ⟨header 6, header 7, digest, by simpa only [mul_one] using first, second, ca, cb, decoded⟩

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
      apply lookup_other
      intro same
      exact absent (by rw [same]; exact List.mem_cons_self ..)

/-- A scalar or buffer let preserves every differently named binding. -/
private theorem let_keep (read : K → Option E) (key name : String) (line : Nat) (expr : Expr)
    (different : name ≠ key) (env final : Env)
    (source : Dsl.Statement Pinned.source read env (.let_ line name expr) (.next final)) :
    lookup final key = lookup env key := by
  cases source <;> exact lookup_other _ _ _ _ _ different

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
  exact lookup_other _ _ _ _ _ different

/-- The statements after DA selection preserve its exact scalar pointer binding. -/
private theorem selected_keep (read : K → Option E) :
    ∀ env final, Block Pinned.source read env (MainStatement.statements.drop 55) (.next final) →
      lookup final "da" = lookup env "da" := by
  dsimp only [MainStatement.statements, Pinned.function118, Array.toList, List.take, List.drop]
  repeat' first
    | apply cons_keep
    | exact nil_keep read "da"
    | (apply let_keep; decide)
    | (apply tuple_keep; decide)
    | (apply hint_keep; decide)
    | apply if_keep
    | (apply unroll_stmt_keep; intro i; dsimp only [substituteBlock, Stmt.substitute, Stmt.binds])
    | (intro env final source; cases source; all_goals rfl)

/-- Main's actual selection assignment supplies the scalar pointer retained by its final environment. -/
theorem selected_binding (read : K → Option E) (final : Env)
    (source : Block Pinned.source read [] MainStatement.statements (.next final)) :
    ∃ pointer metadata, lookup final "da" = some ⟨.scalar pointer, metadata⟩ := by
  rw [← List.take_append_drop 54 MainStatement.statements] at source
  obtain ⟨before, _, source⟩ := split read [] final _ _ source
  cases source with
  | next step tail =>
    cases step with
    | let_ _ evaluated =>
      cases evaluated with
      | mul _ _ =>
        exact ⟨_, _, (selected_keep read _ final tail).trans (lookup_self ..)⟩
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Bound main execution supplies the selected DA reads and decoder success in the actual final hash caller. -/
theorem selected_of_bound (read : K → Option E) (input : PublicInput) (map : FrameMap)
    (bound : ProgramValidation.BoundMain Pinned.source read input map) :
    ∃ final caller pointer metadata a b digest, map.Represents final read 1 ∧
      lookup final "da" = some ⟨.scalar pointer, metadata⟩ ∧
      lookup caller "da" = some ⟨.scalar pointer, metadata⟩ ∧
      Invoke Pinned.source read caller "statement_digest"
        (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther)
        [.scalar input.word0, .scalar input.word1] ∧
      readField read pointer = some a ∧ readField read (pointer * ofK g) = some b ∧
      IsCanonical128 a ∧ IsCanonical128 b ∧ cellsDigest #[a, b] 0 = .ok digest := by
  obtain ⟨main, body, line, final, found, _, _, sourceBody, source, represented, first, second⟩ := bound
  have expected : Pinned.source.function "main" = some Pinned.function118 := by rfl
  have mainSame := Option.some.inj (found.symm.trans expected)
  have exactBody := (congrArg Func.body mainSame).symm.trans sourceBody
  have same := List.append_inj_left' (exactBody.symm.trans MainStatement.main_body) (by rfl)
  rw [same] at source
  obtain ⟨pointer, metadata, retained⟩ := selected_binding read final source
  obtain ⟨caller, invoked, preserved⟩ := MainOutput.caller_output read input final first second source
  have current := (preserved "da" (by decide) (by decide) (by decide)).trans retained
  obtain ⟨a, b, digest, read0, read1, canonical0, canonical1, decoded⟩ := caller_reads read caller pointer metadata _ current invoked
  exact ⟨final, caller, pointer, metadata, a, b, digest, represented, retained, current,
    invoked, read0, read1, canonical0, canonical1, decoded⟩

/-- The direct DA arm executes the original verifier call and hashes its four actual result cells. -/
def direct : List Stmt :=
  [.letTuple 4519 ["root_0", "root_1", "z_0", "z_1"] "da_verify" [.var "g_squares"],
   .call 4520 "keccak" [.listLit [.var "root_0", .var "root_1"],
     .listLit [.var "z_0", .var "z_1"], .slice (.var "own_da") (.lit 0) (.lit 2)]]

/-- A direct DA result decodes its root and exact challenge and matches the actual stored native digest. -/
def DirectAt (read : K → Option E) (pointer : E) (result : List Value) : Prop :=
  ∃ word high a b root d0 d1, IsInK high ∧
    result = [.scalar a, .scalar b, .scalar (FsPacking.low word high), .scalar high] ∧
    cellsDigest #[a, b] 0 = .ok root ∧
    (FsPacking.low word high).limb 2 = 0 ∧ high.limb 1 = 0 ∧ high.limb 2 = 0 ∧
    E.ofLimbs ((FsPacking.low word high).limb 0) ((FsPacking.low word high).limb 1) (high.limb 0) = word ∧
    readField read pointer = some d0 ∧ readField read (pointer * ofK g) = some d1 ∧
    [d0, d1] = Commit.digestScalars (daDigest (.some ⟨root, word⟩))

/-- The actual direct arm's verifier invocation and hash consumer jointly discharge the DA encoding guards. -/
theorem direct_reads (read : K → Option E) (env : Env) (pointer : E) (out : Outcome)
    (own : lookup env "own_da" = some ⟨.scalar pointer, none⟩)
    (source : Block Pinned.source read env direct out) :
    ∃ after result, out = .next after ∧
      Invoke Pinned.source read env "da_verify" [.var "g_squares"] result ∧ DirectAt read pointer result := by
  cases source with
  | returned step => cases step
  | next step tail =>
    cases step with
    | tuple invoked _ bindings =>
      obtain ⟨word, high, a, b, inside, resultEq⟩ := DaPacking.invoke_packed read env (.var "g_squares") _ invoked
      cases resultEq
      cases bindings with
      | cons bindings =>
        cases bindings with
        | cons bindings =>
          cases bindings with
          | cons bindings =>
            cases bindings with
            | cons bindings =>
              cases bindings
              let current := bind (bind (bind (bind env "root_0" (.scalar a) none)
                "root_1" (.scalar b) none) "z_0" (.scalar (FsPacking.low word high)) none) "z_1" (.scalar high) none
              have pointerNow : lookup current "own_da" = some ⟨.scalar pointer, none⟩ :=
                (lookup_other _ "z_1" "own_da" _ _ (by decide)).trans
                  ((lookup_other _ "z_0" "own_da" _ _ (by decide)).trans
                    ((lookup_other _ "root_1" "own_da" _ _ (by decide)).trans
                      ((lookup_other _ "root_0" "own_da" _ _ (by decide)).trans own)))
              have root0 : lookup current "root_0" = some ⟨.scalar a, none⟩ :=
                (lookup_other _ "z_1" "root_0" _ _ (by decide)).trans
                  ((lookup_other _ "z_0" "root_0" _ _ (by decide)).trans
                    ((lookup_other _ "root_1" "root_0" _ _ (by decide)).trans (lookup_self ..)))
              have root1 : lookup current "root_1" = some ⟨.scalar b, none⟩ :=
                (lookup_other _ "z_1" "root_1" _ _ (by decide)).trans
                  ((lookup_other _ "z_0" "root_1" _ _ (by decide)).trans (lookup_self ..))
              have low : lookup current "z_0" = some ⟨.scalar (FsPacking.low word high), none⟩ :=
                (lookup_other _ "z_1" "z_0" _ _ (by decide)).trans (lookup_self ..)
              have top : lookup current "z_1" = some ⟨.scalar high, none⟩ := lookup_self ..
              have consumer := fun result actual => packed_call read current pointer a b word high result inside
                pointerNow root0 root1 low top actual
              cases tail with
              | returned step =>
                obtain ⟨_, _, _, impossible, _⟩ := consumer _ step
                cases impossible
              | next step tail =>
                obtain ⟨root, d0, d1, same, decoded, lowZero, highOne, highTwo, rebuilt, read0, read1, digest⟩ := consumer _ step
                cases same
                cases tail
                exact ⟨current, _, rfl, invoked, word, high, a, b, root, d0, d1,
                  inside, rfl, decoded, lowZero, highOne, highTwo, rebuilt, read0, read1, digest⟩

/-- Main's original DA branch compares its asserted direct flag with the generator. -/
def branch : Stmt := .if_ 4518 true (.var "n_direct_da_g") .gen direct noDirect false

/-- The branch is exactly statement forty-three of the original main body. -/
theorem branch_eq : Pinned.function118.body[43]? = some branch := by rfl

/-- Generator one is distinct from the multiplicative identity in the scalar embedding. -/
private theorem one_ne_generator : (1 : E) ≠ ofK g := by
  intro equal
  have powers : gpow 0 = gpow 1 := ofK_injective equal
  exact Nat.zero_ne_one (gpow_injOn (by decide : 0 < 2 ^ 64 - 1)
    (by decide : 1 < 2 ^ 64 - 1) powers)

/-- Either actually selected DA arm falls through and supplies its exact direct-result or zero-cell facts. -/
private theorem arm_reads (read : K → Option E) (env : Env) (pointer : E) (nd : Nat) (bound : nd < 2)
    (x y : E) (out : Outcome)
    (flag : lookup env "n_direct_da_g" = some ⟨.scalar (ofK (gpow nd)), none⟩)
    (own : lookup env "own_da" = some ⟨.scalar pointer, none⟩)
    (left : Eval Pinned.source read env (.var "n_direct_da_g") (.scalar x))
    (right : Eval Pinned.source read env .gen (.scalar y))
    (source : Block Pinned.source read env (if decide (x = y) == true then direct else noDirect) out) :
    ∃ after, out = .next after ∧
      (if nd = 1 then ∃ result, Invoke Pinned.source read env "da_verify" [.var "g_squares"] result ∧ DirectAt read pointer result
       else readField read pointer = some 0 ∧ readField read (pointer * ofK g) = some 0) := by
  cases Value.scalar.inj (variable_value _ _ _ _ _ _ flag left)
  have genValue : y = ofK g := by
    cases right with
    | gen => rfl
    | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h
  cases genValue
  by_cases one : nd = 1
  · subst nd
    change Block Pinned.source read env direct out at source
    obtain ⟨after, result, outcome, invoked, facts⟩ := direct_reads read env pointer out own source
    refine ⟨after, outcome, ?_⟩
    simp only [↓reduceIte]
    exact ⟨result, invoked, facts⟩
  · have zero : nd = 0 := by omega
    subst nd
    change Block Pinned.source read env (if decide ((1 : E) = ofK g) == true then direct else noDirect) out at source
    rw [show decide ((1 : E) = ofK g) = false from decide_eq_false_iff_not.mpr one_ne_generator] at source
    obtain ⟨outcome, reads⟩ := no_direct_reads read env pointer out own source
    exact ⟨env, outcome, by simpa only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte] using reads⟩

/-- Main's actual branch restores its outer environment and discharges the corresponding DA data guards. -/
theorem branch_reads (read : K → Option E) (env : Env) (pointer : E) (nd : Nat) (bound : nd < 2)
    (out : Outcome) (flag : lookup env "n_direct_da_g" = some ⟨.scalar (ofK (gpow nd)), none⟩)
    (own : lookup env "own_da" = some ⟨.scalar pointer, none⟩)
    (source : Dsl.Statement Pinned.source read env branch out) :
    out = .next env ∧
      (if nd = 1 then ∃ result, Invoke Pinned.source read env "da_verify" [.var "g_squares"] result ∧ DirectAt read pointer result
       else readField read pointer = some 0 ∧ readField read (pointer * ofK g) = some 0) := by
  cases source with
  | ifConst left _ _ =>
    simp only [integer, flag, Option.bind_some] at left
    cases left
  | ifRuntime _ left right selected =>
    obtain ⟨_, _, facts⟩ := arm_reads read env pointer nd bound _ _ _ flag own left right selected
    exact ⟨rfl, facts⟩
  | ifReturn _ left right selected =>
    obtain ⟨_, impossible, _⟩ := arm_reads read env pointer nd bound _ _ _ flag own left right selected
    cases impossible

/-- All statements after the direct-flag assertion preserve that exact original binding. -/
private theorem flag_keep (read : K → Option E) :
    ∀ env final, Block Pinned.source read env (MainStatement.statements.drop 18) (.next final) →
      lookup final "n_direct_da_g" = lookup env "n_direct_da_g" := by
  dsimp only [MainStatement.statements, Pinned.function118, Array.toList, List.take, List.drop]
  repeat' first
    | apply cons_keep
    | exact nil_keep read "n_direct_da_g"
    | (apply let_keep; decide)
    | (apply tuple_keep; decide)
    | (apply hint_keep; decide)
    | apply for_keep
    | apply if_keep
    | (apply unroll_stmt_keep; intro i; dsimp only [substituteBlock, Stmt.substitute, Stmt.binds])
    | (intro env final source; cases source; all_goals rfl)

/-- A successful bounded assertion leaves its continuation in the same source environment. -/
private theorem assert_tail (read : K → Option E) (env : Env) (line : Nat) (expr : Expr)
    (bound : Nat) (rest : List Stmt) (final : Env)
    (source : Block Pinned.source read env (.assertLt line expr (.const bound) :: rest) (.next final)) :
    Block Pinned.source read env rest (.next final) := by
  cases source with
  | next step tail => cases step; exact tail

/-- Main's actual flag load and assertion supply a zero-or-one exponent with its original runtime metadata. -/
theorem flag_of_block (read : K → Option E) (final : Env)
    (source : Block Pinned.source read [] MainStatement.statements (.next final)) :
    ∃ nd, nd < 2 ∧ lookup final "n_direct_da_g" = some ⟨.scalar (ofK (gpow nd)), none⟩ := by
  rw [← List.take_append_drop 9 MainStatement.statements] at source
  obtain ⟨before, _, source⟩ := split read [] final _ _ source
  cases source with
  | next step tail =>
    cases step with
    | let_ _ _ =>
      have tail := assert_tail read _ 4433 _ 65536 _ final tail
      have tail := assert_tail read _ 4434 _ 65536 _ final tail
      have tail := assert_tail read _ 4435 _ 65536 _ final tail
      have tail := assert_tail read _ 4436 _ 65536 _ final tail
      have tail := assert_tail read _ 4437 _ 65536 _ final tail
      have tail := assert_tail read _ 4438 _ 65536 _ final tail
      have tail := assert_tail read _ 4439 _ 17 _ final tail
      cases tail with
      | next assertion tail =>
        cases assertion with
        | assertLt evaluated bound =>
          have same := variable_value _ _ _ _ _ _ (lookup_self ..) evaluated
          cases same
          exact ⟨_, bound, (flag_keep read _ final tail).trans (lookup_self ..)⟩

/-- Main's suffix preserves the exact `n_direct_da_g` binding. -/
private theorem later_flag_keep (read : K → Option E) :
    ∀ env final, Block Pinned.source read env (MainStatement.statements.drop 43) (.next final) →
      lookup final "n_direct_da_g" = lookup env "n_direct_da_g" := by
  dsimp only [MainStatement.statements, Pinned.function118, Array.toList, List.take, List.drop]
  repeat' first
    | apply cons_keep
    | exact nil_keep read "n_direct_da_g"
    | (apply let_keep; decide)
    | (apply tuple_keep; decide)
    | (apply hint_keep; decide)
    | apply for_keep
    | apply if_keep
    | (apply unroll_stmt_keep; intro i; dsimp only [substituteBlock, Stmt.substitute, Stmt.binds])
    | (intro env final source; cases source; all_goals rfl)

/-- Main's suffix preserves the exact `own_da` binding. -/
private theorem own_keep (read : K → Option E) :
    ∀ env final, Block Pinned.source read env (MainStatement.statements.drop 44) (.next final) →
      lookup final "own_da" = lookup env "own_da" := by
  dsimp only [MainStatement.statements, Pinned.function118, Array.toList, List.take, List.drop]
  repeat' first
    | apply cons_keep
    | exact nil_keep read "own_da"
    | (apply let_keep; decide)
    | (apply tuple_keep; decide)
    | (apply hint_keep; decide)
    | apply for_keep
    | apply if_keep
    | (apply unroll_stmt_keep; intro i; dsimp only [substituteBlock, Stmt.substitute, Stmt.binds])
    | (intro env final source; cases source; all_goals rfl)

/-- The actual DA digest-table allocation supplies its source scalar pointer. -/
private theorem table_tail (read : K → Option E) (env : Env) (rest : List Stmt) (final : Env)
    (source : Block Pinned.source read env
      (.let_ 4516 "da_digests" (.heapBufDyn (.pow (.mul (.var "n_children_g") .gen) (.lit 2))) :: rest) (.next final)) :
    ∃ pointer, Block Pinned.source read (bind env "da_digests" (.scalar pointer) none) rest (.next final) := by
  cases source with
  | next step tail =>
    cases step with
    | let_ _ evaluated =>
      cases evaluated with
      | heapDyn _ => exact ⟨_, tail⟩
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- The actual own-DA assignment supplies its scalar pointer with runtime metadata. -/
private theorem own_tail (read : K → Option E) (env : Env) (base : E) (rest : List Stmt) (final : Env)
    (table : lookup env "da_digests" = some ⟨.scalar base, none⟩)
    (source : Block Pinned.source read env
      (.let_ 4517 "own_da" (.mul (.var "da_digests") (.pow (.var "n_children_g") (.lit 2))) :: rest) (.next final)) :
    ∃ pointer, Block Pinned.source read (bind env "own_da" (.scalar pointer) none) rest (.next final) := by
  cases source with
  | next step tail =>
    cases step with
    | let_ _ evaluated =>
      cases evaluated with
      | mul _ _ =>
        have runtime : bindingInteger Pinned.source env
            (.mul (.var "da_digests") (.pow (.var "n_children_g") (.lit 2))) = none := by
          simp only [bindingInteger, integer, table, Option.bind_some]
          rfl
        rw [runtime] at tail
        exact ⟨_, tail⟩
      | intOnly _ shape => obtain ⟨_, _, h | h | h⟩ := shape <;> cases h

/-- Complete actual main execution supplies its asserted flag and the corresponding own-DA buffer facts. -/
theorem own_of_block (read : K → Option E) (final : Env)
    (source : Block Pinned.source read [] MainStatement.statements (.next final)) :
    ∃ caller pointer nd, nd < 2 ∧
      lookup final "n_direct_da_g" = some ⟨.scalar (ofK (gpow nd)), none⟩ ∧
      lookup final "own_da" = some ⟨.scalar pointer, none⟩ ∧
      (if nd = 1 then ∃ result, Invoke Pinned.source read caller "da_verify" [.var "g_squares"] result ∧ DirectAt read pointer result
       else readField read pointer = some 0 ∧ readField read (pointer * ofK g) = some 0) := by
  obtain ⟨nd, bound, flag⟩ := flag_of_block read final source
  rw [← List.take_append_drop 41 MainStatement.statements] at source
  obtain ⟨before, _, source⟩ := split read [] final _ _ source
  obtain ⟨base, source⟩ := table_tail read before _ final source
  let allocated := bind before "da_digests" (.scalar base) none
  obtain ⟨pointer, source⟩ := own_tail read allocated base _ final (lookup_self ..) source
  let current := bind allocated "own_da" (.scalar pointer) none
  have flagNow := (later_flag_keep read current final source).symm.trans flag
  cases source with
  | next step tail =>
    obtain ⟨same, facts⟩ := branch_reads read current pointer nd bound _ flagNow (lookup_self ..) step
    cases Outcome.next.inj same
    exact ⟨current, pointer, nd, bound, flag, (own_keep read current final tail).trans (lookup_self ..), facts⟩

/-- Bound main execution proves its own-DA arm and the canonical selected digest consumed by the actual final hash. -/
theorem of_bound (read : K → Option E) (input : PublicInput) (map : FrameMap)
    (bound : ProgramValidation.BoundMain Pinned.source read input map) :
    ∃ final caller directCaller own nd pointer metadata a b digest,
      map.Represents final read 1 ∧ nd < 2 ∧
      lookup final "n_direct_da_g" = some ⟨.scalar (ofK (gpow nd)), none⟩ ∧
      lookup final "own_da" = some ⟨.scalar own, none⟩ ∧
      (if nd = 1 then ∃ result, Invoke Pinned.source read directCaller "da_verify" [.var "g_squares"] result ∧ DirectAt read own result
       else readField read own = some 0 ∧ readField read (own * ofK g) = some 0) ∧
      lookup final "da" = some ⟨.scalar pointer, metadata⟩ ∧
      lookup caller "da" = some ⟨.scalar pointer, metadata⟩ ∧
      Invoke Pinned.source read caller "statement_digest"
        (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther)
        [.scalar input.word0, .scalar input.word1] ∧
      readField read pointer = some a ∧ readField read (pointer * ofK g) = some b ∧
      IsCanonical128 a ∧ IsCanonical128 b ∧ cellsDigest #[a, b] 0 = .ok digest := by
  obtain ⟨main, body, line, final, found, _, _, sourceBody, source, represented, first, second⟩ := bound
  have expected : Pinned.source.function "main" = some Pinned.function118 := by rfl
  have mainSame := Option.some.inj (found.symm.trans expected)
  have exactBody := (congrArg Func.body mainSame).symm.trans sourceBody
  have same := List.append_inj_left' (exactBody.symm.trans MainStatement.main_body) (by rfl)
  rw [same] at source
  obtain ⟨directCaller, own, nd, ndBound, flag, ownBinding, ownFacts⟩ := own_of_block read final source
  obtain ⟨pointer, metadata, retained⟩ := selected_binding read final source
  obtain ⟨caller, invoked, preserved⟩ := MainOutput.caller_output read input final first second source
  have current := (preserved "da" (by decide) (by decide) (by decide)).trans retained
  obtain ⟨a, b, digest, read0, read1, canonical0, canonical1, decoded⟩ := caller_reads read caller pointer metadata _ current invoked
  exact ⟨final, caller, directCaller, own, nd, pointer, metadata, a, b, digest, represented, ndBound,
    flag, ownBinding, ownFacts, retained, current, invoked, read0, read1, canonical0, canonical1, decoded⟩

end LeanVmSecurity.Recursion.GuestReader.MainDa
