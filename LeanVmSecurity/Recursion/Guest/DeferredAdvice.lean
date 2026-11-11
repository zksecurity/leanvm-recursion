/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.StatementPacking
public import LeanVmSecurity.Recursion.Guest.Addressing
public import LeanVmSecurity.Recursion.Guest.MainOutput

/-! The statement helper's actual full-width reads supply the carried-claim reader's addressability. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.DeferredAdvice
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- An actual source heap access resolves the identical product address in the theorem-facing reader. -/
theorem cellAt_of_access {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : E) (offset : Nat) (value : E)
    (baseField : IsInK (pointer * ofK (gpow offset)))
    (accessed : image.read ((pointer * ofK (gpow offset)).limb 0) = some value) :
    (Memory.mk (imageBytes image) κ).cellAt pointer offset = .ok value := by
  obtain ⟨i, address, cell⟩ := (MemImage.read_eq_some_iff small image).mp accessed
  rw [← cell]
  apply memory_cellAt_of_address image small
  exact (ofLimbs_of_isInK baseField).symm.trans
    ((ofK_eq_ofLimbs _).symm.trans (congrArg ofK address))

/-- Any successful source access excludes the totalized null-pointer value. -/
theorem pointer_ne_zero {κ : Nat} (image : MemImage κ) (small : κ < 64)
    (pointer : E) (offset : Nat) (value : E)
    (accessed : image.read ((pointer * ofK (gpow offset)).limb 0) = some value) : pointer ≠ 0 := by
  intro zero
  rw [zero, zero_mul, limb_zero] at accessed
  obtain ⟨i, address, _⟩ := (MemImage.read_eq_some_iff small image).mp accessed
  exact gpow_ne_zero i.val address.symm

/-- A nonzero represented scalar cannot be supplied by an unread location's default value. -/
theorem scalar_accessed (read : K → Option E) (fp : K) (map : FrameMap) (env : Env)
    (name : String) (offset : Nat) (value : E)
    (represented : map.Represents env read fp)
    (located : map.lookup name = some ⟨none, .scalar offset⟩)
    (found : lookup env name = some ⟨.scalar value, none⟩) (nonzero : value ≠ 0) :
    read (fp * gpow offset) = some value := by
  have same := represented name
  rw [located, found] at same
  cases actual : read (fp * gpow offset) with
  | none =>
    simp only [Option.map_some, Compiler.FrameBinding.total, Compiler.Location.eval,
      Compiler.Location.defaultValue, actual, Option.map_none, Option.getD_none,
      Option.some.injEq, Binding.mk.injEq, Value.scalar.injEq] at same
    exact (nonzero same.1).elim
  | some selected =>
    simp only [Option.map_some, Compiler.FrameBinding.total, Compiler.Location.eval,
      actual, Option.map_some, Option.getD_some, Option.some.injEq, Binding.mk.injEq,
      Value.scalar.injEq] at same
    exact congrArg some same.1.symm

/-- Successful pointwise reader accesses materialize the exact finite array. -/
theorem cellsAt_ofFn (memory : Memory) (pointer : E) (start count : Nat) (values : Fin count → E)
    (accessed : ∀ i, memory.cellAt pointer (start + i.val) = .ok (values i)) :
    memory.cellsAt pointer start count = .ok (Array.ofFn values) := by
  have range : Array.range count = (Array.ofFn (fun i : Fin count => i)).map Fin.val := by
    ext i bound <;> simp
  unfold Memory.cellsAt
  rw [range, Array.mapM_map]
  change (Array.ofFn (fun i : Fin count => i)).mapM (fun i => memory.cellAt pointer (start + i.val)) = _
  have reads : (fun i : Fin count => memory.cellAt pointer (start + i.val)) = (fun i => Except.ok (values i)) :=
    funext accessed
  rw [reads]
  calc
    _ = Except.ok ((Array.ofFn (fun i : Fin count => i)).map values) := by
      simpa only [pure, Except.pure] using
        (Array.mapM_pure (m := Except String) (xs := Array.ofFn (fun i : Fin count => i)) (f := values))
    _ = _ := by congr 1; ext i bound <;> simp

/-- The twelve actual pairs retain the original even/odd order of all twenty-four deferred words. -/
def values (pairs : Fin 12 → E × E) (i : Fin 24) : E :=
  let pair := pairs ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then pair.1 else pair.2

/-- The source packing reads discharge every carried-claim access, without resolving the allocation origin. -/
theorem pairs_cells {κ : Nat} (image : MemImage κ) (small : κ < 64) (base : K)
    (deferred : E) (pairs : Fin 12 → E × E)
    (actual : ∀ p, StatementPacking.PairAt image.read base deferred p.val (pairs p).1 (pairs p).2) :
    (Memory.mk (imageBytes image) κ).cellsAt deferred 0 24 = .ok (Array.ofFn (values pairs)) := by
  apply cellsAt_ofFn
  intro i
  let p : Fin 12 := ⟨i.val / 2, by omega⟩
  have facts := actual p
  by_cases even : i.val % 2 = 0
  · have same : 2 * p.val = i.val := by dsimp only [p]; omega
    have read := cellAt_of_access image small deferred (2 * p.val) _ facts.firstAddress facts.firstRead
    simpa only [values, even, ↓reduceIte, Nat.zero_add, same] using read
  · have same : 2 * p.val + 1 = i.val := by dsimp only [p]; omega
    have read := cellAt_of_access image small deferred (2 * p.val + 1) _ facts.secondAddress facts.secondRead
    simpa only [values, even, ↓reduceIte, Nat.zero_add, same] using read

/-- Original statement-helper execution guarantees successful full-width carried-claim decoding. -/
theorem body_claim (setup : Setup) (dimension : setup.variables = 23)
    {κ : Nat} (image : MemImage κ) (small : κ < 64) (env : Env) (deferred : E) (out : Outcome)
    (pointer : lookup env "defer" = some ⟨.scalar deferred, none⟩)
    (checked : Block Pinned.source image.read env Pinned.function97.body out) :
    ∃ claim, readClaimAt setup (Memory.mk (imageBytes image) κ) deferred = .ok claim := by
  obtain ⟨base, pairs, actual⟩ := StatementPacking.body_pairs image.read env deferred out pointer checked
  have reads : (Memory.mk (imageBytes image) κ).cellsAt deferred 0 (setup.variables + 1) =
      .ok (Array.ofFn (values pairs)) := by
    rw [dimension]
    exact pairs_cells image small base deferred pairs actual
  unfold readClaimAt
  rw [reads]
  exact ⟨_, rfl⟩

/-- The actual statement-digest invocation supplies the carried reader's complete demanded allocation. -/
theorem invoke_claim (setup : Setup) (dimension : setup.variables = 23)
    {κ : Nat} (image : MemImage κ) (small : κ < 64) (caller : Env)
    (header : Fin 8 → Expr) (deferredExpr : Expr) (deferred : E) (result : List Value)
    (pointer : ∀ value, Eval Pinned.source image.read caller deferredExpr value → value = .scalar deferred)
    (checked : Invoke Pinned.source image.read caller "statement_digest"
      (List.ofFn header ++ [deferredExpr]) result) :
    ∃ claim, readClaimAt setup (Memory.mk (imageBytes image) κ) deferred = .ok claim := by
  obtain ⟨base, pairs, actual⟩ := StatementPacking.invoke_pairs image.read caller header deferredExpr deferred result pointer checked
  have reads : (Memory.mk (imageBytes image) κ).cellsAt deferred 0 (setup.variables + 1) =
      .ok (Array.ofFn (values pairs)) := by
    rw [dimension]
    exact pairs_cells image small base deferred pairs actual
  unfold readClaimAt
  rw [reads]
  exact ⟨_, rfl⟩

/-- The eight original header expressions precede the actual deferred-pointer argument. -/
def header : Fin 8 → Expr := ![.var "seed_0", .var "seed_1", .var "xd_0", .var "xd_1",
  .var "sd_0", .var "sd_1", .index (.var "da") (.lit 1), .index (.var "da") .gen]

/-- Main's original final invocation reads the same deferred pointer retained by its checked frame map. -/
theorem bound_claim (setup : Setup) (dimension : setup.variables = 23)
    {κ : Nat} (image : MemImage κ) (small : κ < 64) (input : PublicInput) (map : FrameMap)
    (offset : Fin (2 ^ κ)) (located : map.lookup "defer_stmt" = some ⟨none, .scalar offset.val⟩)
    (bound : ProgramValidation.BoundMain Pinned.source image.read input map) :
    ∃ deferred claim, image.read (gpow offset.val) = some deferred ∧
      (Memory.mk (imageBytes image) κ).cell offset.val = .ok deferred ∧
      readClaimAt setup (Memory.mk (imageBytes image) κ) deferred = .ok claim := by
  obtain ⟨final, caller, represented, invoked, preserved⟩ := MainOutput.of_bound image.read input map bound
  let deferred := (image.read (gpow offset.val)).getD 0
  have finalPointer : lookup final "defer_stmt" = some ⟨.scalar deferred, none⟩ := by
    rw [represented "defer_stmt", located]
    cases actual : image.read (gpow offset.val) <;>
      simp only [Option.map_some, Compiler.FrameBinding.total, Compiler.Location.eval,
        Compiler.Location.defaultValue, one_mul, actual, Option.map_none, Option.map_some,
        Option.getD_none, Option.getD_some, deferred]
  have callerPointer : lookup caller "defer_stmt" = some ⟨.scalar deferred, none⟩ :=
    (preserved "defer_stmt" (by decide) (by decide) (by decide)).trans finalPointer
  have arguments : (.var "seed_0" :: .var "seed_1" :: List.ofFn MainStatement.digestOther) =
      List.ofFn header ++ [.var "defer_stmt"] := by rfl
  rw [arguments] at invoked
  have identifies : ∀ value, Eval Pinned.source image.read caller (.var "defer_stmt") value →
      value = .scalar deferred := fun value evaluated => variable_value _ _ _ _ _ _ callerPointer evaluated
  obtain ⟨base, pairs, actual⟩ := StatementPacking.invoke_pairs image.read caller header
    (.var "defer_stmt") deferred _ identifies invoked
  have nonzero := pointer_ne_zero image small deferred 0 _ (actual 0).firstRead
  have readPointer := scalar_accessed image.read 1 map final "defer_stmt" offset.val deferred
    represented located finalPointer nonzero
  rw [one_mul] at readPointer
  have cell := memory_cell_imageBytes image offset
  have same : image offset = deferred := Option.some.inj
    ((MemImage.read_gpow small image offset).symm.trans readPointer)
  rw [same] at cell
  obtain ⟨claim, decoded⟩ := invoke_claim setup dimension image small caller header
    (.var "defer_stmt") deferred _ identifies invoked
  exact ⟨deferred, claim, readPointer, cell, decoded⟩

/-- A valid execution's mandatory memory range contains the exact deployed deferred-pointer cell. -/
theorem of_valid_bound (setup : Setup) (dimension : setup.variables = 23) (prog : Program)
    (input : PublicInput) (trace : Trace prog) (valid : ValidExecution prog input trace)
    (map : FrameMap)
    (located : map.lookup "defer_stmt" = some ⟨none, .scalar GuestLayout.deferredOffset⟩)
    (bound : ProgramValidation.BoundMain Pinned.source trace.image.read input map) :
    ∃ deferred claim, trace.image.read (gpow GuestLayout.deferredOffset) = some deferred ∧
      (Memory.mk (imageBytes trace.image) trace.κ).cell GuestLayout.deferredOffset = .ok deferred ∧
      readClaimAt setup (Memory.mk (imageBytes trace.image) trace.κ) deferred = .ok claim := by
  have small : trace.κ < 64 := lt_of_le_of_lt valid.1.2.1 (by decide)
  have lower := Nat.pow_le_pow_right (by decide : 1 ≤ 2) valid.1.1
  have fixed : GuestLayout.deferredOffset < 2 ^ minLogMem := by decide
  exact bound_claim setup dimension trace.image small input map ⟨GuestLayout.deferredOffset,
    lt_of_lt_of_le fixed lower⟩ located bound

end LeanVmSecurity.Recursion.GuestReader.DeferredAdvice
