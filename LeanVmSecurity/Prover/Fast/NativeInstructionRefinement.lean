/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeMemoryRefinement

/-! Instruction simulation over the canonical packed-memory interpretation. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- Interpret the native register coordinates in the ISA field. -/
def Registers.view (registers : Registers) : Regs K :=
  ⟨registers.pc.toField, registers.fp.toField⟩

/-- The PC projection retains the exact base-field coordinate. -/
@[simp] theorem Registers.view_pc (registers : Registers) : registers.view.pc = registers.pc.toField := rfl

/-- The frame projection retains the exact base-field coordinate. -/
@[simp] theorem Registers.view_fp (registers : Registers) : registers.view.fp = registers.fp.toField := rfl

/-- Interpret an instruction result, retaining its ordered memory-access indices. -/
def resultView (memoryLog : Nat) (result : WordMemory n × Array Nat × Registers) :
    Memory × Array Nat × Regs K :=
  (memoryView memoryLog result.1, result.2.1, result.2.2.view)

/-- Scalar successor registers agree with the ISA's ordinary next-state operation. -/
@[simp] theorem Registers.view_next (registers : Registers) :
    (Registers.mk ⟨Word.xtime registers.pc.val⟩ registers.fp).view = registers.view.next := by
  simp only [Registers.view, Regs.next, Word.toField_xtime]
  rfl

/-- The exception monad's throw operation retains the exact error constructor. -/
@[simp] theorem throw_eq_error {α : Type} (error : Error) :
    (throw error : Except Error α) = .error error := rfl

/-- Mapping a successful result applies only its interpretation. -/
@[simp] theorem map_ok {α β : Type} (value : α) (view : α → β) :
    (Except.ok value : Except Error α).map view = .ok (view value) := rfl

/-- Mapping a failed result preserves its exact rejection reason. -/
@[simp] theorem map_error {α β : Type} (error : Error) (view : α → β) :
    (Except.error error : Except Error α).map view = .error error := rfl

/-- SET has the exact reference behavior, including checked resolution and deferred propagation. -/
theorem perform_setConstant_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (registers : Registers) (offset : Word) (value : WordExt3) :
    (perform book memory registers none (.setConstant offset value)).map (resultView memoryLog) =
      Prover.perform (memoryView memoryLog memory) registers.view (WordInstr.view (.setConstant offset value)) := by
  simp only [perform, Prover.perform, WordInstr.view, Registers.view_fp, ← addressProduct_eq,
    ← resolve_memoryView memoryLog hf bound book built, map_bind,
    ← write_memoryView, bind_map]
  apply congrArg (fun f => resolve book (addressProduct registers.fp offset) >>= f)
  funext i
  apply congrArg (fun f => memory.write i value >>= f)
  funext next
  simp only [pure, Except.pure, map_ok, resultView, Registers.view_next]

/-- DEREF has the exact reference behavior for cells, saved PCs and saved frame pointers. -/
theorem perform_deref_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (registers : Registers) (a b c : Word) (mode : DerefMode) :
    (perform book memory registers none (.deref a b c mode)).map (resultView memoryLog) =
      Prover.perform (memoryView memoryLog memory) registers.view (WordInstr.view (.deref a b c mode)) := by
  simp only [perform, Prover.perform, WordInstr.view, Registers.view_fp, ← addressProduct_eq,
    ← resolve_memoryView memoryLog hf bound book built, map_bind,
    ← read_memoryView, bind_map]
  apply congrArg (fun f => resolve book (addressProduct registers.fp a) >>= f)
  funext i
  simp only [← requireWord_eq, bind_map]
  apply congrArg (fun f => memory.read i >>= f)
  funext value
  apply congrArg (fun f => requireWord value >>= f)
  funext pointer
  simp only [← addressProduct_eq, ← resolve_memoryView memoryLog hf bound book built]
  apply congrArg (fun f => resolve book (addressProduct pointer b) >>= f)
  funext j
  apply congrArg (fun f => resolve book (addressProduct registers.fp c) >>= f)
  funext k
  cases mode <;>
    simp only [Registers.view_pc, map_bind, ← equate_memoryView, ← base_eq, ← Word.toField_mulMasked,
      ← WordBook.power_build _ hf book built 2, ← write_memoryView, bind_map]
  all_goals
    apply congrArg (fun f => _ >>= f)
    funext next
    simp only [pure, Except.pure, map_ok, resultView, Registers.view_next]

/-- Interpreted word arrays have the same default-zero indexed reads. -/
theorem word_get!_map (words : Array Word) (i : Nat) :
    (words.map Word.toField)[i]! = words[i]!.toField := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases words[i]? <;> rfl

/-- JUMP agrees with the reference for either branch and for every rejected input. -/
theorem perform_jump_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (registers : Registers) (a b c : Word) :
    (perform book memory registers none (.jump a b c)).map (resultView memoryLog) =
      Prover.perform (memoryView memoryLog memory) registers.view (WordInstr.view (.jump a b c)) := by
  simp only [perform, Prover.perform, WordInstr.view, Registers.view_fp]
  have addresses : #[registers.fp.toField * a.toField, registers.fp.toField * b.toField,
      registers.fp.toField * c.toField] =
      (#[addressProduct registers.fp a, addressProduct registers.fp b,
        addressProduct registers.fp c].map Word.toField) := by
    rw [show #[addressProduct registers.fp a, addressProduct registers.fp b,
      addressProduct registers.fp c] = [addressProduct registers.fp a,
      addressProduct registers.fp b, addressProduct registers.fp c].toArray from rfl, List.map_toArray]
    simp only [List.map_cons, List.map_nil, addressProduct_eq]
  rw [addresses, ← resolveAll_memoryView memoryLog hf bound book built memory]
  simp only [map_bind, ← readAll_memoryView, bind_map]
  apply congrArg (fun f => resolveAll book #[addressProduct registers.fp a,
    addressProduct registers.fp b, addressProduct registers.fp c] >>= f)
  funext cells
  simp only [← requireWords_eq, bind_map]
  apply congrArg (fun f => readAll memory cells >>= f)
  funext words
  apply congrArg (fun f => words.mapM requireWord >>= f)
  funext values
  simp only [pure, Except.pure, map_ok, resultView, word_get!_map, word_zero_iff]
  split
  · exact congrArg (fun r => Except.ok (memoryView memoryLog memory, cells, r))
      (Registers.view_next registers)
  · rfl

/-- Resolution of three operands has the same left-to-right error precedence as scalar dispatch. -/
theorem resolve_three (memory : Memory) (a b c : K) :
    Prover.resolveAll memory #[a, b, c] = (do
      let ia ← memory.resolve a
      let ib ← memory.resolve b
      let ic ← memory.resolve c
      pure #[ia, ib, ic]) := by
  simp only [Prover.resolveAll, Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc]
  simp only [Functor.map, Except.map]
  cases memory.resolve a <;> cases memory.resolve b <;> cases memory.resolve c <;> rfl

/-- Reading two operands preserves the scalar loop's left-to-right initialization checks. -/
theorem read_two (memory : Memory) (a b : Nat) :
    Prover.readAll memory #[a, b] = (do
      let va ← memory.read a
      let vb ← memory.read b
      pure #[va, vb]) := by
  simp only [Prover.readAll, Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc]
  simp only [Functor.map, Except.map]
  cases memory.read a <;> cases memory.read b <;> rfl

/-- Initialized XOR operands and every initialization failure agree with sequential specification reads. -/
theorem xorOperands_eq (memoryLog : Nat) (memory : WordMemory n) (registers : Registers)
    (a b c : Nat) (ha : a < n) (hb : b < n) :
    (do
      let (va, vb) ← match memory.peek a, memory.peek b with
        | some va, some vb => pure (va, vb)
        | _, _ => throw Error.uninitialized
      let next ← memory.write c (WordExt3.add va vb)
      pure (next, #[a, b, c], (Registers.mk ⟨Word.xtime registers.pc.val⟩ registers.fp)) :
        Except Error (WordMemory n × Array Nat × Registers)).map (resultView memoryLog) =
    (do
      let va ← (memoryView memoryLog memory).read a
      let vb ← (memoryView memoryLog memory).read b
      let next ← (memoryView memoryLog memory).write c (va + vb)
      pure (next, #[a, b, c], registers.view.next)) := by
  simp only [← read_memoryView, bind_map, ← WordExt3.toField_add,
    ← write_memoryView]
  rw [read_of_peek memory a ha, read_of_peek memory b hb]
  cases memory.peek a <;> cases memory.peek b <;>
    simp only [pure_bind, map_bind]
  all_goals first
    | rfl
    | apply congrArg (fun f => _ >>= f)
      funext next
      simp only [pure, Except.pure, map_ok, resultView, Registers.view_next]

/-- A valid SET operand cache preserves the complete native instruction result. -/
theorem perform_setConstant_cache (book : WordBook n) (memory : WordMemory n)
    (registers : Registers) (cached : Option (Array Nat)) (offset : Word) (value : WordExt3)
    (valid : (match cached with
      | some cells => pure cells[0]!
      | none => resolve book (addressProduct registers.fp offset)) =
        (resolve book (addressProduct registers.fp offset) : Except Error Nat)) :
    perform book memory registers cached (.setConstant offset value) =
      perform book memory registers none (.setConstant offset value) := by
  cases cached with
  | none => rfl
  | some cells =>
    change Except.ok cells[0]! = resolve book (addressProduct registers.fp offset) at valid
    simp only [perform]
    rw [← valid]
    rfl

/-- Continuations need agree only on successful results of their actual exception input. -/
theorem bind_congr_ok {α β : Type} (result : Except Error α) (f g : α → Except Error β)
    (agree : ∀ value, result = .ok value → f value = g value) :
    (result >>= f) = (result >>= g) := by
  cases found : result with
  | error error => rfl
  | ok value => exact agree value found

/-- XOR dispatch, initialized reads and packed stores agree with the complete specification instruction. -/
theorem perform_xor_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (registers : Registers) (a b c : Word) :
    (perform book memory registers none (.xor a b c)).map (resultView memoryLog) =
      Prover.perform (memoryView memoryLog memory) registers.view (WordInstr.view (.xor a b c)) := by
  simp only [perform, Prover.perform, WordInstr.view]
  unfold performArithmetic Prover.performArithmetic
  dsimp only
  rw [resolve_three]
  simp only [Registers.view_fp, ← addressProduct_eq,
    ← resolve_memoryView memoryLog hf bound book built, map_bind, bind_assoc, pure_bind]
  apply bind_congr_ok
  intro ia foundA
  apply bind_congr_ok
  intro ib foundB
  apply bind_congr_ok
  intro ic foundC
  change _ = (do
    let values ← Prover.readAll (memoryView memoryLog memory) #[ia, ib]
    let next ← (memoryView memoryLog memory).write ic (values[0]! + values[1]!)
    pure (next, #[ia, ib, ic], registers.view.next))
  rw [read_two]
  simp only [bind_assoc, pure_bind]
  have operands := xorOperands_eq memoryLog memory registers ia ib ic
    (resolve_bound book _ ia foundA) (resolve_bound book _ ib foundB)
  cases ha : memory.peek ia <;> cases hb : memory.peek ib <;>
    simpa only [ite_true, List.getElem!_toArray, List.getElem!_cons_zero,
      List.getElem!_cons_succ, ha, hb, bind, Except.bind, pure, Except.pure, throw_eq_error] using operands

end LeanVmSecurity.Prover.Fast.Native
