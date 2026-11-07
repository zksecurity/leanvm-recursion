/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeKeccakRefinement

/-! Checked frame-relative operand caches and their exact dispatch refinement. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- The static offsets eligible for frame-relative caching. -/
def operandOffsets : WordInstr → Option (Array Word)
  | .xor a b c | .mulNative a b c | .jump a b c => some #[a, b, c]
  | .setConstant offset _ => some #[offset]
  | _ => none

/-- The decoded operand cache contains only checked exponent indices. -/
def preparedOperands (book : WordBook n) (instruction : WordInstr) : Option (Array Nat) :=
  (operandOffsets instruction).bind (fun words => words.mapM book.lookup)

/-- Shift checked offsets by the retained frame index and reject out-of-range sums. -/
def shiftedOperands (n frame : Nat) (prepared : Option (Array Nat)) : Option (Array Nat) := do
  let operands ← prepared
  let cells := operands.map (frame + ·)
  if cells.all (fun i => decide (i < n)) then some cells else none

/-- Successful list lookup caches resolve to their checked frame-relative sums. -/
theorem resolve_cached_list (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book)
    (fp : Word) (frame : Nat) (frameFound : book.lookup fp = some frame)
    (offsets : List Word) (indices : List Nat) (found : offsets.mapM book.lookup = some indices)
    (bounded : ∀ i ∈ indices, frame + i < n) :
    offsets.mapM (fun offset => resolve book (addressProduct fp offset)) =
      .ok (indices.map (frame + ·)) := by
  induction offsets generalizing indices with
  | nil =>
    have equal : indices = [] := Option.some.inj found.symm
    subst indices
    rfl
  | cons offset offsets ih =>
    simp only [List.mapM_cons] at found ⊢
    cases first : book.lookup offset with
    | none => simp only [first, bind, Option.bind] at found; cases found
    | some index =>
      cases rest : offsets.mapM book.lookup with
      | none => simp only [first, rest, bind, Option.bind] at found; cases found
      | some tail =>
        simp only [first, rest, bind, Option.bind, pure, Option.some.injEq] at found
        subst indices
        have headBound := bounded index List.mem_cons_self
        have tailBound : ∀ i ∈ tail, frame + i < n := fun i hi =>
          bounded i (List.mem_cons_of_mem index hi)
        rw [cached_resolve n hf bound book built fp offset frame index frameFound first headBound,
          ih tail rest tailBound]
        rfl

/-- Successful array lookup caches resolve to their checked frame-relative sums. -/
theorem resolve_cached_array (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book)
    (fp : Word) (frame : Nat) (frameFound : book.lookup fp = some frame)
    (offsets : Array Word) (indices : Array Nat) (found : offsets.mapM book.lookup = some indices)
    (bounded : ∀ i ∈ indices.toList, frame + i < n) :
    resolveAll book (offsets.map (addressProduct fp)) = .ok (indices.map (frame + ·)) := by
  simp only [Array.mapM_eq_mapM_toList] at found
  cases scanned : offsets.toList.mapM book.lookup with
  | none => simp only [scanned, Functor.map, Option.map] at found; cases found
  | some list =>
    simp only [scanned, Functor.map, Option.map, Option.some.injEq] at found
    subst indices
    have bounds : ∀ i ∈ list, frame + i < n := by simpa only [List.toList_toArray] using bounded
    have resolved := resolve_cached_list hf bound book built fp frame frameFound offsets.toList list scanned bounds
    rw [resolveAll, Array.mapM_map]
    simp only [Array.mapM_eq_mapM_toList, Function.comp_def,
      resolved, Functor.map, Except.map, List.map_toArray]

/-- Every accepted shifted cache equals complete checked field-address resolution. -/
theorem shiftedOperands_sound (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book)
    (fp : Word) (frame : Nat) (frameFound : book.lookup fp = some frame)
    (offsets : Array Word) (cells : Array Nat)
    (accepted : shiftedOperands n frame (offsets.mapM book.lookup) = some cells) :
    resolveAll book (offsets.map (addressProduct fp)) = .ok cells := by
  unfold shiftedOperands at accepted
  cases scanned : offsets.mapM book.lookup with
  | none => simp only [scanned, bind, Option.bind] at accepted; cases accepted
  | some indices =>
    simp only [scanned, bind, Option.bind] at accepted
    split at accepted
    · next all =>
      cases accepted
      apply resolve_cached_array hf bound book built fp frame frameFound offsets indices scanned
      intro i hi
      have member : frame + i ∈ indices.map (frame + ·) := by
        apply Array.mem_map.mpr
        exact ⟨i, by simpa only [Array.mem_def] using hi, rfl⟩
      exact of_decide_eq_true ((Array.all_eq_true'.mp all) _ member)
    · cases accepted

/-- Decoded operand entries are precisely the checked static offsets of the decoded instruction. -/
theorem preparedOperands_decode (code : Executable) (book : WordBook n)
    (i : Fin (2 ^ code.program.logSize)) :
    (WordCode.decode code book).operands[i.val]?.join =
      preparedOperands book ((WordCode.decode code book).instructions[i.val]'(by
        simpa only [WordCode.instructions_size] using i.isLt)) := by
  simp only [WordCode.decode, Array.getElem?_map, Array.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.map_some, Option.join_some, Array.getElem_ofFn,
    preparedOperands, operandOffsets]
  rfl

/-- Resolving three native addresses has exactly the scalar dispatch order. -/
theorem resolve_three_native (book : WordBook n) (a b c : Word) :
    resolveAll book #[a, b, c] = (do
      let ia ← resolve book a
      let ib ← resolve book b
      let ic ← resolve book c
      pure #[ia, ib, ic]) := by
  simp only [resolveAll, Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
    pure_bind, bind_assoc, Functor.map, Except.map]
  cases resolve book a <;> cases resolve book b <;> cases resolve book c <;> rfl

/-- A cached arithmetic triple has exactly the full native lookup result. -/
theorem performArithmetic_cache (book : WordBook n) (memory : WordMemory n) (r : Registers)
    (isXor : Bool) (a b c : Word) (cells : Array Nat)
    (resolved : resolveAll book #[addressProduct r.fp a, addressProduct r.fp b, addressProduct r.fp c] = .ok cells) :
    performArithmetic book memory r (some cells) isXor a b c =
      performArithmetic book memory r none isXor a b c := by
  rw [resolve_three_native] at resolved
  cases first : resolve book (addressProduct r.fp a) with
  | error error => simp only [first, bind, Except.bind] at resolved; cases resolved
  | ok ia =>
    cases second : resolve book (addressProduct r.fp b) with
    | error error => simp only [first, second, bind, Except.bind] at resolved; cases resolved
    | ok ib =>
      cases third : resolve book (addressProduct r.fp c) with
      | error error => simp only [first, second, third, bind, Except.bind] at resolved; cases resolved
      | ok ic =>
        simp only [first, second, third, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at resolved
        subst cells
        simp only [performArithmetic, first, second, third, ok_bind, pure_bind]

/-- Mapping three static words preserves their operand order. -/
theorem map_three (f : Word → Word) (a b c : Word) : #[a, b, c].map f = #[f a, f b, f c] := by
  simp only [List.map_toArray, List.map_cons, List.map_nil]

/-- Resolving one native address retains the exact singleton access list. -/
theorem resolve_one_native (book : WordBook n) (a : Word) :
    resolveAll book #[a] = (do let i ← resolve book a; pure #[i]) := by
  simp only [resolveAll, Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil,
    pure_bind, Functor.map, Except.map]
  cases resolve book a <;> rfl

/-- Accepted relative arithmetic operands preserve complete uncached native dispatch. -/
theorem arithmetic_shiftedOperands (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book)
    (memory : WordMemory n) (r : Registers) (frame : Nat) (frameFound : book.lookup r.fp = some frame)
    (isXor : Bool) (a b c : Word) :
    performArithmetic book memory r (shiftedOperands n frame (#[a, b, c].mapM book.lookup)) isXor a b c =
      performArithmetic book memory r none isXor a b c := by
  cases accepted : shiftedOperands n frame (#[a, b, c].mapM book.lookup) with
  | none => rfl
  | some cells =>
    apply performArithmetic_cache
    have resolved := shiftedOperands_sound hf bound book built r.fp frame frameFound #[a, b, c] cells accepted
    simpa only [map_three] using resolved

/-- Every prepared and bounds-checked operand cache preserves the full native instruction result. -/
theorem perform_prepared_cache (hf : 24 * n < USize.size) (bound : n ≤ 2 ^ 64 - 1)
    (book : WordBook n) (built : WordBook.build n hf = .ok book)
    (memory : WordMemory n) (r : Registers) (frame : Nat) (frameFound : book.lookup r.fp = some frame)
    (instruction : WordInstr) :
    perform book memory r (shiftedOperands n frame (preparedOperands book instruction)) instruction =
      perform book memory r none instruction := by
  cases instruction with
  | xor a b c => exact arithmetic_shiftedOperands hf bound book built memory r frame frameFound true a b c
  | mulNative a b c => exact arithmetic_shiftedOperands hf bound book built memory r frame frameFound false a b c
  | deref a b c mode => rfl
  | keccak om tail b8 cap out oi oo => rfl
  | jump a b c =>
    change perform book memory r (shiftedOperands n frame (#[a, b, c].mapM book.lookup)) (.jump a b c) = _
    cases accepted : shiftedOperands n frame (#[a, b, c].mapM book.lookup) with
    | none => rfl
    | some cells =>
      have resolved := shiftedOperands_sound hf bound book built r.fp frame frameFound #[a, b, c] cells accepted
      rw [map_three] at resolved
      simp only [perform, resolved, pure_bind, ok_bind]
  | setConstant offset value =>
    change perform book memory r (shiftedOperands n frame (#[offset].mapM book.lookup)) (.setConstant offset value) = _
    cases accepted : shiftedOperands n frame (#[offset].mapM book.lookup) with
    | none => rfl
    | some cells =>
      have resolved := shiftedOperands_sound hf bound book built r.fp frame frameFound #[offset] cells accepted
      have singleton : #[offset].map (addressProduct r.fp) = #[addressProduct r.fp offset] := by
        simp only [List.map_toArray, List.map_cons, List.map_nil]
      rw [singleton, resolve_one_native] at resolved
      cases found : resolve book (addressProduct r.fp offset) with
      | error error => simp only [found, bind, Except.bind] at resolved; cases resolved
      | ok index =>
        simp only [found, ok_bind, pure, Except.pure, Except.ok.injEq] at resolved
        subst cells
        apply perform_setConstant_cache
        simpa only [List.getElem!_toArray, List.getElem!_cons_zero, pure, Except.pure] using found.symm

/-- Cached decoded instruction dispatch has exactly the reference result and every reference error. -/
theorem perform_cached_eq (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (r : Registers) (frame : Nat)
    (frameFound : book.lookup r.fp = some frame) (instruction : WordInstr) :
    (perform book memory r (shiftedOperands (2 ^ memoryLog) frame (preparedOperands book instruction)) instruction).map
      (resultView memoryLog) = Prover.perform (memoryView memoryLog memory) r.view instruction.view := by
  rw [perform_prepared_cache hf bound book built memory r frame frameFound instruction]
  exact perform_eq memoryLog hf bound book built memory r instruction

end LeanVmSecurity.Prover.Fast.Native
