/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expressions

/-! Symbolic precompile operands preserve the exact physical run and demand only accessed words. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A run's indexed word uses its exact physical base without resolving unrelated regions. -/
def runWord (read : K → Option E) (value : Value) (index : Nat) : Option E :=
  match value with
  | .buffer base _ => read (base * gpow index)
  | .heapRun base _ => readField read (base * ofK (gpow index))
  | .array values => values[index]?
  | _ => none

/-- A heap slice combines its static base scaling and word offset at the actual original pointer. -/
def pointerWord (base : Term) (index : K) : Term :=
  match base with
  | .mul pointer (.constant scale) =>
    if IsInK scale then pointerWord pointer (scale.limb 0 * index) else .load base index
  | _ => .load base index

/-- An actual read at the combined offset supplies the original scaled-pointer access. -/
theorem pointerWord_sound (base : Term) (index : K) (read : K → Option E) (fp : K) (value : E)
    (accessed : (pointerWord base index).eval read fp = some value) :
    (Term.load base index).eval read fp = some value := by
  induction base generalizing index with
  | mul pointer factor ihPointer ihFactor =>
    cases factor <;> try exact accessed
    rename_i scale
    change (if IsInK scale then pointerWord pointer (scale.limb 0 * index)
      else .load (.mul pointer (.constant scale)) index).eval read fp = some value at accessed
    by_cases canonical : IsInK scale
    · simp only [canonical, ↓reduceIte] at accessed
      have accessed := ihPointer (scale.limb 0 * index) accessed
      obtain ⟨scalar, scalarRead, tail⟩ := Option.bind_eq_some_iff.mp accessed
      have inside : IsInK scalar := by
        by_contra absent
        simp only [guard, absent, ↓reduceIte] at tail
        contradiction
      obtain ⟨p, rfl⟩ := (isInK_iff _).mp inside
      obtain ⟨a, rfl⟩ := (isInK_iff _).mp canonical
      simp only [guard, inside, ↓reduceIte] at tail
      change read (p * (a * index)) = some value at tail
      have scaled : (Term.mul pointer (.constant (ofK a))).eval read fp = some (ofK (p * a)) := by
        change (pointer.eval read fp >>= fun x => some (x * ofK a)) = _
        rw [scalarRead]
        change some (ofK p * ofK a) = some (ofK (p * a))
        rw [ofK_mul]
      change ((Term.mul pointer (.constant (ofK a))).eval read fp >>= fun x =>
        (guard (IsInK x) : Option Unit) >>= fun _ => read (x.limb 0 * index)) = some value
      rw [scaled]
      simp only [guard]
      change read ((p * a) * index) = some value
      simpa only [mul_assoc] using tail
    · simpa only [canonical, ↓reduceIte] using accessed
  | constant | «local» | frame | add | pow | load | limb | roots => exact accessed

/-- The symbolic word keeps enclosing frame bases and advised heap pointers intact. -/
def ValueTerm.word (term : ValueTerm) (index : Nat) : Option Term :=
  match term with
  | .buffer offset _ => some (.local (offset * gpow index))
  | .bufferAt frame offset _ => some (.load frame (offset * gpow index))
  | .heapRun base _ => some (pointerWord base (gpow index))
  | .array values => values[index]?.map Term.constant
  | _ => none

/-- A base-field address embeds into the source reader without an additional addressability premise. -/
theorem readField_ofK (read : K → Option E) (address : K) :
    readField read (ofK address) = read address := by
  have inside : IsInK (ofK address) := (isInK_iff _).mpr ⟨address, rfl⟩
  simp only [readField, guard, inside, ↓reduceIte, limb_ofK]
  rfl

/-- An actual indexed operand establishes its run's exact value and the same source word read. -/
theorem ValueTerm.word_sound (term : ValueTerm) (index : Nat) (cell : Term)
    (selected : term.word index = some cell) (read : K → Option E) (fp : K) (x : E)
    (accessed : cell.eval read fp = some x) :
    ∃ value, term.eval read fp = some value ∧ runWord read value index = some x := by
  cases term with
  | scalar => cases selected
  | buffer offset size =>
    cases selected
    exact ⟨.buffer (fp * offset) size, rfl, by simpa only [runWord, Term.eval, mul_assoc] using accessed⟩
  | bufferAt frame offset size =>
    cases selected
    rw [Compiler.load_resolveFrame] at accessed
    obtain ⟨parent, resolved, wordRead⟩ := Option.bind_eq_some_iff.mp accessed
    refine ⟨.buffer (parent * offset) size, ?_, ?_⟩
    · simp only [ValueTerm.eval, resolved, Option.map_some]
    · simpa only [runWord, mul_assoc] using wordRead
  | heapRun base size =>
    cases selected
    have accessed := pointerWord_sound base (gpow index) read fp x accessed
    obtain ⟨pointer, pointerRead, rest⟩ := Option.bind_eq_some_iff.mp accessed
    have inside : IsInK pointer := by
      by_contra h
      simp only [guard, h, ↓reduceIte] at rest
      contradiction
    have exactPointer : ofK (pointer.limb 0) = pointer :=
      ((isInK_iff pointer).mp inside).choose_spec ▸ rfl
    refine ⟨.heapRun pointer size, ?_, ?_⟩
    · simp only [ValueTerm.eval, pointerRead, Option.map_some]
    · rw [runWord, ← exactPointer, ← ofK_mul, readField_ofK]
      simp only [guard, inside, ↓reduceIte] at rest
      exact rest
  | array values =>
    cases found : values[index]? with
    | none => simp only [word, found, Option.map_none] at selected; contradiction
    | some value =>
      simp only [word, found, Option.map_some, Option.some.injEq] at selected
      subst cell
      have same : value = x := Option.some.inj accessed
      exact ⟨.array values, rfl, by simp only [runWord, found, same]⟩

/-- A physical symbolic run records its length without reading its contents. -/
def ValueTerm.runSize : ValueTerm → Option Nat
  | .buffer _ size | .bufferAt _ _ size | .heapRun _ size => some size
  | _ => none

/-- Exact interpretation preserves the physical run's declared length. -/
theorem ValueTerm.runSize_sound (term : ValueTerm) (n : Nat) (value : Value)
    (sized : term.runSize = some n) (read : K → Option E) (fp : K)
    (evaluated : term.eval read fp = some value) : RunSize value n := by
  cases term <;> try cases sized
  · cases evaluated; rfl
  · obtain ⟨parent, _, same⟩ := Option.map_eq_some_iff.mp evaluated
    cases same; rfl
  · obtain ⟨pointer, _, same⟩ := Option.map_eq_some_iff.mp evaluated
    cases same; rfl

/-- Defined indexed reads reconstruct a finite ordered list without extra region checks. -/
theorem mapM_range_reads {α : Type} (n start : Nat) (f : Nat → Option α) (cells : Fin n → α)
    (reads : ∀ i : Fin n, f (start + i.val) = some (cells i)) :
    (List.range n).mapM (fun i => f (start + i)) = some (List.ofFn cells) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map, List.ofFn_succ]
    have head := reads 0
    simp only [Fin.val_zero, Nat.add_zero] at head
    have tail := ih (start + 1) (fun i => cells i.succ) (by
      intro i
      simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using reads i.succ)
    simp only [Function.comp_def, Nat.add_zero]
    have same : (fun i => f (start + (i + 1))) = (fun i => f (start + 1 + i)) := by
      funext i
      congr 1
      omega
    rw [head, same, tail]
    rfl

/-- Reading every indexed word of a physical run gives exactly its ordered source contents. -/
theorem words_of_runWord (read : K → Option E) (value : Value) (n : Nat) (cells : Fin n → E)
    (size : RunSize value n) (reads : ∀ i : Fin n, runWord read value i.val = some (cells i)) :
    words read value = some (List.ofFn cells) := by
  cases value <;> try cases size
  case buffer base =>
    simpa only [words, runWord, Nat.zero_add] using
      mapM_range_reads n 0 (runWord read (.buffer base n)) cells (by simpa only [Nat.zero_add] using reads)
  case heapRun base =>
    simpa only [words, runWord, Nat.zero_add] using
      mapM_range_reads n 0 (runWord read (.heapRun base n)) cells (by simpa only [Nat.zero_add] using reads)

/-- A capacity suffix reads only its final words, retaining every unused rate cell unconstrained. -/
theorem suffixWords_of_runWord (read : K → Option E) (value : Value) (n count : Nat)
    (cells : Fin count → E) (size : RunSize value n) (bound : count ≤ n)
    (reads : ∀ i : Fin count, runWord read value (n - count + i.val) = some (cells i)) :
    suffixWords read value count = some (List.ofFn cells) := by
  cases value <;> try cases size
  case buffer base =>
    simp only [suffixWords, guard, bound, ↓reduceIte]
    exact mapM_range_reads count (n - count) (runWord read (.buffer base n)) cells reads
  case heapRun base =>
    simp only [suffixWords, guard, bound, ↓reduceIte]
    exact mapM_range_reads count (n - count) (runWord read (.heapRun base n)) cells reads

end LeanVmSecurity.Recursion.Translation.Dsl
