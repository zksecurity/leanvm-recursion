/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.MemoryEffect

/-! Preservation of memory assignments and natural counters by instruction execution. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The unique-unknown arithmetic preparation, separated from the final relation-producing write. -/
def arithmeticPreparation (memory : Memory) (cells : Array Nat) (isXor : Bool) : Except Error Memory := do
  let mut memory := memory
  if !isXor then
    let va := memory.cells[cells[0]!]!.value
    let vb := memory.cells[cells[1]!]!.value
    let vc := memory.cells[cells[2]!]!.value
    match va, vb, vc with
    | some known, none, some result | none, some known, some result =>
      if known = 0 then throw .zeroDivisor
      let missing := if va.isSome then cells[1]! else cells[0]!
      memory ← memory.write missing (result * known⁻¹)
    | _, _, _ => pure ()
  return memory

/-- Arithmetic preparation is the exact prefix of the reference arithmetic instruction. -/
theorem performArithmetic_preparation (memory : Memory) (r : Regs K) (isXor : Bool) (a b c : K) :
    performArithmetic memory r isXor a b c = (do
      let cells ← resolveAll memory #[r.fp * a, r.fp * b, r.fp * c]
      let prepared ← arithmeticPreparation memory cells isXor
      let values ← readAll prepared (cells.extract 0 2)
      let value := if isXor then values[0]! + values[1]! else values[0]! * values[1]!
      let result ← prepared.write cells[2]! value
      pure (result, cells, r.next)) := by
  unfold performArithmetic arithmeticPreparation
  apply congrArg (fun continuation => resolveAll memory #[r.fp * a, r.fp * b, r.fp * c] >>= continuation)
  funext cells
  cases isXor
  · cases va : memory.cells[cells[0]!]!.value <;>
      cases vb : memory.cells[cells[1]!]!.value <;>
      cases vc : memory.cells[cells[2]!]!.value <;>
      dsimp only <;> simp only [va, vb, vc, Bool.not_false, ↓reduceIte]
    all_goals first | rfl | (split_ifs <;> simp only [bind_assoc, bind_pure])
  · rfl

/-- Successful arithmetic preparation only strengthens memory assignments and pending equalities. -/
theorem arithmeticPreparation_effect (memory result : Memory) (cells : Array Nat) (isXor : Bool)
    (success : arithmeticPreparation memory cells isXor = .ok result) : memory.Effect result := by
  unfold arithmeticPreparation at success
  dsimp only at success
  split at success
  · split at success
    all_goals first
    | (change Except.ok memory = Except.ok result at success
       cases success
       exact Memory.Effect.refl _)
    | (split at success
       · cases success
       · obtain ⟨next, written, rest⟩ := (except_bind_ok _ _ _).mp success
         change Except.ok next = Except.ok result at rest
         cases rest
         exact memory.write_effect result _ _ written)
  · change Except.ok memory = Except.ok result at success
    cases success
    exact Memory.Effect.refl _

/-- All arithmetic writes preserve counters, address indices, prior assignments and linked cells. -/
theorem performArithmetic_effect (memory result : Memory) (r next : Regs K)
    (isXor : Bool) (a b c : K) (cells : Array Nat)
    (success : performArithmetic memory r isXor a b c = .ok (result, cells, next)) :
    memory.Effect result := by
  rw [performArithmetic_preparation] at success
  obtain ⟨indices, _, rest⟩ := (except_bind_ok _ _ _).mp success
  obtain ⟨prepared, preparation, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨values, _, rest⟩ := (except_bind_ok _ _ _).mp rest
  obtain ⟨last, written, rest⟩ := (except_bind_ok _ _ _).mp rest
  change Except.ok _ = Except.ok (result, cells, next) at rest
  cases rest
  exact (arithmeticPreparation_effect memory prepared cells isXor preparation).trans
    (prepared.write_effect result _ _ written)

/-- A finite ordered output-write fold has the compositional write effect. -/
theorem writesForIn_effect {ι : Type} (items : List ι) (index : ι → Nat) (value : ι → E)
    (memory result : Memory)
    (success : (forIn items memory fun i state => do
      pure (ForInStep.yield (← state.write (index i) (value i)))) = .ok result) :
    memory.Effect result := by
  induction items generalizing memory with
  | nil =>
    change Except.ok memory = Except.ok result at success
    cases success
    exact Memory.Effect.refl _
  | cons i items ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind] at success
    obtain ⟨next, written, rest⟩ := (except_bind_ok _ _ _).mp success
    exact (memory.write_effect next _ _ written).trans (ih next rest)

/-- Every successful instruction retains prior memory constraints and all natural counters. -/
theorem perform_effect (memory result : Memory) (r next : Regs K) (instruction : Instr)
    (cells : Array Nat) (success : perform memory r instruction = .ok (result, cells, next)) :
    memory.Effect result := by
  cases instruction with
  | xor a b c => exact performArithmetic_effect memory result r next true a b c cells success
  | mulNative a b c => exact performArithmetic_effect memory result r next false a b c cells success
  | setConstant o value =>
    obtain ⟨i, _, rest⟩ := (except_bind_ok _ _ _).mp success
    obtain ⟨last, written, rest⟩ := (except_bind_ok _ _ _).mp rest
    change Except.ok _ = Except.ok (result, cells, next) at rest
    cases rest
    exact memory.write_effect result _ value written
  | deref o1 o2 o3 mode =>
    obtain ⟨a1, _, rest⟩ := (except_bind_ok _ _ _).mp success
    obtain ⟨word, _, rest⟩ := (except_bind_ok _ _ _).mp rest
    obtain ⟨pointer, _, rest⟩ := (except_bind_ok _ _ _).mp rest
    obtain ⟨a2, _, rest⟩ := (except_bind_ok _ _ _).mp rest
    obtain ⟨a3, _, rest⟩ := (except_bind_ok _ _ _).mp rest
    cases mode <;> dsimp only at rest
    all_goals obtain ⟨last, written, rest⟩ := (except_bind_ok _ _ _).mp rest
    all_goals change Except.ok _ = Except.ok (result, cells, next) at rest
    all_goals cases rest
    · exact memory.equate_effect result a2 a3 written
    · exact memory.write_effect result a2 _ written
    · exact memory.write_effect result a2 _ written
  | jump oc od of =>
    obtain ⟨indices, _, rest⟩ := (except_bind_ok _ _ _).mp success
    obtain ⟨words, _, rest⟩ := (except_bind_ok _ _ _).mp rest
    obtain ⟨values, _, rest⟩ := (except_bind_ok _ _ _).mp rest
    change Except.ok _ = Except.ok (result, cells, next) at rest
    cases rest
    exact Memory.Effect.refl _
  | keccak om tail b8 cap out oddIn oddOut =>
    obtain ⟨inputs, _, rest⟩ := (except_bind_ok _ _ _).mp success
    obtain ⟨words, _, rest⟩ := (except_bind_ok _ _ _).mp rest
    split at rest
    · cases rest
    · obtain ⟨outputs, _, rest⟩ := (except_bind_ok _ _ _).mp rest
      obtain ⟨last, written, rest⟩ := (except_bind_ok _ _ _).mp rest
      change Except.ok _ = Except.ok (result, cells, next) at rest
      cases rest
      exact writesForIn_effect (List.finRange 13) (fun c => outputs[c.val]!) _ memory result written

/-- Every write in a successful output fold is true in every extending final assignment. -/
theorem writesForIn_models {ι : Type} (items : List ι) (index : ι → Nat) (value : ι → E)
    (memory result : Memory)
    (success : (forIn items memory fun i state => do
      pure (ForInStep.yield (← state.write (index i) (value i)))) = .ok result)
    (assignment : Nat → E) (model : result.Models assignment) :
    memory.Models assignment ∧ ∀ i ∈ items, assignment (index i) = value i := by
  induction items generalizing memory with
  | nil =>
    change Except.ok memory = Except.ok result at success
    cases success
    exact ⟨model, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
  | cons i items ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind] at success
    obtain ⟨next, written, rest⟩ := (except_bind_ok _ _ _).mp success
    obtain ⟨middle, tail⟩ := ih next rest
    obtain ⟨before, head⟩ := memory.write_models next _ _ written assignment middle
    refine ⟨before, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact head
    · exact tail j hj

end LeanVmSecurity.Prover
