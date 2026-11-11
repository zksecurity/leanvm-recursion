/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Reader
public import Init.Data.Range.Lemmas

/-! Successful child-slot decoding retains bounded indices and strictly increasing monotone assignments. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field

/-- A successful decoder sequence exposes the exact intermediate value and channel state. -/
private theorem bind_success {α β : Type} (first : Decode α) (next : α → Decode β)
    (before after : Channels) (result : β)
    (checked : (first >>= next) before = .ok (result, after)) :
    ∃ value middle, first before = .ok (value, middle) ∧ next value middle = .ok (result, after) := by
  change (first before >>= fun pair => next pair.1 pair.2) = .ok (result, after) at checked
  cases found : first before with
  | error message => simp only [found, bind, Except.bind] at checked; cases checked
  | ok pair =>
      simp only [found, bind, Except.bind] at checked
      exact ⟨pair.1, pair.2, rfl, checked⟩

/-- One loop iteration either rejects its input or prepends its checked slot. -/
private def slotStep (memory : Memory) (mono : Bool) (limit : Nat) (_ : Nat)
    (state : List Nat × Nat) : Decode (ForInStep (List Nat × Nat)) :=
  if mono then do
    let value ← popScalar "child_claim_gap"
    let gap ← memory.log value
    let slot := state.2 + gap
    if slot < limit then pure (.yield (slot :: state.1, slot + 1))
    else throw "child claim slot exceeds its scheme's region"
  else do
    let value ← popScalar "child_claim_index"
    let slot ← memory.log value
    if slot < limit then pure (.yield (slot :: state.1, state.2))
    else throw "child claim slot exceeds its scheme's region"

/-- The loop state records bounds, reversed monotone order and the next unused monotone index. -/
private def SlotInvariant (mono : Bool) (limit : Nat) (state : List Nat × Nat) : Prop :=
  (∀ slot ∈ state.1, slot < limit) ∧
    (mono = true → state.1.Pairwise (fun a b => b < a) ∧ ∀ slot ∈ state.1, slot < state.2)

/-- Each successful iteration yields one in-range slot and advances the monotone cursor past it. -/
private theorem slotStep_success (memory : Memory) (mono : Bool) (limit index : Nat)
    (state : List Nat × Nat) (before after : Channels) (result : ForInStep (List Nat × Nat))
    (checked : slotStep memory mono limit index state before = .ok (result, after)) :
    ∃ slot next, result = .yield (slot :: state.1, next) ∧ slot < limit ∧
      (mono = true → state.2 ≤ slot ∧ next = slot + 1) := by
  cases mono <;> simp only [slotStep, Bool.false_eq_true, ↓reduceIte] at checked
  · obtain ⟨value, middle, _, checked⟩ := bind_success _ _ _ _ _ checked
    obtain ⟨slot, final, _, checked⟩ := bind_success _ _ _ _ _ checked
    split at checked
    · rename_i bound
      have same := congrArg Prod.fst (Except.ok.inj checked)
      exact ⟨slot, state.2, same.symm, bound, by intro impossible; cases impossible⟩
    · cases checked
  · obtain ⟨value, middle, _, checked⟩ := bind_success _ _ _ _ _ checked
    obtain ⟨gap, final, _, checked⟩ := bind_success _ _ _ _ _ checked
    split at checked
    · rename_i bound
      have same := congrArg Prod.fst (Except.ok.inj checked)
      exact ⟨state.2 + gap, state.2 + gap + 1, same.symm, bound, fun _ => ⟨Nat.le_add_right .., rfl⟩⟩
    · cases checked

/-- Prepending a checked slot preserves all bounds and the descending accumulator invariant. -/
private theorem slotInvariant_step (mono : Bool) (limit : Nat) (state : List Nat × Nat)
    (invariant : SlotInvariant mono limit state) (slot next : Nat) (bound : slot < limit)
    (advance : mono = true → state.2 ≤ slot ∧ next = slot + 1) :
    SlotInvariant mono limit (slot :: state.1, next) := by
  refine ⟨?_, ?_⟩
  · intro value member
    rcases List.mem_cons.mp member with rfl | member
    · exact bound
    · exact invariant.1 value member
  · intro enabled
    obtain ⟨descending, before⟩ := invariant.2 enabled
    obtain ⟨lower, rfl⟩ := advance enabled
    refine ⟨List.pairwise_cons.mpr ⟨?_, descending⟩, ?_⟩
    · intro value member
      exact Nat.lt_of_lt_of_le (before value member) lower
    · intro value member
      rcases List.mem_cons.mp member with rfl | member
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (before value member) lower)

/-- Every successful loop preserves its invariant and adds exactly one slot per iteration. -/
private theorem slotLoop_success (memory : Memory) (mono : Bool) (limit : Nat) (indices : List Nat)
    (state : List Nat × Nat) (before after : Channels) (result : List Nat × Nat)
    (invariant : SlotInvariant mono limit state)
    (checked : (forIn indices state (slotStep memory mono limit)) before = .ok (result, after)) :
    SlotInvariant mono limit result ∧ result.1.length = state.1.length + indices.length := by
  induction indices generalizing state before with
  | nil =>
      have same : state = result := congrArg Prod.fst (Except.ok.inj checked)
      subst result
      exact ⟨invariant, (Nat.add_zero _).symm⟩
  | cons index indices ih =>
      rw [List.forIn_cons] at checked
      obtain ⟨step, middle, executed, remaining⟩ := bind_success _ _ _ _ _ checked
      obtain ⟨slot, next, rfl, bound, advance⟩ := slotStep_success memory mono limit index state before middle step executed
      obtain ⟨preserved, length⟩ := ih (slot :: state.1, next) middle
        (slotInvariant_step mono limit state invariant slot next bound advance) remaining
      refine ⟨preserved, ?_⟩
      simp only [List.length_cons] at length ⊢
      omega

/-- The decoder's generated loop is the explicit slot-step loop with the same advice actions. -/
private theorem childSlots_loop (memory : Memory) (count limit : Nat) :
    childSlots memory count limit =
      (if count == 0 then pure ([], false)
      else do
        let flag ← popScalar "child_mono"
        let mono := flag == ofK (gpow 1)
        let state ← forIn [:count] ([], 0) (slotStep memory mono limit)
        pure (state.1.reverse, mono)) := by
  simp only [childSlots, pure_bind]
  rfl

/-- Successful child-slot decoding returns exactly the requested number of bounded slots;
    the monotone arm returns them in strictly increasing order. -/
theorem childSlots_spec (memory : Memory) (count limit : Nat)
    (before after : Channels) (slots : List Nat) (mono : Bool)
    (checked : childSlots memory count limit before = .ok ((slots, mono), after)) :
    slots.length = count ∧ (∀ slot ∈ slots, slot < limit) ∧
      (mono = true → slots.Pairwise (· < ·)) := by
  rw [childSlots_loop] at checked
  split at checked
  · rename_i zero
    have countZero : count = 0 := by simpa only [beq_iff_eq] using zero
    have same : ([], false) = (slots, mono) := congrArg Prod.fst (Except.ok.inj checked)
    cases same
    subst count
    exact ⟨rfl, by simp only [List.not_mem_nil, false_implies, implies_true], by intro h; cases h⟩
  · obtain ⟨flag, middle, _, checked⟩ := bind_success _ _ _ _ _ checked
    obtain ⟨state, final, loop, checked⟩ := bind_success _ _ _ _ _ checked
    have same : (state.1.reverse, flag == ofK (gpow 1)) = (slots, mono) :=
      congrArg Prod.fst (Except.ok.inj checked)
    cases same
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
    have initial : SlotInvariant (flag == ofK (gpow 1)) limit ([], 0) :=
      ⟨by simp, fun _ => ⟨.nil, by simp⟩⟩
    obtain ⟨invariant, length⟩ := slotLoop_success memory _ limit _ _ _ _ _ initial loop
    refine ⟨?_, ?_, ?_⟩
    · simpa [Std.Legacy.Range.size] using length
    · intro slot member
      exact invariant.1 slot (List.mem_reverse.mp member)
    · intro enabled
      exact List.pairwise_reverse.mpr (invariant.2 enabled).1

end LeanVmSecurity.Recursion.GuestReader
