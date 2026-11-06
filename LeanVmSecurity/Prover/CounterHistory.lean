/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Arithmetization.Bus
public import Mathlib.Data.List.Perm.Basic

/-! Natural-count histories and exact multiplicity balance for honest lookup accesses. -/

universe u

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Arithmetization

/-- A chronological access history records each cell's natural count before its increment. -/
inductive CounterHistory {n : Nat} : (Fin n → Nat) → List (Fin n × Nat) → (Fin n → Nat) → Prop
  /-- An empty history leaves every natural count unchanged. -/
  | nil (counts) : CounterHistory counts [] counts
  /-- One access records and increments the selected cell, including repeated aliases. -/
  | cons (counts : Fin n → Nat) (index : Fin n) {tail final}
      (rest : CounterHistory (Function.update counts index (counts index + 1)) tail final) :
      CounterHistory counts ((index, counts index) :: tail) final

/-- Updating one finite coordinate updates exactly the corresponding element of its enumeration. -/
theorem ofFn_update {α : Type u} (f : Fin n → α) (i : Fin n) (value : α) :
    List.ofFn (Function.update f i value) = (List.ofFn f).set i.val value := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_set]
  · intro j hj hj'
    have inside : j < n := by simpa only [List.length_ofFn] using hj
    simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega

/-- Replacing one cell telescopes its old message against its new message with natural multiplicity. -/
theorem replace_balance (words : List α) (i : Fin words.length) (value : α) :
    (words ++ [value]).Perm (words[i.val] :: words.set i.val value) := by
  have old := List.getElem_cons_eraseIdx_perm (l := words) i.isLt
  have new := List.set_perm_cons_eraseIdx (l := words) i.isLt value
  exact (old.symm.append_right [value]).trans
    ((List.perm_append_comm.cons _).trans (new.symm.cons _))

/-- Every chronological natural-counter history balances its seed, access and finalization messages exactly. -/
theorem CounterHistory.balanced {before after : Fin n → Nat} {events : List (Fin n × Nat)}
    (history : CounterHistory before events after) (message : Fin n → Nat → α) :
    ((List.ofFn fun i => message i (before i)) ++
      events.map (fun event => message event.1 (event.2 + 1))).Perm
    (events.map (fun event => message event.1 event.2) ++
      List.ofFn fun i => message i (after i)) := by
  induction history with
  | nil counts => simp only [List.map_nil, List.append_nil, List.nil_append]; rfl
  | @cons counts index tail final rest ih =>
    simp only [List.map_cons, List.cons_append]
    have updated : (List.ofFn fun i => message i ((Function.update counts index (counts index + 1)) i)) =
        (List.ofFn fun i => message i (counts i)).set index.val (message index (counts index + 1)) := by
      rw [← ofFn_update (fun i => message i (counts i)) index (message index (counts index + 1))]
      congr 1
      funext i
      by_cases equal : i = index <;> simp only [Function.update_apply, equal, ↓reduceIte]
    have first := replace_balance (List.ofFn fun i => message i (counts i))
      ⟨index.val, by simpa only [List.length_ofFn] using index.isLt⟩ (message index (counts index + 1))
    simp only [List.getElem_ofFn, Fin.eta] at first
    rw [← updated] at first
    have lifted : ((List.ofFn fun i => message i (counts i)) ++
        message index (counts index + 1) :: tail.map (fun event => message event.1 (event.2 + 1))).Perm
        (message index (counts index) ::
          ((List.ofFn fun i => message i ((Function.update counts index (counts index + 1)) i)) ++
            tail.map (fun event => message event.1 (event.2 + 1)))) := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
        first.append_right (tail.map fun event => message event.1 (event.2 + 1))
    exact lifted.trans (ih.cons _)

/-- Concatenating chronological access histories preserves their exact intermediate counters. -/
theorem CounterHistory.append {before middle after : Fin n → Nat} {first second : List (Fin n × Nat)}
    (left : CounterHistory before first middle) (right : CounterHistory middle second after) :
    CounterHistory before (first ++ second) after := by
  induction left with
  | nil => exact right
  | cons counts index rest ih => exact CounterHistory.cons counts index (ih right)

/-- Natural-counter histories instantiate the protocol's complete counted-lookup bus. -/
theorem CounterHistory.lookup_balanced {κ width : Nat} {events : List (Fin (2 ^ κ) × Nat)}
    {final : Fin (2 ^ κ) → Nat} (history : CounterHistory (fun _ => 0) events final)
    (array : Fin (2 ^ κ) → Vector K width) :
    BalancedPair (lookupMessages array (fun i => gpow (final i))
      (events.map fun event => ⟨gpow event.1.val, gpow event.2, array event.1⟩)) := by
  have balance := history.balanced (fun i count => (⟨gpow i.val, gpow count, array i⟩ : LookupRead width))
  simpa only [BalancedPair, lookupMessages, List.map_map, Function.comp_def,
    LookupRead.advance, gpow_succ, show gpow 0 = (1 : K) from rfl] using balance

/-- The field-valued messages of a natural-count history always carry nonzero read counts. -/
theorem CounterHistory.nonzero {before after : Fin n → Nat} {events : List (Fin n × Nat)}
    (_history : CounterHistory before events after) :
    ∀ event ∈ events, gpow event.2 ≠ 0 := by
  intro event _
  exact gpow_ne_zero _

end LeanVmSecurity.Prover
