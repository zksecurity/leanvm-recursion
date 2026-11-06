/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.NativeAccessRefinement
public import LeanVmSecurity.Prover.Fast.AddressRefinement

/-! Canonical address interpretation of packed memory and its checked accesses. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast.Native
open LeanVmSecurity.Field LeanVmSecurity.Semantics BF64

/-- Replace an implementation's diagnostic address index by the reference index. -/
def memoryView (memoryLog : Nat) (memory : WordMemory n) : Memory :=
  {memory.view with addresses := Addresses.build memoryLog}

/-- Interpreting a packed read is independent of the diagnostic address index. -/
theorem read_memoryView (memoryLog : Nat) (memory : WordMemory n) (i : Nat) :
    (memory.read i).map WordExt3.toField = (memoryView memoryLog memory).read i :=
  WordMemory.read_eq memory i

/-- Replacing an address index commutes with finite deferred-write propagation. -/
theorem spread_readdress (addresses : Addresses) (fuel : Nat) (todo : List Nat)
    (value : E) (memory : Memory) :
    (memory.spread fuel todo value).map (fun m => {m with addresses := addresses}) =
      ({memory with addresses := addresses} : Memory).spread fuel todo value := by
  induction fuel generalizing memory todo with
  | zero => cases todo <;> rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons i todo =>
      simp only [Memory.spread]
      cases found : memory.cells[i]? with
      | none => rfl
      | some cell =>
        dsimp only
        cases hp : cell.value with
        | none =>
          dsimp only
          exact ih _ _
        | some old =>
          dsimp only
          by_cases equal : old = value
          · simp only [equal, ne_eq, not_true_eq_false, ite_false]
            exact ih _ _
          · simp only [equal, ne_eq, not_false_eq_true, ite_true]
            rfl

/-- Canonical memory interpretation preserves every packed write and every failure. -/
theorem write_memoryView (memoryLog : Nat) (memory : WordMemory n) (i : Nat) (value : WordExt3) :
    (memory.write i value).map (memoryView memoryLog) =
      (memoryView memoryLog memory).write i value.toField := by
  have h := congrArg (Except.map (fun m : Memory => {m with addresses := Addresses.build memoryLog}))
    (WordMemory.write_eq memory i value)
  have reassigned := spread_readdress (Addresses.build memoryLog) (memory.view.linkCount + 1) [i] value.toField memory.view
  cases hw : memory.write i value <;>
    simpa only [hw, Except.map, memoryView, Memory.write] using h.trans reassigned

/-- A checked word lookup is exactly resolution in the canonically interpreted memory. -/
theorem resolve_memoryView (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (address : Word) :
    resolve book address = (memoryView memoryLog memory).resolve address.toField := by
  rw [resolve, lookup_reference_eq memoryLog hf bound book built]
  unfold memoryView Memory.resolve
  dsimp only
  cases found : (Addresses.build memoryLog).lookup address.toField with
  | none => rfl
  | some i =>
    have hi : i.val < 2 ^ memoryLog := i.isLt
    simp only [Option.map_some, WordMemory.view_size, hi, ite_true]
    rfl

/-- Mapping an exception result after a bind can be pushed into its continuation. -/
theorem map_bind {α β γ : Type} (result : Except Error α) (next : α → Except Error β)
    (view : β → γ) :
    (result >>= next).map view = result >>= fun value => (next value).map view := by
  cases result <;> rfl

/-- A mapped exception input supplies the interpreted value to the continuation. -/
theorem bind_map {α β γ : Type} (result : Except Error α) (view : α → β)
    (next : β → Except Error γ) :
    (result.map view >>= next) = result >>= fun value => next (view value) := by
  cases result <;> rfl

/-- Replacing an address index commutes with write-once stores. -/
theorem write_readdress (addresses : Addresses) (memory : Memory) (i : Nat) (value : E) :
    (memory.write i value).map (fun m => {m with addresses := addresses}) =
      ({memory with addresses := addresses} : Memory).write i value :=
  spread_readdress addresses (memory.linkCount + 1) [i] value memory

/-- Replacing an address index commutes with deferred equality creation and copying. -/
theorem equate_readdress (addresses : Addresses) (memory : Memory) (a b : Nat) :
    (memory.equate a b).map (fun m => {m with addresses := addresses}) =
      ({memory with addresses := addresses} : Memory).equate a b := by
  simp only [Memory.equate]
  cases ha : memory.cells[a]? with
  | none => rfl
  | some ca =>
    dsimp only
    cases hb : memory.cells[b]? with
    | none => rfl
    | some cb =>
      dsimp only
      cases hva : ca.value with
      | some value => exact write_readdress addresses memory b value
      | none =>
        cases hvb : cb.value with
        | some value => exact write_readdress addresses memory a value
        | none => rfl

/-- Canonical memory interpretation preserves every packed deferred equality. -/
theorem equate_memoryView (memoryLog : Nat) (memory : WordMemory n) (a b : Nat) :
    (memory.equate a b).map (memoryView memoryLog) =
      (memoryView memoryLog memory).equate a b := by
  have h := congrArg (Except.map (fun m : Memory => {m with addresses := Addresses.build memoryLog}))
    (WordMemory.equate_eq memory a b)
  have reassigned := equate_readdress (Addresses.build memoryLog) memory.view a b
  cases hw : memory.equate a b <;>
    simpa only [hw, Except.map, memoryView] using h.trans reassigned

/-- Canonical memory interpretation preserves all ordered array reads. -/
theorem readAll_memoryView (memoryLog : Nat) (memory : WordMemory n) (cells : Array Nat) :
    (readAll memory cells).map (Array.map WordExt3.toField) =
      Prover.readAll (memoryView memoryLog memory) cells :=
  readAll_eq memory cells

/-- Replacing an address index commutes with the reference access-count loop. -/
theorem bumpForIn_readdress (addresses : Addresses) (cells : List Nat) (memory : Memory)
    (counts : Array K) :
    (forIn cells (memory, counts) fun i state => do
      let (count, next) ← state.1.bump i
      pure (ForInStep.yield (next, state.2.push count))).map
        (fun state : Memory × Array K => ({state.1 with addresses := addresses}, state.2)) =
    (forIn cells (({memory with addresses := addresses} : Memory), counts) fun i state => do
      let (count, next) ← state.1.bump i
      pure (ForInStep.yield (next, state.2.push count))) := by
  induction cells generalizing memory counts with
  | nil => rfl
  | cons i cells ih =>
    simp only [List.forIn_cons, Memory.bump]
    cases found : memory.cells[i]? with
    | none => rfl
    | some cell => exact ih _ _

/-- Reference count accumulation is independent of the diagnostic address-index representation. -/
theorem bumpAll_readdress (addresses : Addresses) (memory : Memory) (cells : Array Nat) :
    (Prover.bumpAll memory cells).map (fun p => (p.1, {p.2 with addresses := addresses})) =
      Prover.bumpAll {memory with addresses := addresses} cells := by
  unfold Prover.bumpAll
  dsimp only
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  have hs := bumpForIn_readdress addresses cells.toList memory #[]
  cases he : forIn cells.toList (memory, (#[] : Array K)) (fun i state => do
      let (count, next) ← state.1.bump i
      pure (ForInStep.yield (next, state.2.push count))) <;>
    simp only [he, Except.map] at hs <;> rw [← hs] <;> rfl

/-- Canonical memory interpretation preserves alias-sensitive access counts. -/
theorem bumpAll_memoryView (memoryLog : Nat) (book : WordBook n)
    (correct : ∀ i : Fin n, (Packed.read book.powers i).toField = gpow i.val)
    (memory : WordMemory n) (cells : Array Nat) :
    (bumpAll book memory cells).map (fun p => (p.1.map Word.toField, memoryView memoryLog p.2)) =
      Prover.bumpAll (memoryView memoryLog memory) cells := by
  have h := congrArg (Except.map (fun p : Array K × Memory =>
      (p.1, {p.2 with addresses := Addresses.build memoryLog})))
    (bumpAll_eq book correct memory cells)
  have reassigned := bumpAll_readdress (Addresses.build memoryLog) memory.view cells
  cases hw : bumpAll book memory cells <;>
    simpa only [hw, Except.map, memoryView] using h.trans reassigned

/-- Ordered exception-producing list maps commute with input and output interpretations. -/
theorem list_mapM_view {α β γ δ : Type} (inputView : α → β) (outputView : γ → δ)
    (f : α → Except Error γ) (g : β → Except Error δ)
    (step : ∀ a, (f a).map outputView = g (inputView a)) (items : List α) :
    (items.mapM f).map (List.map outputView) = (items.map inputView).mapM g := by
  induction items with
  | nil => rfl
  | cons a items ih =>
    simp only [List.mapM_cons, List.map_cons]
    have hs := step a
    cases he : f a with
    | error error =>
      simp only [he, Except.map] at hs
      rw [← hs]
      rfl
    | ok value =>
      simp only [he, Except.map] at hs
      rw [← hs]
      cases ht : items.mapM f <;>
        simp only [ht, Except.map] at ih <;> rw [← ih] <;> rfl

/-- Ordered array maps preserve input interpretations, output interpretations and the first error. -/
theorem array_mapM_view {α β γ δ : Type} (inputView : α → β) (outputView : γ → δ)
    (f : α → Except Error γ) (g : β → Except Error δ)
    (step : ∀ a, (f a).map outputView = g (inputView a)) (items : Array α) :
    (items.mapM f).map (Array.map outputView) = (items.map inputView).mapM g := by
  simp only [Array.mapM_eq_mapM_toList, Array.toList_map]
  have hs := list_mapM_view inputView outputView f g step items.toList
  cases he : items.toList.mapM f <;>
    simpa only [he, Except.map, Functor.map, Except.map, List.map_toArray] using
      congrArg (Except.map List.toArray) hs

/-- Mapping the identity changes neither a successful result nor an error. -/
theorem map_id {α : Type} (result : Except Error α) : result.map id = result := by
  cases result <;> rfl

/-- Resolving an ordered word array agrees with resolving the interpreted field addresses. -/
theorem resolveAll_memoryView (memoryLog : Nat) (hf : 24 * 2 ^ memoryLog < USize.size)
    (bound : 2 ^ memoryLog ≤ 2 ^ 64 - 1) (book : WordBook (2 ^ memoryLog))
    (built : WordBook.build (2 ^ memoryLog) hf = .ok book)
    (memory : WordMemory (2 ^ memoryLog)) (addresses : Array Word) :
    resolveAll book addresses = Prover.resolveAll (memoryView memoryLog memory) (addresses.map Word.toField) := by
  have h := array_mapM_view Word.toField id (resolve book) (memoryView memoryLog memory).resolve
    (fun a => by rw [map_id]; exact resolve_memoryView memoryLog hf bound book built memory a) addresses
  simpa only [Array.map_id_fun, map_id, resolveAll, Prover.resolveAll] using h

/-- Subfield admission for an array preserves order and the first rejected extension word. -/
theorem requireWords_eq (words : Array WordExt3) :
    (words.mapM requireWord).map (Array.map Word.toField) =
      (words.map WordExt3.toField).mapM requireK :=
  array_mapM_view WordExt3.toField Word.toField requireWord requireK requireWord_eq words

/-- Successful native resolution always returns an allocated memory index. -/
theorem resolve_bound (book : WordBook n) (address : Word) (i : Nat)
    (found : resolve book address = .ok i) : i < n := by
  unfold resolve at found
  cases lookup : book.lookup address with
  | none => simp only [lookup] at found; cases found
  | some j =>
    simp only [lookup] at found
    cases found
    exact (WordBook.lookup_sound book address _ lookup).choose

/-- For allocated indices, a packed read is exactly optional-value inspection with an initialization error. -/
theorem read_of_peek (memory : WordMemory n) (i : Nat) (hi : i < n) :
    memory.read i = match memory.peek i with
      | some value => .ok value
      | none => .error .uninitialized := by
  simp only [WordMemory.read, WordMemory.peek, hi, ↓reduceDIte]
  split <;> rfl

end LeanVmSecurity.Prover.Fast.Native
