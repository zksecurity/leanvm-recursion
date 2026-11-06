/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.Powers
public import LeanVmSecurity.Prover.Fast.Buffer
public import CompPoly.Fields.Binary.BF64.Packed

/-! Packed write-once extension-field memory and its reference interpretation. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Fast
open LeanVmSecurity.Field

/-- Packed extension words with a separate initialization bitmap and deferred equality graph. -/
structure WordMemory (n : Nat) where
  /-- Reference address book retained by the memory interpretation. -/
  addresses : Addresses
  /-- Every packed byte offset fits the machine-size index carrier. -/
  fits : 8 * (3 * n) < USize.size
  /-- Three adjacent little-endian words per cell. -/
  values : BF64.Packed.Buffer (3 * n)
  /-- One initialization byte per cell; zero denotes an unwritten cell. -/
  initialized : ByteArray
  /-- The initialization bitmap covers exactly the allocated cells. -/
  initialized_size : initialized.size = n
  /-- Natural access multiplicities. -/
  counts : Vector Nat n
  /-- Deferred equality adjacency lists. -/
  links : Vector (List Nat) n
  /-- Total number of inserted directed equality edges. -/
  linkCount : Nat

namespace WordMemory

/-- Load the three packed limbs of one cell. -/
@[inline] def word (memory : WordMemory n) (i : Fin n) : BF64.WordExt3 :=
  ⟨readWord memory.values ⟨3 * i.val, by omega⟩ memory.fits,
    readWord memory.values ⟨3 * i.val + 1, by omega⟩ memory.fits,
    readWord memory.values ⟨3 * i.val + 2, by omega⟩ memory.fits⟩

/-- Interpret one packed cell as a reference write-once cell. -/
def cell (memory : WordMemory n) (i : Fin n) : Cell :=
  ⟨if memory.initialized[i.val]! = 0 then none
    else some (memory.word i).toField, memory.counts[i.val], memory.links[i.val]⟩

/-- The complete reference view; it is used only in refinement statements and diagnostics. -/
def view (memory : WordMemory n) : Memory :=
  ⟨memory.addresses, Array.ofFn memory.cell, memory.linkCount⟩

/-- The reference view has exactly the allocated number of cells. -/
@[simp] theorem view_size (memory : WordMemory n) : memory.view.cells.size = n := Array.size_ofFn

/-- Reading a reference cell recovers its packed interpretation. -/
@[simp] theorem view_get (memory : WordMemory n) (i : Fin n) : memory.view.cells[i.val] = memory.cell i :=
  Array.getElem_ofFn _

/-- Fill a packed cell and consume its adjacency list without changing its access count. -/
@[inline] def setWord (memory : WordMemory n) (i : Fin n) (value : BF64.WordExt3) : WordMemory n :=
  { memory with
    values := writeWord
      (writeWord
        (writeWord memory.values ⟨3 * i.val, by omega⟩ value.c0 memory.fits)
        ⟨3 * i.val + 1, by omega⟩ value.c1 memory.fits)
      ⟨3 * i.val + 2, by omega⟩ value.c2 memory.fits
    initialized := memory.initialized.set! i.val 1
    initialized_size := by rw [ByteArray.size_set!, memory.initialized_size]
    links := memory.links.set i.val [] }

/-- A packed store changes exactly the addressed extension word. -/
@[simp] theorem word_setWord (memory : WordMemory n) (i j : Fin n) (value : BF64.WordExt3) :
    (memory.setWord i value).word j = if i = j then value else memory.word j := by
  by_cases h : i = j
  · subst j
    simp only [setWord, word, readWord_eq, writeWord_eq, BF64.Packed.read_write, Fin.ext_iff]
    simp only [show 3 * i.val ≠ 3 * i.val + 1 by omega,
      show 3 * i.val ≠ 3 * i.val + 2 by omega,
      show 3 * i.val + 1 ≠ 3 * i.val + 2 by omega]
    simp
  · have hij : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp only [setWord, word, readWord_eq, writeWord_eq, BF64.Packed.read_write, Fin.ext_iff, h, ite_false]
    simp (disch := omega) only [ite_eq_right]

/-- A packed store changes exactly the corresponding interpreted cell. -/
@[simp] theorem cell_setWord (memory : WordMemory n) (i j : Fin n) (value : BF64.WordExt3) :
    (memory.setWord i value).cell j = if i = j then
      {memory.cell i with value := some value.toField, links := []} else memory.cell j := by
  by_cases he : i = j
  · subst j
    simp only [cell, word_setWord, ite_true]
    simp (disch := (rw [memory.initialized_size]; exact i.isLt)) only
      [setWord, ByteArray.getElem!_set!_self, Vector.getElem_set_self,
        show (1 : UInt8) ≠ 0 by decide, ite_false]
  · have hij : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp only [cell, word_setWord, he, ite_false]
    simp only [setWord, ByteArray.getElem!_set!_ne _ _ _ _ hij,
      Vector.getElem_set, hij, ite_false]

/-- Packed stores implement the reference cell update, including link consumption. -/
theorem view_setWord (memory : WordMemory n) (i : Fin n) (value : BF64.WordExt3) :
    (memory.setWord i value).view =
      { memory.view with cells := memory.view.cells.set! i.val ({memory.cell i with value := some value.toField, links := []}) } := by
  unfold view
  congr 1
  apply Array.ext
  · simp only [Array.size_ofFn, Array.size_set!]
  · intro j hj hj'
    have hjn : j < n := by simpa only [Array.size_ofFn] using hj
    simp only [Array.getElem_ofFn, cell_setWord, Array.set!_eq_setIfInBounds, Fin.ext_iff]
    rw [Array.getElem_setIfInBounds (by simpa only [Array.size_ofFn] using hjn)]
    simp only [Array.getElem_ofFn]

/-- Allocate zeroed packed cells and the independent initialization bitmap. -/
def empty (addresses : Addresses) (n : Nat) (h : 8 * (3 * n) < USize.size) : WordMemory n :=
  ⟨addresses, h, zeros (3 * n),
    ByteArray.zeros n, ByteArray.size_zeros n,
    Vector.replicate n 0, Vector.replicate n [], 0⟩

/-- Packed allocation denotes the reference array of unwritten zero-count cells. -/
theorem view_empty (addresses : Addresses) (n : Nat) (h : 8 * (3 * n) < USize.size) :
    (empty addresses n h).view = ⟨addresses, Array.replicate n {}, 0⟩ := by
  unfold view
  dsimp only [empty]
  simp only [zeros, ByteArray.zeros_eq]
  congr 1
  apply Array.ext
  · simp only [Array.size_ofFn, Array.size_replicate]
  · intro i hi hi'
    have hin : i < n := by simpa only [Array.size_ofFn] using hi
    simp only [Array.getElem_ofFn, cell, Vector.getElem_replicate,
      Array.getElem_replicate]
    rw [getElem!_pos (ByteArray.mk (Array.replicate n 0)) i (by simpa only [ByteArray.size, Array.size_replicate] using hin)]
    simp only [ByteArray.getElem_eq_getElem_data, Array.getElem_replicate,
      ite_true]

/-- Read one initialized packed word, rejecting out-of-range and unwritten cells. -/
@[inline] def read (memory : WordMemory n) (i : Nat) : Except Error BF64.WordExt3 :=
  if h : i < n then
    if memory.initialized[i]! = 0 then .error .uninitialized else .ok (memory.word ⟨i, h⟩)
  else .error .address

/-- Inspect a cell's optional value for the unique-unknown arithmetic rule. -/
@[inline] def peek (memory : WordMemory n) (i : Nat) : Option BF64.WordExt3 :=
  if h : i < n then
    if memory.initialized[i]! = 0 then none else some (memory.word ⟨i, h⟩)
  else none

/-- Packed reads return exactly the field word read from the reference interpretation. -/
theorem read_eq (memory : WordMemory n) (i : Nat) :
    (memory.read i).map BF64.WordExt3.toField = memory.view.read i := by
  unfold read Memory.read view
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte, Array.getElem?_ofFn, cell]
    split <;> rfl
  · simp only [hi, ↓reduceDIte, Array.getElem?_ofFn]
    rfl

/-- Propagate a word over deferred equality links, consuming each adjacency list once. -/
@[inline] def spread : Nat → List Nat → BF64.WordExt3 → WordMemory n → Except Error (WordMemory n)
  | _, [], _, memory => .ok memory
  | 0, _ :: _, _, _ => .error .fuel
  | fuel + 1, i :: todo, value, memory =>
    if h : i < n then
      if memory.initialized[i]! ≠ 0 ∧ memory.word ⟨i, h⟩ ≠ value then .error .conflict
      else spread fuel (memory.links[i] ++ todo) value (memory.setWord ⟨i, h⟩ value)
    else .error .address

/-- A packed write has exactly the reference propagation semantics for every fuel and graph. -/
theorem spread_eq (fuel : Nat) (todo : List Nat) (value : BF64.WordExt3) (memory : WordMemory n) :
    (spread fuel todo value memory).map view = memory.view.spread fuel todo value.toField := by
  induction fuel generalizing todo memory with
  | zero => cases todo <;> rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons i todo =>
      rw [spread, Memory.spread]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte, view, Array.getElem?_ofFn]
        by_cases hz : memory.initialized[i]! = 0
        · simp only [cell, hz, ite_true]
          simp only [ne_eq, not_true_eq_false, false_and, ite_false]
          rw [ih, view_setWord]
          rfl
        · by_cases he : memory.word ⟨i, hi⟩ = value
          · simp only [cell, hz, ite_false, he, ne_eq, not_true_eq_false, and_false]
            rw [ih, view_setWord]
            rfl
          · have hfield : (memory.word ⟨i, hi⟩).toField ≠ value.toField :=
              fun h => he (BF64.WordExt3.toField_injective h)
            simp only [cell, hz, ite_false, he, hfield, ne_eq, not_false_eq_true, and_self]
            rfl
      · simp only [hi, ↓reduceDIte, view, Array.getElem?_ofFn]
        rfl

/-- Check a direct write before entering propagation for its deferred neighbors. -/
@[inline] def write (memory : WordMemory n) (i : Nat) (value : BF64.WordExt3) :
    Except Error (WordMemory n) :=
  if h : i < n then
    if memory.initialized[i]! ≠ 0 ∧ memory.word ⟨i, h⟩ ≠ value then .error .conflict
    else
      let todo := memory.links[i]
      let fuel := memory.linkCount
      let next := memory.setWord ⟨i, h⟩ value
      match todo with
      | [] => .ok next
      | todo => spread fuel todo value next
  else .error .address

/-- Direct writes implement precisely the first propagation step, including every failure. -/
theorem write_spread_eq (memory : WordMemory n) (i : Nat) (value : BF64.WordExt3) :
    memory.write i value = spread (memory.linkCount + 1) [i] value memory := by
  rw [write, spread]
  split
  · split
    · rfl
    · simp only [List.append_nil]
      cases memory.links[i] with
      | nil => cases memory.linkCount <;> rfl
      | cons => rfl
  · rfl

/-- The packed write operation preserves all reference successes and errors. -/
theorem write_eq (memory : WordMemory n) (i : Nat) (value : BF64.WordExt3) :
    (memory.write i value).map view = memory.view.write i value.toField := by
  rw [write_spread_eq]
  exact spread_eq _ _ _ _

/-- Replace one adjacency list without touching packed values, flags or counts. -/
@[inline] def setLinks (memory : WordMemory n) (i : Fin n) (links : List Nat) : WordMemory n :=
  {memory with links := memory.links.set i.val links}

/-- Adjacency updates affect exactly their interpreted cell. -/
theorem cell_setLinks (memory : WordMemory n) (i j : Fin n) (links : List Nat) :
    (memory.setLinks i links).cell j = if i = j then {memory.cell i with links := links} else memory.cell j := by
  by_cases he : i = j
  · subst j
    simp only [cell, setLinks, Vector.getElem_set_self, ite_true, word]
    rfl
  · have hij : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp only [cell, setLinks, Vector.getElem_set, hij, he, ite_false, word]
    rfl

/-- Adjacency updates implement reference cell updates. -/
theorem view_setLinks (memory : WordMemory n) (i : Fin n) (links : List Nat) :
    (memory.setLinks i links).view =
      { memory.view with cells := memory.view.cells.set! i.val ({memory.cell i with links := links}) } := by
  unfold view
  congr 1
  apply Array.ext
  · simp only [Array.size_ofFn, Array.size_set!]
  · intro j hj hj'
    have hjn : j < n := by simpa only [Array.size_ofFn] using hj
    simp only [Array.getElem_ofFn, cell_setLinks, Array.set!_eq_setIfInBounds, Fin.ext_iff]
    rw [Array.getElem_setIfInBounds (by simpa only [Array.size_ofFn] using hjn)]
    simp only [Array.getElem_ofFn]

/-- Replace one natural multiplicity without changing its value or deferred equalities. -/
@[inline] def setCount (memory : WordMemory n) (i : Fin n) (count : Nat) : WordMemory n :=
  {memory with counts := memory.counts.set i.val count}

/-- Multiplicity updates affect exactly their interpreted cell. -/
theorem cell_setCount (memory : WordMemory n) (i j : Fin n) (count : Nat) :
    (memory.setCount i count).cell j = if i = j then {memory.cell i with count := count} else memory.cell j := by
  by_cases he : i = j
  · subst j
    simp only [cell, setCount, Vector.getElem_set_self, ite_true, word]
    rfl
  · have hij : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp only [cell, setCount, Vector.getElem_set, hij, he, ite_false, word]
    rfl

/-- Multiplicity updates implement reference cell updates. -/
theorem view_setCount (memory : WordMemory n) (i : Fin n) (count : Nat) :
    (memory.setCount i count).view =
      { memory.view with cells := memory.view.cells.set! i.val ({memory.cell i with count := count}) } := by
  unfold view
  congr 1
  apply Array.ext
  · simp only [Array.size_ofFn, Array.size_set!]
  · intro j hj hj'
    have hjn : j < n := by simpa only [Array.size_ofFn] using hj
    simp only [Array.getElem_ofFn, cell_setCount, Array.set!_eq_setIfInBounds, Fin.ext_iff]
    rw [Array.getElem_setIfInBounds (by simpa only [Array.size_ofFn] using hjn)]
    simp only [Array.getElem_ofFn]

/-- Consume one access while returning its exact pre-access field count. -/
@[inline] def bump (cache : Powers) (memory : WordMemory n) (i : Nat) :
    Except Error (K × WordMemory n) :=
  if hi : i < n then
    .ok (cache.get memory.counts[i], memory.setCount ⟨i, hi⟩ (memory.counts[i] + 1))
  else .error .address

/-- Packed memory preserves every sequential access multiplicity. -/
theorem bump_eq (cache : Powers) (memory : WordMemory n) (i : Nat) :
    (memory.bump cache i).map (fun p => (p.1, p.2.view)) = memory.view.bump i := by
  by_cases hi : i < n
  · rw [bump, dite_eq_left hi]
    simp only [Except.map]
    rw [view_setCount]
    simp only [Memory.bump, view, Array.getElem?_ofFn, hi, ↓reduceDIte, cell, Powers.get_eq]
    rfl
  · simp only [bump, Memory.bump, hi, ↓reduceDIte, view, Array.getElem?_ofFn]
    rfl

/-- Equate two packed cells, copying a known side or recording both deferred edges. -/
def equate (memory : WordMemory n) (a b : Nat) : Except Error (WordMemory n) := do
  if ha : a < n then
    if hb : b < n then
      if memory.initialized[a]! ≠ 0 then memory.write b (memory.word ⟨a, ha⟩)
      else if memory.initialized[b]! ≠ 0 then memory.write a (memory.word ⟨b, hb⟩)
      else
        let next := memory.setLinks ⟨a, ha⟩ (b :: memory.links[a])
        return {next.setLinks ⟨b, hb⟩ (a :: next.links[b]) with linkCount := memory.linkCount + 2}
    else throw .address
  else throw .address

/-- Packed optional values preserve the reference unique-unknown inspection. -/
theorem peek_eq (memory : WordMemory n) (i : Nat) :
    (memory.peek i).map BF64.WordExt3.toField = (memory.view.cells[i]?.getD {}).value := by
  unfold peek view
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte, Array.getElem?_ofFn, Option.getD_some, cell]
    split <;> rfl
  · simp only [hi, ↓reduceDIte, Array.getElem?_ofFn, Option.getD_none]
    rfl

/-- Indexed optional reference cells recover their packed cell when in range. -/
theorem view_get? (memory : WordMemory n) (i : Nat) (hi : i < n) :
    memory.view.cells[i]? = some (memory.cell ⟨i, hi⟩) := by
  simp only [view, Array.getElem?_ofFn, hi, ↓reduceDIte]

/-- Out-of-range reference cells are absent. -/
theorem view_get?_none (memory : WordMemory n) (i : Nat) (hi : ¬ i < n) :
    memory.view.cells[i]? = none := by
  simp only [view, Array.getElem?_ofFn, hi, ↓reduceDIte]

/-- Packed deferred equalities preserve copying, aliases, both edges and every error. -/
theorem equate_eq (memory : WordMemory n) (a b : Nat) :
    (memory.equate a b).map view = memory.view.equate a b := by
  by_cases ha : a < n
  · by_cases hb : b < n
    · rw [equate, dite_eq_left ha, dite_eq_left hb, Memory.equate, view_get? _ _ ha, view_get? _ _ hb]
      dsimp only
      by_cases hza : memory.initialized[a]! = 0
      · by_cases hzb : memory.initialized[b]! = 0
        · simp only [hza, hzb, ne_eq, not_true_eq_false, ite_false, cell, ite_true]
          let next := memory.setLinks ⟨a, ha⟩ (b :: memory.links[a])
          have hn : { memory.view with cells := memory.view.cells.set! a ({memory.cell ⟨a, ha⟩ with links := b :: memory.links[a]}) } = next.view :=
            (view_setLinks memory ⟨a, ha⟩ (b :: memory.links[a])).symm
          change Except.ok ({(next.setLinks ⟨b, hb⟩ (a :: next.links[b])).view with linkCount := memory.linkCount + 2}) = _
          rw [view_setLinks]
          change Except.ok _ = Except.ok _
          congr 1
          have hc := congrArg Memory.cells hn
          simp only [cell, hza, ite_true] at hc
          rw [hc]
          simp only [view, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
            Array.getElem?_ofFn, hb, ↓reduceDIte, Option.getD_some]
          rfl
        · simp only [hza, hzb, ne_eq, not_false_eq_true, not_true_eq_false,
            ite_false, ite_true, cell]
          exact write_eq _ _ _
      · simp only [hza, ne_eq, not_false_eq_true, ite_true, cell, ite_false]
        exact write_eq _ _ _
    · rw [equate, dite_eq_left ha, dite_eq_right hb, Memory.equate, view_get? _ _ ha, view_get?_none _ _ hb]
      rfl
  · rw [equate, dite_eq_right ha, Memory.equate, view_get?_none _ _ ha]
    rfl

end WordMemory
end LeanVmSecurity.Prover.Fast
