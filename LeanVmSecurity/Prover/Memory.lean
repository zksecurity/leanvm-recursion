/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Semantics.Executable
public import Std.Data.HashMap.Basic

/-! Checked exponent-address lookup and write-once memory for witness generation. -/

@[expose] public section
namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Failures of witness construction, including rejected uninitialized reads. -/
inductive Error where
  | address | uninitialized | conflict | notInK | notCanonical | zeroDivisor
  | fuel | shape | certificate
  deriving DecidableEq, Repr

/-- A reverse index over a fixed, bounded exponent-address space. -/
structure Addresses where
  /-- Address-space exponent. -/
  logSize : Nat
  /-- Polynomial-basis word to candidate exponent. -/
  index : Std.HashMap Nat Nat

/-- Build the address index once, advancing consecutive powers by multiplication by `g`. -/
def Addresses.build (logSize : Nat) : Addresses := Id.run do
  let mut index : Std.HashMap Nat Nat := {}
  let mut power : K := 1
  for i in [0:2 ^ logSize] do
    index := index.insert power.toBitVec.toNat i
    power := g * power
  return ⟨logSize, index⟩

/-- Check both the range and the exact address of every reverse-index hit. -/
def Addresses.lookup (book : Addresses) (address : K) : Option (Fin (2 ^ book.logSize)) := do
  let i ← book.index[address.toBitVec.toNat]?
  if h : i < 2 ^ book.logSize ∧ gpow i = address then some ⟨i, h.1⟩ else none

/-- A successful address lookup always denotes the requested exponent address. -/
theorem Addresses.lookup_sound (book : Addresses) (address : K)
    (i : Fin (2 ^ book.logSize)) (h : book.lookup address = some i) : address = gpow i := by
  unfold lookup at h
  cases hi : book.index[address.toBitVec.toNat]? with
  | none => simp only [hi, Option.bind_eq_bind, Option.bind_none] at h; cases h
  | some j =>
    simp only [hi, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    next hj => cases h; exact hj.2.symm
    next => cases h

/-- A checked indexed read refines the specification's image read. -/
theorem Addresses.read_eq_spec (book : Addresses) (hsize : book.logSize < 64)
    (image : MemImage book.logSize) (address : K) (i : Fin (2 ^ book.logSize))
    (h : book.lookup address = some i) : image.read address = some (image i) := by
  rw [MemImage.read, (gLog?_spec hsize).mpr (book.lookup_sound address i h)]
  rfl

/-- One memory cell, including natural read multiplicity and deferred equality links. -/
structure Cell where
  /-- A written word; absent cells have no admissible read value. -/
  value : Option E := none
  /-- Reads emitted so far, including accesses used as stores. -/
  count : Nat := 0
  /-- Cells constrained equal by dereferences before either is written. -/
  links : List Nat := []
  deriving Inhabited

/-- Dense memory with checked exponent-address lookup and deferred write-once equalities. -/
structure Memory where
  /-- The fixed address index, shared by every access in the run. -/
  addresses : Addresses
  /-- One cell per exponent address. -/
  cells : Array Cell
  /-- Number of deferred equality edges inserted in this run. -/
  linkCount : Nat := 0

/-- Allocate the memory cells and their address index once. -/
def Memory.empty (logSize : Nat) : Memory :=
  ⟨Addresses.build logSize, Array.replicate (2 ^ logSize) {}, 0⟩

/-- Resolve an address and reject any index outside the allocated cells. -/
def Memory.resolve (memory : Memory) (address : K) : Except Error Nat := do
  let some i := memory.addresses.lookup address | throw .address
  if i.val < memory.cells.size then return i.val else throw .address

/-- Read an initialized cell; unconstrained reads are rejected. -/
def Memory.read (memory : Memory) (i : Nat) : Except Error E := do
  let some cell := memory.cells[i]? | throw .address
  let some value := cell.value | throw .uninitialized
  return value

/-- Propagate one write over deferred equality links, consuming each cell's links once. -/
def Memory.spread : Nat → List Nat → E → Memory → Except Error Memory
  | _, [], _, memory => .ok memory
  | 0, _ :: _, _, _ => .error .fuel
  | fuel + 1, i :: todo, value, memory => do
    let some cell := memory.cells[i]? | throw .address
    if let some previous := cell.value then
      if previous ≠ value then throw .conflict
    let next := { memory with cells := memory.cells.set! i {cell with value := some value, links := []} }
    spread fuel (cell.links ++ todo) value next

/-- Store a word, checking any previous write and propagating linked equalities. -/
def Memory.write (memory : Memory) (i : Nat) (value : E) : Except Error Memory :=
  memory.spread (memory.linkCount + 1)
    [i] value

/-- Equate two cells, copying a known side or retaining the deferred equality. -/
def Memory.equate (memory : Memory) (a b : Nat) : Except Error Memory := do
  let some ca := memory.cells[a]? | throw .address
  let some cb := memory.cells[b]? | throw .address
  match ca.value, cb.value with
  | some value, _ => memory.write b value
  | _, some value => memory.write a value
  | none, none =>
    let memory := {memory with cells := memory.cells.set! a {ca with links := b :: ca.links}}
    let cell := memory.cells[b]!
    return { memory with
      cells := memory.cells.set! b {cell with links := a :: cell.links}
      linkCount := memory.linkCount + 2 }

/-- Consume one read count; aliased operands receive consecutive counts in access order. -/
def Memory.bump (memory : Memory) (i : Nat) : Except Error (K × Memory) := do
  let some cell := memory.cells[i]? | throw .address
  return (gpow cell.count, {memory with cells := memory.cells.set! i {cell with count := cell.count + 1}})

/-- The final total image, with zero words in cells never written or read. -/
def Memory.words (memory : Memory) : Array E :=
  memory.cells.map fun cell => cell.value.getD 0

end LeanVmSecurity.Prover

namespace LeanVmSecurity.Prover
open LeanVmSecurity.Field

/-- Tail-recursive consecutive-power construction with a reversed accumulator. -/
def powersFrom : Nat → K → List K → List K
  | 0, _, acc => acc.reverse
  | n + 1, power, acc => powersFrom n (g * power) (power :: acc)

/-- The consecutive-power loop materializes exactly the mathematical powers in order. -/
theorem powersFrom_spec (n j : Nat) (acc : List K) :
    powersFrom n (gpow j) acc = acc.reverse ++ List.ofFn (fun i : Fin n => gpow (j + i.val)) := by
  induction n generalizing j acc with
  | zero => simp only [powersFrom, List.ofFn_zero, List.append_nil]
  | succ n ih =>
    rw [powersFrom, ← gpow_succ, ih, List.reverse_cons, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.add_zero, List.append_assoc, List.singleton_append,
      Fin.val_succ, Nat.add_assoc]
    congr 3
    funext i
    congr 1
    omega

/-- A reusable dense consecutive-power table. -/
def powerTable (n : Nat) : Array K := (powersFrom n 1 []).toArray

/-- Cached powers agree with exponent addressing at every bounded coordinate. -/
theorem powerTable_get (n : Nat) (i : Fin n) : (powerTable n)[i.val]?.getD 0 = gpow i.val := by
  have spec := powersFrom_spec n 0 []
  simp only [pow_zero, List.reverse_nil, List.nil_append, Nat.zero_add] at spec
  simp only [powerTable, spec, List.getElem?_toArray, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some]

end LeanVmSecurity.Prover
