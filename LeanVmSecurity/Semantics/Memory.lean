/-
Copyright (c) 2026 zkSecurity.
Adapted from leanerVM (Apache-2.0).
  LeanVmSecurity.Semantics.Memory

  Exponent addressing, the committed memory image, and the two-cell public input.
-/

module

public import LeanVmSecurity.Field.Generator

/-!
# Committed memory and public input

A memory image fixes every word before execution. Reads use a bounded discrete logarithm;
the executable checker refines this specification with a checked address search.
The public input occupies the first two cells, with two 64-bit limbs per cell.
-/

namespace LeanVmSecurity.Semantics

open LeanVmSecurity.Field

/-! ## Exponent addressing -/

public section

open Classical in
/-- The bounded discrete logarithm: `some i` when `a = g ^ i` with `i < 2 ^ κ`, else `none`.
The index is chosen, not computed, so the specification cannot be run; not exposed, so importers
use it through `gLog?_spec`. -/
noncomputable def gLog? (κ : ℕ) (a : K) : Option (Fin (2 ^ κ)) :=
  if h : ∃ i : Fin (2 ^ κ), a = gpow i then some (Classical.choose h) else none

end

@[expose] public section

/-! ## The memory image -/

/-- The committed memory: `2 ^ κ` words of `E`, by logical index. -/
abbrev MemImage (κ : ℕ) : Type := Fin (2 ^ κ) → E

/-- Read the word at address `a`: `some (L i)` when `a = g ^ i`, `none` otherwise. -/
noncomputable def MemImage.read {κ : ℕ} (L : MemImage κ) (a : K) : Option E :=
  (gLog? κ a).map L

/-- Read a word as three limbs, returning zeros when the address is invalid. -/
noncomputable def MemImage.limbsAt {κ : ℕ} (L : MemImage κ) (a : K) : Vector K 3 :=
  match L.read a with
  | some v => #v[v.limb 0, v.limb 1, v.limb 2]
  | none => #v[0, 0, 0]

/-- The two limbs of the canonical word at `a`, zero when there is none: `read`, read back into
a `KECCAK` row's cell column; specified by `ofCell_cellAt`. -/
noncomputable def MemImage.cellAt {κ : ℕ} (L : MemImage κ) (a : K) : Vector K 2 :=
  match L.read a with
  | some v => #v[v.limb 0, v.limb 1]
  | none => #v[0, 0]

/-! ## The public input -/

/-- The 256-bit public input as four `K` lanes (specification §2). -/
structure PublicInput where
  /-- `input₀, …, input₃`. -/
  lanes : Fin 4 → K
  deriving DecidableEq

/-- The first memory word, `input₀ + input₁·y`. -/
def PublicInput.word0 (p : PublicInput) : E := E.ofLimbs (p.lanes 0) (p.lanes 1) 0

/-- The second memory word, `input₂ + input₃·y`. -/
def PublicInput.word1 (p : PublicInput) : E := E.ofLimbs (p.lanes 2) (p.lanes 3) 0

/-! ## Load-bearing lemmas -/

/-- The specification of `gLog?`: on an address space of at most `2 ^ 63` cells, so that
`2 ^ κ ≤ orderOf g`, `gLog? κ a = some i` exactly when `a = g ^ i`. -/
theorem gLog?_spec {κ : ℕ} (hκ : κ < 64) {a : K} {i : Fin (2 ^ κ)} :
    gLog? κ a = some i ↔ a = gpow i := by
  unfold gLog?
  split_ifs with h
  · have hc := Classical.choose_spec h
    constructor
    · intro hi
      obtain rfl := Option.some.inj hi
      exact hc
    · intro hi
      have hbound : 2 ^ κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hj : ((Classical.choose h : Fin (2 ^ κ)) : ℕ) < 2 ^ 64 - 1 := by
        have := (Classical.choose h).isLt; omega
      have hi' : (i : ℕ) < 2 ^ 64 - 1 := by have := i.isLt; omega
      exact congrArg some (Fin.ext (gpow_injOn hj hi' (hc.symm.trans hi)))
  · exact ⟨fun hi ↦ (nomatch hi), fun hi ↦ absurd ⟨i, hi⟩ h⟩

/-- `gLog?` fails exactly on the addresses that are no power below `2 ^ κ`; no size bound is
needed. -/
theorem gLog?_eq_none_iff {κ : ℕ} {a : K} :
    gLog? κ a = none ↔ ∀ i : Fin (2 ^ κ), a ≠ gpow i := by
  unfold gLog?
  split_ifs with h
  · exact ⟨fun hn ↦ (nomatch hn), fun hn ↦ absurd h (not_exists.mpr hn)⟩
  · exact ⟨fun _ ↦ not_exists.mp h, fun _ ↦ rfl⟩

/-- `0` is never an address, whatever the size. -/
theorem gLog?_zero (κ : ℕ) : gLog? κ 0 = none :=
  gLog?_eq_none_iff.mpr fun i h ↦ gpow_ne_zero i h.symm

/-- A power past the end is no address: `g ^ j` with `2 ^ κ ≤ j < orderOf g` has no index. -/
theorem gLog?_gpow_eq_none {κ j : ℕ} (hj : 2 ^ κ ≤ j) (hj' : j < 2 ^ 64 - 1) :
    gLog? κ (gpow j) = none :=
  gLog?_eq_none_iff.mpr fun i h ↦ by
    have hi : (i : ℕ) < 2 ^ 64 - 1 := by have := i.isLt; omega
    have := gpow_injOn hj' hi h
    have := i.isLt
    omega

/-- Reading at the address of index `i` gives word `i`. -/
theorem MemImage.read_gpow {κ : ℕ} (hκ : κ < 64) (L : MemImage κ) (i : Fin (2 ^ κ)) :
    L.read (gpow i) = some (L i) := by
  rw [MemImage.read, (gLog?_spec hκ).mpr rfl, Option.map_some]

/-- A successful read is the word of the address's index. -/
theorem MemImage.read_eq_some_iff {κ : ℕ} (hκ : κ < 64) (L : MemImage κ) {a : K} {v : E} :
    L.read a = some v ↔ ∃ i : Fin (2 ^ κ), a = gpow i ∧ L i = v := by
  simp only [MemImage.read, Option.map_eq_some_iff, gLog?_spec hκ]

/-- A read fails exactly at the addresses that are no power below `2 ^ κ`. -/
theorem MemImage.read_eq_none_iff {κ : ℕ} (L : MemImage κ) {a : K} :
    L.read a = none ↔ ∀ i : Fin (2 ^ κ), a ≠ gpow i := by
  rw [MemImage.read, Option.map_eq_none_iff, gLog?_eq_none_iff]

/-- Address zero reads nothing. -/
theorem MemImage.read_zero {κ : ℕ} (L : MemImage κ) : L.read 0 = none := by
  rw [MemImage.read, gLog?_zero, Option.map_none]

/-- The limbs read back at an address that holds a word form that word. -/
theorem MemImage.ofLimbs_limbsAt {κ : ℕ} {L : MemImage κ} {a : K} {v : E}
    (h : L.read a = some v) :
    E.ofLimbs (L.limbsAt a)[0] (L.limbsAt a)[1] (L.limbsAt a)[2] = v := by
  unfold MemImage.limbsAt
  rw [h]
  exact ofLimbs_limb v

/-- The low limb read back at an address that holds a word is the word's. -/
theorem MemImage.limbsAt_getElem_zero {κ : ℕ} {L : MemImage κ} {a : K} {v : E}
    (h : L.read a = some v) : (L.limbsAt a)[0] = v.limb 0 := by
  unfold MemImage.limbsAt
  rw [h]
  rfl

/-- The two limbs read back at an address that holds a canonical word form that word. -/
theorem MemImage.ofCell_cellAt {κ : ℕ} {L : MemImage κ} {a : K} {v : E}
    (h : L.read a = some v) (hc : IsCanonical128 v) : E.ofCell (L.cellAt a) = v := by
  unfold MemImage.cellAt
  rw [h]
  show E.ofLimbs (v.limb 0) (v.limb 1) 0 = v
  calc E.ofLimbs (v.limb 0) (v.limb 1) 0 = E.ofLimbs (v.limb 0) (v.limb 1) (v.limb 2) := by
        rw [show v.limb 2 = 0 from hc]
    _ = v := ofLimbs_limb v

/-- The two words determine the input: no lane is dropped or shared. -/
theorem PublicInput.words_injective :
    Function.Injective fun p : PublicInput ↦ (p.word0, p.word1) := by
  rintro ⟨p⟩ ⟨q⟩ h
  simp only [Prod.mk.injEq, PublicInput.word0, PublicInput.word1] at h
  congr 1
  funext i
  fin_cases i
  · simpa using congrArg (fun z : E ↦ z.limb 0) h.1
  · simpa using congrArg (fun z : E ↦ z.limb 1) h.1
  · simpa using congrArg (fun z : E ↦ z.limb 0) h.2
  · simpa using congrArg (fun z : E ↦ z.limb 1) h.2

end
end LeanVmSecurity.Semantics
