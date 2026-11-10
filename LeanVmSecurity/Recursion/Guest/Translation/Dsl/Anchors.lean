/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Expressions

/-! Saved-frame anchors retain enclosing source locations independently of helper capture copies. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The active frame is a pure exact pointer and requires no memory addressability premise. -/
theorem Compiler.resolveFrame_current (read : K → Option E) (fp : K) :
    resolveFrame read fp (.frame 1) = some fp := by
  have accessed : (Term.frame 1).eval read fp = some (ofK fp) := by
    simp only [Term.eval, mul_one]
  have inside : IsInK (ofK fp) := (isInK_iff _).mpr ⟨fp, rfl⟩
  have resolved := resolveFrame_of read fp (.frame 1) (ofK fp) accessed inside
  change resolveFrame read fp (.frame 1) = some fp at resolved
  exact resolved

/-- A one-cell saved-frame path reads exactly that pointer cell in the active frame. -/
theorem Compiler.frameTerm_single (read : K → Option E) (fp : K) (offset : Nat) :
    (frameTerm [offset]).eval read fp = read (fp * gpow offset) := by
  rw [frameTerm, frameTerm, load_resolveFrame, resolveFrame_current]
  rfl

/-- A checked saved pointer anchors a complete enclosing environment without resolving any unused buffers. -/
theorem Compiler.resolveFrame_saved (read : K → Option E) (fp parent : K) (offset : Nat)
    (saved : read (fp * gpow offset) = some (ofK parent)) :
    resolveFrame read fp (frameTerm [offset]) = some parent := by
  have accessed := (frameTerm_single read fp offset).trans saved
  have inside : IsInK (ofK parent) := (isInK_iff _).mpr ⟨parent, rfl⟩
  have resolved := resolveFrame_of read fp (frameTerm [offset]) (ofK parent) accessed inside
  change resolveFrame read fp (frameTerm [offset]) = some parent at resolved
  exact resolved

/-- Resolving a saved frame proves the exact embedded pointer value read from the image. -/
theorem Compiler.resolveFrame_exact (read : K → Option E) (fp : K) (frame : Term) (parent : K)
    (resolved : resolveFrame read fp frame = some parent) : frame.eval read fp = some (ofK parent) := by
  obtain ⟨pointer, accessed, rest⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨inside, same⟩ := guard_some rest
  obtain ⟨base, rfl⟩ := (isInK_iff pointer).mp inside
  change some base = some parent at same
  cases same
  exact accessed

/-- Concatenated saved-frame paths interpret the inner path in the exact resolved enclosing frame. -/
theorem Compiler.frameTerm_append (read : K → Option E) (fp parent : K) (outer inner : List Nat)
    (resolved : resolveFrame read fp (frameTerm outer) = some parent) :
    (frameTerm (inner ++ outer)).eval read fp = (frameTerm inner).eval read parent := by
  induction inner with
  | nil =>
    simpa only [List.nil_append, frameTerm, Term.eval, mul_one] using
      resolveFrame_exact read fp (frameTerm outer) parent resolved
  | cons offset rest ih => simp only [List.cons_append, frameTerm, Term.eval, ih]

/-- Saved-frame resolution composes without assuming any frame placement or buffer readability. -/
theorem Compiler.resolveFrame_append (read : K → Option E) (fp parent : K) (outer inner : List Nat)
    (resolved : resolveFrame read fp (frameTerm outer) = some parent) :
    resolveFrame read fp (frameTerm (inner ++ outer)) = resolveFrame read parent (frameTerm inner) := by
  simp only [resolveFrame, frameTerm_append read fp parent outer inner resolved]

/-- Rebasing a descriptor through a resolved anchor preserves its exact partial interpretation. -/
theorem Compiler.Location.anchor_eval (location : Location) (read : K → Option E) (fp parent : K)
    (path : List Nat) (resolved : resolveFrame read fp (frameTerm path) = some parent) :
    (location.anchor path).eval read fp = location.eval read parent := by
  cases location with
  | scalar offset | stack offset size => simp only [anchor, eval, resolved]; rfl
  | computed term =>
    exact congrArg (Option.map Value.scalar)
      (Term.inFrame_sound (frameTerm path) term read fp parent (resolveFrame_exact read fp _ parent resolved))
  | constant => rfl
  | address base exponent run =>
    cases base with
    | none => rfl
    | some offset => simp only [anchor, eval, resolved]; rfl
  | anchoredScalar previous offset =>
    simp only [anchor, eval, resolveFrame_append read fp parent path previous resolved]
  | anchoredStack previous offset size =>
    simp only [anchor, eval, resolveFrame_append read fp parent path previous resolved]
  | anchoredAddress previous offset exponent run =>
    simp only [anchor, eval, resolveFrame_append read fp parent path previous resolved]

/-- Anchoring preserves fallback shapes without asserting that unavailable source cells are readable. -/
theorem Compiler.Location.anchor_default (location : Location) (path : List Nat) :
    (location.anchor path).defaultValue = location.defaultValue := by
  cases location <;> try rfl
  case address base exponent run => cases base <;> rfl

/-- A saved-frame anchor retains the independent integer reading of every binding. -/
def Compiler.FrameBinding.anchor (binding : FrameBinding) (path : List Nat) : FrameBinding :=
  { binding with location := binding.location.anchor path }

/-- Anchored total source bindings agree exactly with their original enclosing-frame values. -/
theorem Compiler.FrameBinding.anchor_total (binding : FrameBinding) (path : List Nat)
    (read : K → Option E) (fp parent : K)
    (resolved : resolveFrame read fp (frameTerm path) = some parent) :
    (binding.anchor path).total read fp = binding.total read parent := by
  simp only [anchor, total, binding.location.anchor_eval read fp parent path resolved,
    binding.location.anchor_default path]

/-- Retain the complete lexical environment through a finite symbolic saved-frame path. -/
def FrameMap.anchor (map : FrameMap) (path : List Nat) : FrameMap :=
  map.map fun (name, binding) => (name, binding.anchor path)

/-- Anchored environments retain all enclosing names and exact physical values, including shadowing. -/
theorem FrameMap.anchor_environment (map : FrameMap) (path : List Nat) (read : K → Option E) (fp parent : K)
    (resolved : Compiler.resolveFrame read fp (Compiler.frameTerm path) = some parent) :
    (map.anchor path).environment read fp = map.environment read parent := by
  simp only [FrameMap.anchor, environment, List.map_map]
  apply List.map_congr_left
  intro entry _
  exact congrArg (fun value => (entry.1, value)) (entry.2.anchor_total path read fp parent resolved)

/-- Exact source-environment representation transports through the actual saved enclosing frame. -/
theorem FrameMap.Represents.anchor {map : FrameMap} {env : Env} {read : K → Option E} {parent fp : K}
    (represents : map.Represents env read parent) (path : List Nat)
    (resolved : Compiler.resolveFrame read fp (Compiler.frameTerm path) = some parent) :
    (map.anchor path).Represents env read fp := by
  intro name
  rw [← FrameMap.lookup_environment, map.anchor_environment path read fp parent resolved]
  exact (represents name).trans (map.lookup_environment read parent name).symm

end LeanVmSecurity.Recursion.Translation.Dsl
