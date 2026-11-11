/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.OpeningBounds
public import LeanVmSecurity.Recursion.Guest.DigitShares
public import LeanVmSecurity.Recursion.Guest.RankTableFacts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceIdentity
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameCheck
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Postconditions

/-! An accepted original placement and size prefix exports bounded column dimensions at its exact symbolic pointer. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.OpeningFacts
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.GuestReader

/-- The two source inputs retain scalar locations and their exact absent integer interpretations. -/
def scalarBinding (map : FrameMap) (name : String) : Option Term := do
  let binding ← map.lookup name
  guard (binding.integer = none)
  let .scalar term := binding.location.term | none
  pure term

/-- A checked source binding and defined term fix the whole concrete lexical binding. -/
theorem scalarBinding_sound (map : FrameMap) (name : String) (term : Term)
    (checked : scalarBinding map name = some term) (read : K → Option E) (fp : K) (env : Env)
    (represented : map.Represents env read fp) (value : E) (accessed : term.eval read fp = some value) :
    lookup env name = some ⟨.scalar value, none⟩ := by
  unfold scalarBinding at checked
  obtain ⟨binding, found, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨noInteger, checked⟩ := guard_some checked
  cases actual : binding.location.term with
  | scalar selected =>
    simp only [actual] at checked
    cases checked
    have interpreted : binding.location.eval read fp = some (.scalar value) := by
      rw [← Compiler.Location.term_sound, actual]
      simp only [ValueTerm.eval, accessed, Option.map_some]
    rw [represented name, found, Option.map_some]
    change some (⟨(binding.location.eval read fp).getD binding.location.defaultValue, binding.integer⟩ : Binding) = _
    rw [interpreted, noInteger]
    rfl
  | buffer | bufferAt | heapRun | array => simp only [actual] at checked; cases checked

/-- Every original table equation and both demanded source pointers have explicit independently checked evidence. -/
structure Evidence where
  /-- The original kappa pointer is defined. -/
  kappaDefined : EqualityProof
  /-- The original shared table pointer is defined. -/
  squaresDefined : EqualityProof
  /-- All original square, rank, side and digit-share cells are established. -/
  tables : List Preconditions.Evidence

/-- The exact nine structural column dimensions have bounded exponents. -/
def equations (pointer : Term) : List Equation :=
  (List.finRange 9).map fun j =>
    ⟨FiniteRoots.term
      (.mul (.load pointer (gpow (Placement.sourceIndex j))) (.constant (ofK (gpow (Placement.adjustment j)))))
      0 29, .constant 0⟩

/-- Concrete source consequences require whole-AST identity, exact source input bindings and every table cell. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (evidence : Evidence) : Option (Term × Term) := do
  guard (SourceIdentity.check ast Pinned.source)
  let kappa ← scalarBinding map "kappa_base"
  let squares ← scalarBinding map "g_squares"
  guard (definedBy premises kappa evidence.kappaDefined)
  guard (definedBy premises squares evidence.squaresDefined)
  guard (Postconditions.check premises (RankTable.equations squares) evidence.tables)
  pure (kappa, squares)

/-- The checked original source prefix proves the exact new dimension facts on the same committed image. -/
theorem check_sound (ast : Ast) (map : FrameMap) (premises : List Equation) (evidence : Evidence)
    (kappa squares : Term) (checked : check ast map premises evidence = some (kappa, squares))
    {κ : Nat} (image : MemImage κ) (memoryBound : κ ≤ maxLogMem) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp)
    (valid : ∀ equation ∈ premises, equation.Holds image.read fp)
    (out : Outcome) (source : Block ast image.read env OpeningBounds.fragment out) :
    ∃ after, out = .next after ∧ ∀ equation ∈ equations kappa, equation.Holds image.read fp := by
  unfold check at checked
  obtain ⟨sameAst, checked⟩ := guard_some checked
  obtain ⟨kappaTerm, kappaChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨squareTerm, squareChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨kappaDefined, checked⟩ := guard_some checked
  obtain ⟨squareDefined, checked⟩ := guard_some checked
  obtain ⟨tablesChecked, checked⟩ := guard_some checked
  cases checked
  have identical : ast = Pinned.source := (SourceIdentity.check_iff ast Pinned.source).mp sameAst
  subst ast
  obtain ⟨kappaValue, kappaRead⟩ := definedBy_sound premises _ evidence.kappaDefined image.read fp valid kappaDefined
  obtain ⟨squareValue, squareRead⟩ := definedBy_sound premises _ evidence.squaresDefined image.read fp valid squareDefined
  have kappaBinding := scalarBinding_sound map "kappa_base" kappa kappaChecked image.read fp env represented _ kappaRead
  have squareBinding := scalarBinding_sound map "g_squares" squares squareChecked image.read fp env represented _ squareRead
  have tables := Postconditions.sound premises _ evidence.tables tablesChecked image memoryBound fp valid
  have originalTables := RankTableFacts.transport image.read fp squares squareValue squareRead tables
  have shares := DigitShares.shares_of_equations image.read squareValue originalTables
  obtain ⟨after, outcome, roots⟩ := OpeningBounds.prefix_roots image.read env kappaValue squareValue out
    kappaBinding squareBinding originalTables shares source kappa fp kappaRead
  refine ⟨after, outcome, ?_⟩
  intro equation member
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
  exact roots j

end LeanVmSecurity.Recursion.Translation.Dsl.OpeningFacts
