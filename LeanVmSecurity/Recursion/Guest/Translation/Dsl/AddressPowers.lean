/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ExponentRange
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots

/-! Actual indirect accesses certify nonzero base-field pointers in the committed memory image. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.AddressPowers
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A readable pointer belongs to the multiplicative group of the base field. -/
def equation (pointer : Term) : Equation := ⟨.pow pointer (2 ^ 64 - 1), .constant 1⟩

/-- An empty list imposes no pointer restriction; a nonempty list retains the exact pointer-group equation. -/
def whenNonempty (pointer count : Term) : Equation :=
  ⟨.mul (.pow (.add count (.constant 1)) (2 ^ 192 - 1))
    (.add (.pow pointer (2 ^ 64 - 1)) (.constant 1)), .constant 0⟩

/-- A successful indirect read excludes zero even when its source offset is scaled. -/
theorem load_sound {κ : Nat} (image : MemImage κ) (small : κ < 64) (fp : K)
    (pointer : Term) (offset : K) (word : E)
    (accessed : (Term.load pointer offset).eval image.read fp = some word) :
    (equation pointer).Holds image.read fp := by
  obtain ⟨p, pointerRead, rest⟩ := Option.bind_eq_some_iff.mp accessed
  have inside : IsInK p := by
    by_contra h
    simp only [guard, h, ↓reduceIte] at rest
    contradiction
  obtain ⟨base, rfl⟩ := (isInK_iff _).mp inside
  have allowed : (guard (IsInK (ofK base)) : Option Unit) = some () := by
    simp only [guard, inside, ↓reduceIte, pure]
  rw [allowed] at rest
  change image.read (base * offset) = some word at rest
  obtain ⟨index, same, _⟩ := (image.read_eq_some_iff small).mp rest
  have nonzero : base ≠ 0 := by
    intro zero
    have impossible : gpow index = 0 := by simpa only [zero, zero_mul] using same.symm
    exact gpow_ne_zero index impossible
  have power := FiniteField.pow_card_sub_one_eq_one base nonzero
  simp only [BF64.card_bf64] at power
  refine ⟨1, ?_, rfl⟩
  change (pointer.eval image.read fp).map (· ^ (2 ^ 64 - 1)) = some 1
  rw [pointerRead]
  exact congrArg some (by
    change (algebraMap K E base) ^ (2 ^ 64 - 1) = 1
    rw [← map_pow, power, map_one])

/-- Defined compound operands retain all actual indirect accesses nested inside them. -/
def termFacts (term : Term) : List Equation := match term with
  | .load pointer _ => equation pointer :: termFacts pointer
  | .add left right | .mul left right => termFacts left ++ termFacts right
  | .pow base _ | .limb base _ | .roots base _ _ => termFacts base
  | _ => []

/-- Every emitted pointer-group equation follows from a defined original operand. -/
theorem termFacts_sound {κ : Nat} (image : MemImage κ) (small : κ < 64) (fp : K)
    (term : Term) (value : E) (accessed : term.eval image.read fp = some value) :
    ∀ extra ∈ termFacts term, extra.Holds image.read fp := by
  induction term generalizing value with
  | constant | «local» | frame => intro extra member; cases member
  | load pointer offset ih =>
    intro extra member
    rcases List.mem_cons.mp member with rfl | nested
    · exact load_sound image small fp pointer offset value accessed
    · obtain ⟨p, read, _⟩ := Option.bind_eq_some_iff.mp accessed
      exact ih p read extra nested
  | add left right ihLeft ihRight | mul left right ihLeft ihRight =>
    intro extra member
    obtain ⟨a, readLeft, rest⟩ := Option.bind_eq_some_iff.mp accessed
    obtain ⟨b, readRight, _⟩ := Option.bind_eq_some_iff.mp rest
    rcases List.mem_append.mp member with leftMember | rightMember
    · exact ihLeft a readLeft extra leftMember
    · exact ihRight b readRight extra rightMember
  | pow base exponent ih | limb base exponent ih | roots base _ exponent ih =>
    obtain ⟨a, read, _⟩ := Option.map_eq_some_iff.mp accessed
    exact ih a read

/-- An exact finite generator interval supplies the base-field group equation without enumerating its roots. -/
def rootFacts (source : Equation) : List Equation := match source with
  | ⟨.roots value 0 _, .constant zero⟩ => if zero == 0 then [equation value] else []
  | _ => []

/-- Every finite-root group consequence retains the original equation and its actual source value. -/
theorem rootFacts_sound (source : Equation) (read : K → Option E) (fp : K)
    (valid : source.Holds read fp) : ∀ extra ∈ rootFacts source, extra.Holds read fp := by
  rcases source with ⟨left, right⟩
  cases left <;> try (intro extra member; cases member)
  case roots value start count =>
    cases start <;> try (intro extra member; cases member)
    cases right <;> try (intro extra member; cases member)
    case constant zero =>
      by_cases equal : zero = 0
      · subst zero
        intro extra member
        have same : extra = equation value := by simpa only [rootFacts, beq_self_eq_true, ↓reduceIte, List.mem_singleton] using member
        subst extra
        obtain ⟨exponent, _, accessed⟩ := FiniteRoots.sound value count read fp valid
        have power := FiniteField.pow_card_sub_one_eq_one (gpow exponent) (gpow_ne_zero exponent)
        simp only [BF64.card_bf64] at power
        refine ⟨1, ?_, rfl⟩
        change (value.eval read fp).map (· ^ (2 ^ 64 - 1)) = some 1
        rw [accessed]
        exact congrArg some (by
          change (algebraMap K E (gpow exponent)) ^ (2 ^ 64 - 1) = 1
          rw [← map_pow, power, map_one])
      · intro extra member
        simp only [rootFacts, beq_iff_eq, equal, ↓reduceIte, List.not_mem_nil] at member

/-- Original premise indices are preserved while exact pointer-group consequences are appended once. -/
def facts (premises : List Equation) : List Equation :=
  appendEquations premises (premises.flatMap fun eq => termFacts eq.left ++ termFacts eq.right ++ rootFacts eq)

/-- Image closure derives its new equations only from accesses already present in established premises. -/
theorem sound (premises : List Equation) {κ : Nat} (image : MemImage κ)
    (memoryBound : κ ≤ maxLogMem) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp) :
    ∀ eq ∈ facts premises, eq.Holds image.read fp := by
  intro eq member
  rcases appendEquations_mem premises _ eq member with original | derived
  · exact valid eq original
  · obtain ⟨source, selected, consequence⟩ := List.mem_flatMap.mp derived
    obtain ⟨value, left, right⟩ := valid source selected
    have small : κ < 64 := by change κ ≤ 32 at memoryBound; omega
    rcases List.mem_append.mp consequence with accesses | roots
    · rcases List.mem_append.mp accesses with leftMember | rightMember
      · exact termFacts_sound image small fp source.left value left eq leftMember
      · exact termFacts_sound image small fp source.right value right eq rightMember
    · exact rootFacts_sound source image.read fp (valid source selected) eq roots

end LeanVmSecurity.Recursion.Translation.Dsl.AddressPowers
