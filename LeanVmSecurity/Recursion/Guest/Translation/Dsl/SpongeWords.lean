/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ScalarMessage

/-! Complete sponge messages retain their original source words and independently checked canonicality. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SpongeWords
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Every ordered source word has its own physical expression and canonicality certificate. -/
structure Certificate where
  /-- The complete original source length. -/
  count : Nat
  /-- Each original source word retains its own symbolic operand. -/
  terms : Fin count → Term
  /-- Bind the original source expression to every selected physical operand. -/
  words : ScalarMessage.Evidence count
  /-- No source word has an unchecked third coefficient. -/
  canonical : Fin count → EqualityProof

/-- Complete messages check every word and every top coefficient without eager reads of unrelated advice. -/
def check (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr) (certificate : Certificate) : Bool :=
  ScalarMessage.check ast map premises expression certificate.count certificate.terms certificate.words &&
    (List.finRange certificate.count).all fun i =>
      checkTermEq premises (.limb (certificate.terms i) 2) (.constant 0) (certificate.canonical i)

/-- A checked zero top coefficient supplies the exact defined canonical source word. -/
theorem canonical_sound (premises : List Equation) (term : Term) (proof : EqualityProof)
    (checked : checkTermEq premises (.limb term 2) (.constant 0) proof = true)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    ∃ value, term.eval read fp = some value ∧ IsCanonical128 value := by
  obtain ⟨x, left, right⟩ := checkTermEq_sound premises _ _ proof read fp valid checked
  have zero : x = 0 := Option.some.inj right.symm
  obtain ⟨value, accessed, same⟩ := Option.map_eq_some_iff.mp left
  refine ⟨value, accessed, ?_⟩
  change value.limb 2 = 0
  apply ofK_injective
  exact same.trans zero

/-- Accepted message checking reconstructs the complete ordered source value on the identical image. -/
theorem sound (ast : Ast) (map : FrameMap) (premises : List Equation) (expression : Expr) (certificate : Certificate)
    (checked : check ast map premises expression certificate = true)
    (read : K → Option E) (fp : K) (env : Env) (represented : map.Represents env read fp)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    ∃ value cells, Eval ast read env expression value ∧ words read value = some (List.ofFn cells) ∧
      (∀ i, (certificate.terms i).eval read fp = some (cells i)) ∧
      (∀ i, IsCanonical128 (cells i)) := by
  simp only [check, Bool.and_eq_true] at checked
  have canonical : ∀ i, ∃ value, (certificate.terms i).eval read fp = some value ∧ IsCanonical128 value := by
    intro i
    exact canonical_sound premises _ _ (List.all_eq_true.mp checked.2 i (List.mem_finRange i)) read fp valid
  choose cells accessed isCanonical using canonical
  obtain ⟨value, evaluated, sourceWords⟩ := ScalarMessage.sound ast map premises expression certificate.count
    certificate.terms certificate.words checked.1 read fp env represented valid cells accessed
  exact ⟨value, cells, evaluated, sourceWords, accessed, isCanonical⟩

end LeanVmSecurity.Recursion.Translation.Dsl.SpongeWords
