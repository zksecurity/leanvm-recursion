/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FiniteRoots
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FrameCheck

/-! Four-byte source counters retain explicit proofs that every unused cell bit is zero. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.ByteBound
open LeanVmSecurity.Field

/-- A four-byte counter has no bits outside the low thirty-two coefficients. -/
def Within32 (value : E) : Prop :=
  value.limb 1 = 0 ∧ value.limb 2 = 0 ∧ (value.limb 0).toBitVec >>> 32 = 0

deriving instance Decidable for Within32

/-- XOR of four-byte counters preserves every zero upper coefficient. -/
theorem Within32.add (a b : E) (left : Within32 a) (right : Within32 b) : Within32 (a + b) := by
  rcases left with ⟨a1, a2, a0⟩
  rcases right with ⟨b1, b2, b0⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [limb_add, a1, b1, zero_add]
  · rw [limb_add, a2, b2, zero_add]
  · rw [limb_add, BF64.add_def]
    simp only [BF64.toBitVec_ofBitVec, BitVec.ushiftRight_xor_distrib, a0, b0, BitVec.xor_self]
    rfl

/-- Finite byte choices and exact source equalities establish counter widths without trusting their generator. -/
inductive Evidence where
  /-- Literal bits are checked computationally, including all three coefficients. -/
  | literal (value : E)
  /-- Field addition is bitwise XOR in every coefficient. -/
  | add (left right : Evidence)
  /-- Distribution preserves the original Horner expression while checking both scaled summands. -/
  | distribute (a b factor : Term) (left right : Evidence)
  /-- Exact equality retains the original source endpoint. -/
  | equal (proof : EqualityProof) (source : Evidence)
  /-- Every possible bounded source selector has its own checked width derivation. -/
  | cases (selector : Term) (capacity : Nat) (value : Term) (roots : EqualityProof)
      (branches : Fin capacity → Evidence)

/-- Every accepted width derivation retains the exact term whose upper bytes are zero. -/
def Evidence.check (premises : List Equation) : Evidence → Option Term
  | .literal value => do
    guard (Within32 value)
    pure (.constant value)
  | .add left right => do
    pure (.add (← left.check premises) (← right.check premises))
  | .distribute a b factor left right => do
    guard ((← left.check premises) = .mul a factor)
    guard ((← right.check premises) = .mul b factor)
    pure (.mul (.add a b) factor)
  | .equal proof source => do
    let actual ← source.check premises
    let equation ← proof.check premises
    guard (equation.right = actual)
    pure equation.left
  | .cases selector capacity value roots branches => do
    guard (0 < capacity ∧ capacity ≤ 256)
    guard (checkTermEq premises (FiniteRoots.term selector 0 capacity) (.constant 0) roots)
    guard ((List.finRange capacity).all fun i =>
      (branches i).check (premises ++ [⟨selector, .constant (ofK (gpow i.val))⟩]) == some value)
    pure value

/-- A finite checked width derivation proves definedness and every zero upper bit on the identical image. -/
theorem Evidence.sound (premises : List Equation) (certificate : Evidence) (term : Term)
    (checked : certificate.check premises = some term) (read : K → Option E) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds read fp) :
    ∃ value, term.eval read fp = some value ∧ Within32 value := by
  induction certificate generalizing premises term with
  | literal value =>
    obtain ⟨within, same⟩ := guard_some checked
    cases same
    exact ⟨value, rfl, within⟩
  | add left right ihLeft ihRight =>
    obtain ⟨a, leftChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, rightChecked, same⟩ := Option.bind_eq_some_iff.mp tail
    cases same
    obtain ⟨x, hx, wx⟩ := ihLeft premises a leftChecked valid
    obtain ⟨y, hy, wy⟩ := ihRight premises b rightChecked valid
    refine ⟨x + y, ?_, wx.add x y wy⟩
    simp only [Term.eval, hx, hy]
    rfl
  | distribute a b factor left right ihLeft ihRight =>
    obtain ⟨actualLeft, leftChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨leftSame, tail⟩ := guard_some tail
    obtain ⟨actualRight, rightChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨rightSame, same⟩ := guard_some tail
    cases same
    subst actualLeft
    subst actualRight
    obtain ⟨x, hx, wx⟩ := ihLeft premises _ leftChecked valid
    obtain ⟨y, hy, wy⟩ := ihRight premises _ rightChecked valid
    obtain ⟨av, accessedA, rest⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨fv, accessedFactor, productA⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bv, accessedB, rest⟩ := Option.bind_eq_some_iff.mp hy
    rw [accessedFactor] at rest
    change some (av * fv) = some x at productA
    change some (bv * fv) = some y at rest
    injection productA with sameX
    injection rest with sameY
    subst x
    subst y
    refine ⟨av * fv + bv * fv, ?_, Within32.add _ _ wx wy⟩
    simp only [Term.eval, accessedA, accessedB, accessedFactor]
    exact congrArg some (add_mul av bv fv)
  | equal proof source ih =>
    obtain ⟨actual, sourceChecked, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨equation, equationChecked, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨sameRight, same⟩ := guard_some tail
    cases same
    obtain ⟨value, accessed, within⟩ := ih premises actual sourceChecked valid
    obtain ⟨word, leftRead, rightRead⟩ := proof.check_sound premises read fp valid equation equationChecked
    rw [sameRight, accessed] at rightRead
    cases rightRead
    exact ⟨value, leftRead, within⟩
  | cases selector capacity value roots branches ih =>
    obtain ⟨_, tail⟩ := guard_some checked
    obtain ⟨rootChecked, tail⟩ := guard_some tail
    obtain ⟨all, same⟩ := guard_some tail
    cases same
    obtain ⟨chosen, bound, selected⟩ := FiniteRoots.sound selector capacity read fp
      (checkTermEq_sound premises _ _ roots read fp valid rootChecked)
    let i : Fin capacity := ⟨chosen, bound⟩
    have branch := List.all_eq_true.mp all i (List.mem_finRange i)
    have accepted : (branches i).check (premises ++ [⟨selector, .constant (ofK (gpow i.val))⟩]) = some value := by
      simpa only [beq_iff_eq] using branch
    apply ih i _ _ accepted
    intro equation member
    rcases List.mem_append.mp member with old | fresh
    · exact valid equation old
    · have same : equation = ⟨selector, .constant (ofK (gpow i.val))⟩ := List.mem_singleton.mp fresh
      subst equation
      exact ⟨ofK (gpow chosen), selected, rfl⟩

end LeanVmSecurity.Recursion.Translation.Dsl.ByteBound
