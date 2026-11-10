/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Frames

/-! Checked by-value copies between exact caller frames and arbitrary advised callee frames. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A cross-frame transfer certifies a scalar equality or both buffer bases and every copied cell. -/
inductive AbiTransferEvidence where
  /-- A scalar equality includes both operands' definedness. -/
  | scalar (proof : EqualityProof)
  /-- Buffer bases must be defined in the base field, even when their width is zero. -/
  | buffer (left right : BaseProof) (cells : List EqualityProof)

/-- Check a base-field derivation against the exact symbolic pointer consumed by the ABI. -/
def checkBase (premises : List Term) (term : Term) (proof : BaseProof) : Bool :=
  match proof.check premises with
  | some actual => decide (actual = term)
  | none => false

/-- Checked base-field evidence supplies the actual pointer value without resolving it in memory. -/
theorem checkBase_sound (premises : List Term) (term : Term) (proof : BaseProof)
    (read : K → Option E) (fp : K) (valid : ∀ term ∈ premises, BaseFact read fp term)
    (checked : checkBase premises term proof = true) :
    ∃ base, term.eval read fp = some (ofK base) := by
  cases hc : proof.check premises with
  | none => simp only [checkBase, hc] at checked; contradiction
  | some actual =>
    simp only [checkBase, hc, decide_eq_true_eq] at checked
    subst actual
    obtain ⟨value, hv, inside⟩ := proof.check_sound premises read fp valid term hc
    obtain ⟨base, rfl⟩ := (isInK_iff _).mp inside
    exact ⟨base, hv⟩

/-- Check every ABI buffer cell with its actual frame pointer and compiler offset. -/
def checkAbiCopies (premises : List Equation) (left right : Term) :
    K → K → Nat → List EqualityProof → Bool
  | _, _, 0, [] => true
  | a, b, n + 1, proof :: rest =>
    (ValueTerm.scalar (left.cell a)).checkEq premises (.scalar (right.cell b)) (.scalar proof) &&
      checkAbiCopies premises left right (a * g) (b * g) n rest
  | _, _, _, _ => false

/-- Accepted cross-frame copies preserve every transferred option-valued read at its exact physical address. -/
theorem checkAbiCopies_sound (premises : List Equation) (left right : Term)
    (read : K → Option E) (fp lbase rbase : K)
    (leftPointer : left.eval read fp = some (ofK lbase))
    (rightPointer : right.eval read fp = some (ofK rbase))
    (valid : ∀ eq ∈ premises, eq.Holds read fp) (count : Nat) (proofs : List EqualityProof)
    (a b : K) (checked : checkAbiCopies premises left right a b count proofs = true) :
    ∀ i, i < count → read (lbase * a * gpow i) = read (rbase * b * gpow i) := by
  induction count generalizing proofs a b with
  | zero => intro i bound; omega
  | succ count ih =>
    cases proofs with
    | nil => cases checked
    | cons proof proofs =>
      simp only [checkAbiCopies, Bool.and_eq_true] at checked
      obtain ⟨value, hl, hr⟩ := ValueTerm.checkEq_sound premises read fp valid
        (.scalar (left.cell a)) (.scalar (right.cell b)) (.scalar proof) checked.1
      have same : (left.cell a).eval read fp = (right.cell b).eval read fp := by
        exact Option.map_injective (fun _ _ h => Value.scalar.inj h) (hl.trans hr.symm)
      rw [Term.cell_sound left a read fp lbase leftPointer,
        Term.cell_sound right b read fp rbase rightPointer] at same
      intro i bound
      cases i with
      | zero => simpa only [pow_zero, mul_one] using same
      | succ i =>
        have next := ih proofs (a * g) (b * g) checked.2 i (by omega)
        simpa only [gpow_succ, mul_assoc] using next

/-- Check exact ABI shapes and copies under separately justified symbolic frame pointers. -/
def checkAbiTransfer (premises : List Equation) (bases : List Term) (shape : Shape)
    (actual formal : AbiValue) (evidence : AbiTransferEvidence) : Bool :=
  match shape, actual, formal, evidence with
  | .scalar, .scalar a, .scalar b, .scalar proof =>
    (ValueTerm.scalar a).checkEq premises (.scalar b) (.scalar proof)
  | .stackBuf n, .buffer a i m, .buffer b j k, .buffer lp rp cells =>
    decide (m = n ∧ k = n) && checkBase bases a lp && checkBase bases b rp &&
      checkAbiCopies premises a b i j n cells
  | _, _, _, _ => false

/-- Accepted cross-frame transfers establish the source ABI relation without any allocation-placement assumption. -/
theorem checkAbiTransfer_sound (premises : List Equation) (bases : List Term)
    (read : K → Option E) (fp : K) (valid : ∀ eq ∈ premises, eq.Holds read fp)
    (baseValid : ∀ term ∈ bases, BaseFact read fp term) (shape : Shape)
    (actual formal : AbiValue) (evidence : AbiTransferEvidence)
    (checked : checkAbiTransfer premises bases shape actual formal evidence = true) :
    ∃ a b, actual.eval read fp = some a ∧ formal.eval read fp = some b ∧ Transfer read shape a b := by
  cases shape <;> cases actual <;> cases formal <;> cases evidence <;> try cases checked
  case scalar.scalar.scalar.scalar a b proof =>
    obtain ⟨value, ha, hb⟩ := ValueTerm.checkEq_sound premises read fp valid (.scalar a) (.scalar b) (.scalar proof) checked
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨.scalar x, .scalar x, congrArg (Option.map Value.scalar) hx, hb, rfl⟩
  case stackBuf.buffer.buffer.buffer n a i m b j k lp rp cells =>
    simp only [checkAbiTransfer, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨lbase, hl⟩ := checkBase_sound bases a lp read fp baseValid checked.1.1.2
    obtain ⟨rbase, hr⟩ := checkBase_sound bases b rp read fp baseValid checked.1.2
    exact ⟨.buffer (lbase * i) m, .buffer (rbase * j) k,
      AbiValue.buffer_eval read fp lbase i a m hl, AbiValue.buffer_eval read fp rbase j b k hr,
      checked.1.1.1.1, checked.1.1.1.2,
      checkAbiCopies_sound premises a b read fp lbase rbase hl hr valid n cells i j checked.2⟩

end LeanVmSecurity.Recursion.Translation.Dsl
