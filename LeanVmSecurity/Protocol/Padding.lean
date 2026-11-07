/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Protocol.Bus
public import LeanVmSecurity.Protocol.Threshold
public import LeanVmSecurity.Protocol.PaddingState

/-! Word-carrier padding correction without expanded selector tables. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Protocol.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol
/-- Padding selector mass evaluated in one word-carrier step per coordinate. -/
def paddingMassWord (height executed : ℕ) (z : List E) : E :=
  if executed = 0 then 1
  else if 2 ^ height ≤ executed then 0
  else
    let coordinates := Vector.ofFn fun i : Fin height => BF64.WordExt3.ofField (z.getD i.val 0)
    BF64.WordExt3.toField (threshold height executed (fun i => coordinates[i]))

/-- Threshold evaluation agrees with the complete multilinear padding selector. -/
theorem paddingMassWord_eq (height executed : ℕ) (z : List E) :
    paddingMassWord height executed z = mle height (fun i ↦ if executed ≤ i then 1 else 0) z := by
  unfold paddingMassWord
  split_ifs with empty full
  · simp only [empty, Nat.zero_le, ite_true, mle_const]
  · symm
    unfold mle
    apply Finset.sum_eq_zero
    intro i _
    have outside : ¬ executed ≤ i.val := by have := i.isLt; omega
    simp only [outside, ite_false, zero_mul]
  · have mapped := threshold_map BF64.WordExt3.ringEquiv.toRingHom height executed
        (fun i => BF64.WordExt3.ofField (z.getD i.val 0))
    change BF64.WordExt3.toField (threshold height executed _) =
      threshold height executed (fun i => BF64.WordExt3.toField (BF64.WordExt3.ofField (z.getD i.val 0))) at mapped
    simp only [BF64.WordExt3.toField_ofField] at mapped
    change BF64.WordExt3.toField (threshold height executed _) = _
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    rw [mapped, threshold_eq]
    unfold mle
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    split_ifs <;> simp only [one_mul, zero_mul]
    exact eqWeight_bit _ _

/-- Correct every padded source with a threshold evaluation in the word carrier. -/
def paddingCorrectionWord (l : Layout) (alpha : Fin 4 → E) (beta : E) (s : Source) (z : List E) : E :=
  match s with
  | .table t _ | .count t _ =>
    (1 - form alpha beta s (paddingRow t)) * paddingMassWord (l.height t) (l.executed t) z
  | _ => 0

/-- Compiled padding correction preserves the complete multilinear selector. -/
@[csimp] theorem paddingCorrection_word : paddingCorrectionFast = paddingCorrectionWord := by
  funext l alpha beta s z
  cases s <;> simp only [paddingCorrectionFast, paddingCorrectionWord, paddingMass_eq, paddingMassWord_eq]

end LeanVmSecurity.Protocol.Bus
