/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Calls
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Calls

/-! Exact advised frame transfers reject altered offsets, pointer evidence and register-save modes. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestFrames
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The callee frame is advised in caller cell nine, and one scalar is copied into callee cell two. -/
def copies : List Equation := [⟨.local (gpow 2), .load (.local (gpow 9)) (gpow 2)⟩]

/-- The frame-membership fact is established by the dereference that performs the argument copy. -/
def bases : List Term := instructionBaseFacts (.deref (gpow 9) (gpow 2) (gpow 2) .cell)

#guard checkAbiTransfer copies bases (.stackBuf 1)
  (.buffer (.frame 1) (gpow 2) 1) (.buffer (.local (gpow 9)) (gpow 2) 1)
  (.buffer (.frame 1) (.premise 0) [.premise 0])
#guard !checkAbiTransfer copies bases (.stackBuf 1)
  (.buffer (.frame 1) (gpow 2) 1) (.buffer (.local (gpow 9)) (gpow 3) 1)
  (.buffer (.frame 1) (.premise 0) [.premise 0])
#guard !checkAbiTransfer copies [] (.stackBuf 1)
  (.buffer (.frame 1) (gpow 2) 1) (.buffer (.local (gpow 9)) (gpow 2) 1)
  (.buffer (.frame 1) (.premise 0) [.premise 0])
#guard !checkAbiTransfer copies bases (.stackBuf 1)
  (.buffer (.frame 1) (gpow 2) 1) (.buffer (.local (gpow 9)) (gpow 2) 1)
  (.buffer (.frame 1) (.premise 0) [])
#guard checkAbiTransfer [] bases (.stackBuf 0)
  (.buffer (.frame 1) (gpow 2) 0) (.buffer (.local (gpow 9)) (gpow 2) 0)
  (.buffer (.frame 1) (.premise 0) [])
#guard !checkAbiTransfer [] [] (.stackBuf 0)
  (.buffer (.frame 1) (gpow 2) 0) (.buffer (.local (gpow 9)) (gpow 2) 0)
  (.buffer (.frame 1) (.premise 0) [])
#guard (instructionBaseFacts (.jump 1 (gpow 2) (gpow 3))).length == 3
#guard checkBase [] (.mul (.frame 1) (.constant (ofK (gpow 5))))
  (.mul (.frame 1) (.constant (gpow 5)))
#guard !(ValueTerm.scalar (.load (.local 1) 1)).checkEq
  ((instructionEquationAt (gpow 100) (.deref 1 1 1 .pc)).toList)
  (.scalar (.constant (ofK (gpow 100)))) (.premise 0 |> ValueEvidence.scalar)
#guard (ValueTerm.scalar (.load (.local 1) 1)).checkEq
  ((instructionEquationAt (gpow 100) (.deref 1 1 1 .pc)).toList)
  (.scalar (.constant (ofK (g ^ 2 * gpow 100)))) (.scalar (.premise 0))
#guard (ValueTerm.scalar (.load (.local 1) 1)).checkEq
  ((instructionEquationAt (gpow 100) (.deref 1 1 1 .fp)).toList)
  (.scalar (.frame 1)) (.scalar (.premise 0))

/-- Exact pointer rebasing makes no addressability demand for a zero-width callee buffer. -/
example (fp : K) : (AbiValue.buffer (.frame 1) (gpow 20) 0).eval (fun _ => none) fp =
    some (.buffer (fp * gpow 20) 0) :=
  AbiValue.buffer_eval _ fp fp (gpow 20) (.frame 1) 0 (by simp only [Term.eval, mul_one])

end LeanVmSecurityTests.GuestFrames
