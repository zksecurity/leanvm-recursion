/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopValidation
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopValidation
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Finite loop certificates reject missing invariant obligations and altered recursive frame copies. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestLoopValidation
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A complete helper copies its stopping bound and two-cell capture before its conditional recursive edge. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[
  .set 6 1 0 0, .set 7 1 0 0, .set 8 2 0 0, .mul 2 8 9, .xor 9 3 10,
  .deref 11 0 0 .cell, .deref 11 1 1 .cell, .deref 11 2 9 .cell,
  .deref 11 3 3 .cell, .deref 11 4 4 .cell, .deref 11 5 5 .cell,
  .jump 10 7 11, .jump 6 0 1]

/-- The helper ABI contains its runtime counter, stopping bound and complete copied run. -/
def helper : Compiler.Function :=
  ⟨⟨"__loop", [⟨"i", .runtime .scalar⟩, ⟨"stop", .runtime .scalar⟩, ⟨"capture", .runtime (.stackBuf 2)⟩],
    [], [], false⟩, 0, 13, 12, [("i", 2, 1), ("stop", 3, 1), ("capture", 4, 2)], 4, 0⟩

/-- A single finite source-body obligation must hold in every actual helper invocation. -/
def body : List Stmt := [.assertEq 1 (.var "i") (.var "i")]

/-- Construct untrusted equality evidence from actual prefix instructions and independently check it. -/
def candidate : Option LoopValidation.Certificate := do
  let code := (raw.toList.take 11).map (·.instruction)
  let established := extendFacts 0 code [] []
  let facts := established.1 ++ instructionReadEquations (.jump (gpow 10) (gpow 7) (gpow 11))
  let eq := Derive.equality facts
  let pointer := Term.local (gpow 11)
  let tail : LoopTail.Certificate := {
    code := code, condition := 10, destination := 7, frame := 11, returnCondition := 6
    comparison := ← eq (.local (gpow 10)) (.add LoopTail.advanced (.local (gpow 3)))
    destinationProof := ← eq (.local (gpow 7)) (.constant (ofK (gpow 0)))
    returnProof := ← eq (.local (gpow 6)) (.constant 1)
    pcProof := ← eq (.load pointer 1) (.local 1)
    fpProof := ← eq (.load pointer g) (.local g)
    counterProof := ← eq (.load pointer (gpow 2)) LoopTail.advanced
    stopProof := ← eq (.load pointer (gpow 3)) (.local (gpow 3))
    equations := [], bases := []
    captures := [.scalar (← eq (.local (gpow 3)) (.load pointer (gpow 3))),
      .buffer (.frame 1) (.premise 0)
        [← eq (.local (gpow 4)) (.load pointer (gpow 4)),
         ← eq (.local (gpow 4 * g)) (.load pointer (gpow 4 * g))]] }
  pure ⟨tail, .step (.assertion (← eq (.local (gpow 2)) (.local (gpow 2)))) .done⟩

#guard candidate.isSome
#guard candidate.any fun c => (LoopValidation.check ⟨[], []⟩ raw helper [] "i" body (.local (gpow 3)) [] [] c).isSome
#guard candidate.any fun c => !(LoopValidation.check ⟨[], []⟩ (raw.set! 10 (.deref 11 5 4 .cell))
  helper [] "i" body (.local (gpow 3)) [] [] c).isSome
#guard candidate.any fun c => !(LoopValidation.check ⟨[], []⟩ (raw.set! 11 (.jump 10 6 11))
  helper [] "i" body (.local (gpow 3)) [] [] c).isSome
#guard candidate.any fun c => !(LoopValidation.check ⟨[], []⟩ raw helper [] "i" body (.local (gpow 3)) [] []
  { c with tail := { c.tail with captures := c.tail.captures.take 1 } }).isSome
#guard candidate.any fun c => !(LoopValidation.check ⟨[], []⟩ raw helper [] "i" body (.local (gpow 3)) [] []
  { c with tail := { c.tail with equations := [.equality (.constant 1)] } }).isSome
/-- Static expansion still checks every body occurrence in a runtime iteration. -/
def expandedBody : List Stmt := [.unroll 2 "j" (.lit 0) (.lit 2) [
  .if_ 3 true (.var "j") (.lit 0) body body false]]

/-- Every selected static branch has its own assertion evidence before fallthrough. -/
def expanded (c : LoopValidation.Certificate) : LoopValidation.Certificate :=
  { c with body := .unroll (.branch (.step (.assertion (.operand 0 (.symm (.premise 3))))
    (.branch (.step (.assertion (.operand 0 (.symm (.premise 3)))) .done)))) }

#guard candidate.any fun c => (LoopValidation.check ⟨[], []⟩ raw helper [] "i" expandedBody
  (.local (gpow 3)) [] [] (expanded c)).isSome
#guard candidate.any fun c => !(LoopValidation.check ⟨[], []⟩ raw helper [] "i" expandedBody
  (.local (gpow 3)) [] [] c).isSome
#guard !LoopState.checkEquations [] (.local 1) [⟨.constant 1, .constant 1⟩] []
#guard !LoopState.checkBases [] (.local 1) [.constant 1] []

end LeanVmSecurityTests.GuestLoopValidation
