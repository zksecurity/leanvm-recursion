/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Flow
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Flow

/-! Runtime branches verify both successors and restore the enclosing source bindings at the exact VM join. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestBranches
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation
open Dsl

/-- The direct zero test reads its source operand only at the JUMP, and both arms shadow the argument. -/
def raw : Array Pinned.RawInstruction := #[
  .set 4 1 0 0, .deref 7 0 0 .fp, .deref 7 0 6 .cell, .set 5 (gpow 8).toBitVec.toNat 0 0, .jump 2 5 6,
  .set 8 1 0 0, .set 9 (gpow 9).toBitVec.toNat 0 0, .jump 4 9 6,
  .set 10 2 0 0, .set 4 1 0 0, .mul 2 4 3, .jump 4 0 1]

/-- Branch-local bindings cannot replace the argument returned after the scoped join. -/
def home : Compiler.Function := ⟨⟨"branch", [⟨"arg", .runtime .scalar⟩], [.scalar],
  [.if_ 1 true (.var "arg") (.lit 0) [.let_ 2 "arg" (.lit 1)] [.let_ 3 "arg" (.lit 2)] false,
    .return_ 4 [.var "arg"]], false⟩,
  0, 12, 11, [("arg", 2, 1)], 1, 1⟩

/-- Source parameter interpretation fixes the enclosing argument's original cell. -/
def map : FrameMap := [("arg", ⟨none, .scalar 2⟩)]

/-- The branch target, current frame and zero-specialized test are all checked against actual operands. -/
def setup : BranchCertificate := {
  code := ((raw.extract 0 4).toList).map (·.instruction)
  condition := 2
  destination := 5
  frame := 6
  target := 8
  comparison := .rightZero (.premise 4)
  destinationProof := .premise 3
  frameProof := .trans (.symm (.premise 2)) (.premise 1) }

/-- The equal arm reaches the shared join by a checked unconditional same-frame jump. -/
def zeroArm : Chunk.Certificate := .step [.setConstant (gpow 8) 1]
  (.binding ⟨some 1, .constant (1, 0, 0)⟩ (.scalar (.constant 1)))
  (.jump ⟨[.setConstant (gpow 9) (ofK (gpow 9))], 4, 9, 6, .premise 0, .premise 14, .trans (.symm (.premise 2)) (.premise 1)⟩)

/-- The unequal arm falls through at the shared join after its scoped binding. -/
def nonzeroArm : Chunk.Certificate := .step [.setConstant (gpow 10) (literal 2)]
  (.binding ⟨some 2, .constant (2, 0, 0)⟩ (.scalar (.constant (literal 2)))) .done

/-- The return multiplier's left operand is defined by the actual multiplication read. -/
def argumentRead : EqualityProof := .operand 0 (.symm (.premise 1))

/-- Multiplication by the checked literal one copies the original enclosing argument into its return cell. -/
def returned : EqualityProof := .symm (.trans (.trans (.premise 1)
  (.mul argumentRead (.premise 0))) (.mulOne argumentRead))

/-- The complete certificate checks both scoped arms and then returns the enclosing argument. -/
def certificate : Flow.Certificate := .runtimeBranch setup 9 zeroArm nonzeroArm
  (.finish 3 ⟨.returned [.scalar argumentRead], [.scalar returned], 4, .premise 0⟩)

#guard Flow.check ⟨[], []⟩ raw home 0 map [] [] home.source.body certificate
#guard !Flow.check ⟨[], []⟩ raw home 0 map [] [] home.source.body
  (.runtimeBranch { setup with target := 9 } 9 zeroArm nonzeroArm
    (.finish 3 ⟨.returned [.scalar argumentRead], [.scalar returned], 4, .premise 0⟩))
#guard !Flow.check ⟨[], []⟩ raw home 0 map [] [] home.source.body
  (.runtimeBranch setup 10 zeroArm nonzeroArm
    (.finish 3 ⟨.returned [.scalar argumentRead], [.scalar returned], 4, .premise 0⟩))
#guard !Flow.check ⟨[], []⟩ raw home 0 map [] [] home.source.body
  (.runtimeBranch { setup with frameProof := .premise 0 } 9 zeroArm nonzeroArm
    (.finish 3 ⟨.returned [.scalar argumentRead], [.scalar returned], 4, .premise 0⟩))
#guard !Flow.check ⟨[], []⟩ raw home 0 map [] [] home.source.body
  (.runtimeBranch setup 9 nonzeroArm zeroArm
    (.finish 3 ⟨.returned [.scalar argumentRead], [.scalar returned], 4, .premise 0⟩))

end LeanVmSecurityTests.GuestBranches
