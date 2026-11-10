/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Range
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerData
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! Complete-range certificates for statically empty specializations of the pinned guest. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.RangePinned
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- A scalar zero return has a pure source value and a checked physical ABI copy. -/
def zeroReturn : StaticCertificate := .returned [.scalar (.constant 0)]

/-- A scalar one return has a pure source value and a checked physical ABI copy. -/
def oneReturn : StaticCertificate := .returned [.scalar (.constant 1)]

/-- A generator-zero binding is a pure constant alias with no integer reading. -/
def bindOne : FrameClause := .binding ⟨none, .constant (1, 0, 0)⟩ (.scalar (.constant 1))

/-- Each complete certificate names a distinct source specialization and its entire emitted range. -/
def certificates : List (Compiler.Function × Range.Certificate) := [
  (CompilerData.function92, ⟨.branch zeroReturn, [.scalar (.symm (.premise 0))], 8, .premise 1⟩),
  (CompilerData.function125, ⟨.unroll zeroReturn, [.scalar (.symm (.premise 0))], 5, .premise 1⟩),
  (CompilerData.function193, ⟨.step bindOne (.unroll oneReturn), [.scalar (.symm (.premise 0))], 4, .premise 1⟩),
  (CompilerData.function420, ⟨.branch zeroReturn, [.scalar (.symm (.premise 0))], 5, .premise 1⟩),
  (CompilerData.function159, ⟨.step bindOne (.step bindOne (.unroll (.returned [.scalar (.constant 1), .scalar (.constant 1)]))),
    [.scalar (.symm (.premise 0)), .scalar (.symm (.premise 1))], 7, .premise 2⟩),
  (CompilerData.function227, ⟨.step bindOne (.step bindOne (.unroll (.returned [.scalar (.constant 1), .scalar (.constant 1)]))),
    [.scalar (.symm (.premise 0)), .scalar (.symm (.premise 1))], 7, .premise 2⟩)]

/-- Complete range acceptance checks source semantics, every instruction, return copies and unconditional ABI returns. -/
def accepted (raw : Array Translation.Pinned.RawInstruction) : Bool :=
  certificates.all fun (f, certificate) => Range.validate Pinned.source raw f certificate

/-- Accepted range certificates prove complete source-body and return-ABI simulation for every listed function. -/
theorem accepted_sound (raw : Array Translation.Pinned.RawInstruction) (checked : accepted raw = true)
    (f : Compiler.Function) (certificate : Range.Certificate) (member : (f, certificate) ∈ certificates) :
    Range.Correct Pinned.source raw f :=
  Range.validate_sound Pinned.source raw f certificate (List.all_eq_true.mp checked _ member)

end LeanVmSecurity.Recursion.Translation.Dsl.RangePinned
