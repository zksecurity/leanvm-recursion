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

/-- A checked multiplication supplies the original argument's defined scalar value. -/
def copiedArgument : EqualityProof := .operand 0 (.symm (.premise 1))

/-- Copying through a checked multiplier of one preserves the original argument exactly. -/
def argumentReturn : EqualityProof := .symm (.trans (.trans (.premise 1)
  (.mul copiedArgument (.premise 0))) (.mulOne copiedArgument))

/-- A zero-width row specialization retains a pure address expression before its statically selected override. -/
def emptyRows : StaticCertificate :=
  .step (.binding ⟨none, .address (some 2) 64 none⟩ (.scalar (.mul copiedArgument (.constant (ofK (gpow 64))))))
    (.branch (.step (.binding ⟨none, .scalar 2⟩ (.scalar copiedArgument)) (.returned [.scalar copiedArgument])))

/-- A unit-scaled pointer transports an actual checked access without a redundant derived premise. -/
def unitAccess (index : Nat) : EqualityProof :=
  .trans (.symm (.load (.symm (.mulOne (.operand 0 (.premise index)))) 1 (.premise index))) (.premise index)

/-- Pointer multiplication by one transports the actual checked indirect store without introducing an unread origin. -/
def initialStore : EqualityProof := unitAccess 0

/-- A plus-one store combines both checked indirect accesses with the actual addition relation. -/
def plusOneStore (total index : Nat) : EqualityProof :=
  let read := if index == 0 then unitAccess 1 else .premise (3 * total + 2 + 2 * (index - 1))
  let store := if index == 0 then unitAccess 3 else .premise (3 * total + 2 + 2 * (index - 1) + 1)
  .trans (.trans store (.premise (3 * index + 2))) (.add (.premise 0) (.symm read))

/-- Every expanded plus-one iteration checks its exact source heap store in order. -/
def plusOneBody (total : Nat) : Nat → Nat → StaticCertificate
  | _, 0 => zeroReturn
  | index, remaining + 1 => .step (.store (plusOneStore total index)) (plusOneBody total (index + 1) remaining)

/-- A nonempty plus-one specialization checks the complete unroll and exact zero-result ABI. -/
def plusOne (count : Nat) : Range.Certificate :=
  ⟨.unroll (plusOneBody count 0 count), [.scalar (.symm (.premise (3 * count + 1)))], 5, .premise 0⟩

/-- Each complete certificate names a distinct source specialization and its entire emitted range. -/
def certificates : List (Compiler.Function × Range.Certificate) := [
  (CompilerData.function92, ⟨.branch zeroReturn, [.scalar (.symm (.premise 0))], 8, .premise 1⟩),
  (CompilerData.function125, ⟨.unroll zeroReturn, [.scalar (.symm (.premise 0))], 5, .premise 1⟩),
  (CompilerData.function193, ⟨.step bindOne (.unroll oneReturn), [.scalar (.symm (.premise 0))], 4, .premise 1⟩),
  (CompilerData.function420, ⟨.branch zeroReturn, [.scalar (.symm (.premise 0))], 5, .premise 1⟩),
  (CompilerData.function159, ⟨.step bindOne (.step bindOne (.unroll (.returned [.scalar (.constant 1), .scalar (.constant 1)]))),
    [.scalar (.symm (.premise 0)), .scalar (.symm (.premise 1))], 7, .premise 2⟩),
  (CompilerData.function227, ⟨.step bindOne (.step bindOne (.unroll (.returned [.scalar (.constant 1), .scalar (.constant 1)]))),
    [.scalar (.symm (.premise 0)), .scalar (.symm (.premise 1))], 7, .premise 2⟩),
  (CompilerData.function81, ⟨emptyRows, [.scalar argumentReturn], 6, .premise 0⟩),
  (CompilerData.function39, ⟨.step (.store initialStore)
    (.step (.binding ⟨none, .scalar 3⟩ (.scalar (.right (.premise 0)))) (.unroll zeroReturn)),
    [.scalar (.symm (.premise 1))], 7, .premise 2⟩),
  (CompilerData.function126, plusOne 1),
  (CompilerData.function127, plusOne 2),
  (CompilerData.function128, plusOne 3),
  (CompilerData.function129, plusOne 4),
  (CompilerData.function130, plusOne 5),
  (CompilerData.function131, plusOne 6),
  (CompilerData.function132, plusOne 7),
  (CompilerData.function133, plusOne 8),
  (CompilerData.function134, plusOne 9),
  (CompilerData.function135, plusOne 10),
  (CompilerData.function136, plusOne 11),
  (CompilerData.function137, plusOne 12),
  (CompilerData.function138, plusOne 13),
  (CompilerData.function139, plusOne 14),
  (CompilerData.function140, plusOne 15),
  (CompilerData.function141, plusOne 16),
  (CompilerData.function142, plusOne 17),
  (CompilerData.function143, plusOne 18),
  (CompilerData.function144, plusOne 19),
  (CompilerData.function145, plusOne 20),
  (CompilerData.function146, plusOne 21),
  (CompilerData.function147, plusOne 22),
  (CompilerData.function148, plusOne 23),
  (CompilerData.function149, plusOne 24),
  (CompilerData.function150, plusOne 25),
  (CompilerData.function151, plusOne 26),
  (CompilerData.function152, plusOne 27),
  (CompilerData.function153, plusOne 28),
  (CompilerData.function154, plusOne 29),
  (CompilerData.function155, plusOne 30),
  (CompilerData.function156, plusOne 31),
  (CompilerData.function157, plusOne 32),
  (CompilerData.function158, plusOne 33)]

/-- Complete range acceptance checks source semantics, every instruction, return copies and unconditional ABI returns. -/
def accepted (raw : Array Translation.Pinned.RawInstruction) : Bool :=
  certificates.all fun (f, certificate) => Range.validate Pinned.source raw f certificate

/-- Accepted range certificates prove complete source-body and return-ABI simulation for every listed function. -/
theorem accepted_sound (raw : Array Translation.Pinned.RawInstruction) (checked : accepted raw = true)
    (f : Compiler.Function) (certificate : Range.Certificate) (member : (f, certificate) ∈ certificates) :
    Range.Correct Pinned.source raw f :=
  Range.validate_sound Pinned.source raw f certificate (List.all_eq_true.mp checked _ member)

end LeanVmSecurity.Recursion.Translation.Dsl.RangePinned
