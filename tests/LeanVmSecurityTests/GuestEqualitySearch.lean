/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Equality synthesis stops at the requested endpoint without unfolding write-once Boolean pins into cycles. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestEqualitySearch
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Reading and squaring the same write-once cell gives two instruction paths to the identical value. -/
def premises : List Equation := [
  ⟨.load (.local (gpow 4)) 1, .local (gpow 128)⟩,
  ⟨.mul (.local (gpow 128)) (.local (gpow 128)), .local (gpow 256)⟩,
  ⟨.load (.local (gpow 4)) 1, .local (gpow 256)⟩]

/-- An exponent-zero index is the original pointer multiplied by the literal one. -/
def target : Term := .load (.mul (.local (gpow 4)) (.constant 1)) 1

/-- Source Booleanity writes the square back to the exact original physical cell. -/
def source : Term := .mul (.local (gpow 128)) (.local (gpow 128))

#guard match Derive.equality premises target source with
  | some proof => checkTermEq premises target source proof
  | none => false
#guard (Derive.equality premises (.load (.local (gpow 4)) g) source).isNone
#guard (Derive.reflexive [] (.mul (.constant 2) (.local 1))).isNone

/-- Captured pointers and actual indexed accesses are independently established in the helper frame. -/
def captures : List Equation := [
  ⟨.load (.local g) (gpow 8), .local (gpow 3)⟩,
  ⟨.load (.local g) (gpow 9), .local (gpow 4)⟩,
  ⟨.mul (.local (gpow 3)) (.local (gpow 2)), .local (gpow 5)⟩,
  ⟨.mul (.local (gpow 4)) (.local (gpow 2)), .local (gpow 6)⟩,
  ⟨.load (.local (gpow 5)) 1, .local (gpow 7)⟩,
  ⟨.load (.local (gpow 6)) 1, .local (gpow 7)⟩]

/-- The source pointer retains its enclosing frame base and its exact original offset. -/
def capturedRead (offset : Nat) : Term :=
  .load (.mul (.load (.load (.frame 1) g) (gpow offset)) (.local (gpow 2))) 1

#guard match Derive.equality captures (capturedRead 8) (capturedRead 9) with
  | some proof => checkTermEq captures (capturedRead 8) (capturedRead 9) proof
  | none => false

#guard match Derive.equality (addressClosure captures) (capturedRead 8) (capturedRead 9) with
  | some proof => checkTermEq (addressClosure captures) (capturedRead 8) (capturedRead 9) proof
  | none => false

/-- Instruction aliases bind two heap reads and the sum stored in the destination. -/
def sumPremises : List Equation := [
  ⟨.load (.local (gpow 2)) 1, .local (gpow 4)⟩,
  ⟨.load (.local (gpow 3)) 1, .local (gpow 5)⟩,
  ⟨.add (.local (gpow 4)) (.local (gpow 5)), .local (gpow 6)⟩]

/-- The source sum retains its two original heap operands. -/
def sumSource : Term := .add (.load (.local (gpow 2)) 1) (.load (.local (gpow 3)) 1)

/-- Successful search must prove the requested endpoints, including the final destination alias. -/
def checkedSum (facts : List Equation) (left right : Term) : Bool :=
  match Derive.equality facts left right with
  | none => false
  | some proof => checkTermEq facts left right proof

#guard checkedSum sumPremises sumSource (.local (gpow 6))
#guard checkedSum sumPremises (.local (gpow 6)) sumSource
#guard !(checkedSum sumPremises.tail sumSource (.local (gpow 6)))
#guard !(checkedSum sumPremises sumSource (.local (gpow 7)))

/-- Compiler scalar aliases preserve their literal unit factor inside a source multiplication. -/
def scaledPremises : List Equation := sumPremises.take 2 ++
  [⟨.add (.mul (.local (gpow 4)) (.constant (literal 2))) (.local (gpow 5)), .local (gpow 6)⟩]

/-- The original expression keeps the computed alias and enclosing scalar arithmetic. -/
def scaledSource : Term := .add
  (.mul (.mul (.local (gpow 4)) (.constant 1)) (.constant (literal 2))) (.local (gpow 5))

#guard checkedSum scaledPremises scaledSource (.local (gpow 6))
#guard !(checkedSum scaledPremises scaledSource (.local (gpow 7)))

/-- Capturing an already scaled pointer checks the complete caller expression against its helper copy. -/
def scaledCapture : List Equation := [
  ⟨.mul (.load (.local g) (gpow 8)) (.constant (ofK (gpow 4))), .local (gpow 3)⟩,
  ⟨.mul (.local (gpow 3)) (.local (gpow 2)), .local (gpow 5)⟩,
  ⟨.load (.local (gpow 5)) 1, .local (gpow 7)⟩]

/-- Source indexing retains the original enclosing pointer, scaling and loop counter. -/
def scaledCaptureRead : Term := .load
  (.mul (.mul (.load (.load (.frame 1) g) (gpow 8)) (.constant (ofK (gpow 4)))) (.local (gpow 2))) 1

#guard checkedSum (addressClosure scaledCapture) scaledCaptureRead (.local (gpow 7))
#guard !(checkedSum (addressClosure scaledCapture.tail) scaledCaptureRead (.local (gpow 7)))

/-- Literal aliases in an asserted product retain the alternative path to an already constrained result. -/
def assertedProduct : List Equation := [
  ⟨.local (gpow 7), .constant 1⟩,
  ⟨.add (.local (gpow 2)) (.local (gpow 7)), .local (gpow 8)⟩,
  ⟨.local (gpow 44), .constant 2⟩,
  ⟨.mul (.local (gpow 10)) (.local (gpow 44)), .local (gpow 45)⟩,
  ⟨.add (.local (gpow 9)) (.local (gpow 45)), .local (gpow 46)⟩,
  ⟨.mul (.local (gpow 46)) (.local (gpow 7)), .local (gpow 8)⟩]

#guard (Derive.equality assertedProduct
  (.add (.local (gpow 9)) (.mul (.local (gpow 10)) (.pow (.constant 2) 1))) (.local (gpow 8))).any fun proof =>
    checkTermEq assertedProduct (.add (.local (gpow 9)) (.mul (.local (gpow 10)) (.pow (.constant 2) 1))) (.local (gpow 8)) proof
#guard (Derive.equality (assertedProduct.take 5)
  (.add (.local (gpow 9)) (.mul (.local (gpow 10)) (.pow (.constant 2) 1))) (.local (gpow 8))).isNone

/-- A source sum and its lowered instruction order must preserve both defined operands. -/
def commutedSum : List Equation := [
  ⟨.local (gpow 7), .constant 1⟩,
  ⟨.add (.local (gpow 2)) (.local (gpow 7)), .local (gpow 8)⟩,
  ⟨.mul (.local (gpow 8)) (.local (gpow 3)), .local (gpow 9)⟩]

#guard checkedSum commutedSum
  (.mul (.add (.constant 1) (.local (gpow 2))) (.local (gpow 3))) (.local (gpow 9))
#guard !(checkedSum (commutedSum.take 1)
  (.add (.constant 1) (.local (gpow 2))) (.add (.local (gpow 2)) (.constant 1)))

/-- A checked unit multiplication connects an asserted product to its actual zero destination. -/
def zeroProduct : List Equation := [
  ⟨.local (gpow 7), .constant 3⟩,
  ⟨.local (gpow 50), .constant 1⟩,
  ⟨.add (.local (gpow 49)) (.local (gpow 7)), .local (gpow 58)⟩,
  ⟨.mul (.local (gpow 11)) (.local (gpow 58)), .local (gpow 59)⟩,
  ⟨.local (gpow 60), .constant 0⟩,
  ⟨.mul (.local (gpow 59)) (.local (gpow 50)), .local (gpow 60)⟩]

#guard checkedSum zeroProduct
  (.mul (.local (gpow 11)) (.add (.local (gpow 49)) (.constant 3))) (.constant 0)
#guard !(checkedSum (zeroProduct.take 5)
  (.mul (.local (gpow 11)) (.add (.local (gpow 49)) (.constant 3))) (.constant 0))
#guard !(checkedSum (zeroProduct.take 1 ++ zeroProduct.drop 2)
  (.mul (.local (gpow 11)) (.add (.local (gpow 49)) (.constant 3))) (.constant 0))

/-- Repeated address closure retains one scaled consequence and preserves the original premise positions. -/
def scaledFacts : List Equation := [⟨.load (.local (gpow 2)) g, .local (gpow 3)⟩]

#guard (addressClosure scaledFacts).length == 2
#guard (addressClosure (addressClosure scaledFacts)).length == 2
#guard ((addressClosure scaledFacts).head?.map (·.left)) == some (.load (.local (gpow 2)) g)
#guard (addressClosure [⟨.load (.local (gpow 2)) 1, .local (gpow 3)⟩]).length == 1

/-- The executed store scales a previously accessed pointer while source indexing scales the counter first. -/
def reassociatedStore : List Equation := captures ++ [
  ⟨.load (.local (gpow 5)) g, .local (gpow 8)⟩,
  ⟨.local (gpow 8), .mul (.local (gpow 7)) (.local (gpow 7))⟩]

/-- Source heap indexing preserves the enclosing pointer and the original counter product. -/
def reassociatedTarget : Term := .load
  (.mul (.load (.load (.frame 1) g) (gpow 8)) (.mul (.local (gpow 2)) (.constant (ofK g)))) 1

#guard checkedSum (addressClosure reassociatedStore) reassociatedTarget
  (.mul (capturedRead 8) (capturedRead 9))
#guard !(checkedSum (addressClosure captures) reassociatedTarget
  (.mul (capturedRead 8) (capturedRead 9)))

/-- A physical mark accumulates three generator factors through distinct actual aliases. -/
def doubledMark : List Equation := [
  ⟨.load (.local (gpow 9)) 1, .local (gpow 3)⟩,
  ⟨.local (gpow 4), .constant (ofK (gpow 1))⟩,
  ⟨.local (gpow 5), .mul (.local (gpow 3)) (.local (gpow 4))⟩,
  ⟨.local (gpow 6), .mul (.local (gpow 5)) (.local (gpow 4))⟩,
  ⟨.local (gpow 7), .mul (.local (gpow 6)) (.local (gpow 4))⟩,
  ⟨.load (.local (gpow 10)) 1, .local (gpow 7)⟩]

#guard checkedSum doubledMark (.load (.local (gpow 10)) 1)
  (.mul (.local (gpow 3)) (.constant (ofK (gpow 3))))
#guard !(checkedSum (doubledMark.take 4 ++ doubledMark.drop 5) (.load (.local (gpow 10)) 1)
  (.mul (.local (gpow 3)) (.constant (ofK (gpow 3)))))
#guard !(checkedSum doubledMark (.load (.local (gpow 10)) 1)
  (.mul (.local (gpow 3)) (.constant (ofK (gpow 2)))))

/-- Different indirect offsets require the exact nonzero scaled pointer and an actual original read. -/
def offsetFacts : List Equation := [
  ⟨.local (gpow 3), .mul (.local (gpow 2)) (.constant (ofK (gpow 5)))⟩,
  ⟨.load (.local (gpow 3)) 1, .local (gpow 4)⟩]

#guard (Derive.equality offsetFacts (.load (.local (gpow 2)) (gpow 5)) (.local (gpow 4))).isSome
#guard (Derive.equality (offsetFacts.eraseIdx 0) (.load (.local (gpow 2)) (gpow 5)) (.local (gpow 4))).isNone
#guard (Derive.equality (offsetFacts.eraseIdx 1) (.load (.local (gpow 2)) (gpow 5)) (.local (gpow 4))).isNone
#guard (EqualityProof.loadScale (.local (gpow 2)) 0 (.premise 1)).check offsetFacts |>.isNone

/-- A heap sum uses consecutive large offsets on the same actual pointer. -/
def heapSum : List Equation := [
  ⟨.load (.local (gpow 9)) (gpow 512), .local (gpow 3)⟩,
  ⟨.add (.local (gpow 3)) (.local (gpow 4)), .local (gpow 5)⟩,
  ⟨.load (.local (gpow 9)) (gpow 513), .local (gpow 5)⟩]

/-- The source scales each pointer before reading its actual heap word. -/
def heapWord (offset : Nat) : Term := .load (.mul (.local (gpow 9)) (.constant (ofK (gpow offset)))) 1

#guard checkedSum heapSum (heapWord 513) (.add (heapWord 512) (.local (gpow 4)))
#guard !(checkedSum (heapSum.eraseIdx 0) (heapWord 513) (.add (heapWord 512) (.local (gpow 4))))
#guard !(checkedSum heapSum (heapWord 514) (.add (heapWord 512) (.local (gpow 4))))

/-- A copied counter scales the exact next sponge state while the stored word retains its coefficient fact. -/
def copiedState : List Equation := [
  ⟨.local (gpow 9), .frame (gpow 100)⟩,
  ⟨.local (gpow 102), .mul (.local (gpow 2)) (.constant (ofK g))⟩,
  ⟨.load (.mul (.local (gpow 3)) (.pow (.local (gpow 2)) 13)) (gpow 13), .local (gpow 4)⟩,
  ⟨.limb (.local (gpow 4)) 2, .constant 0⟩]

/-- The demanded next-state cell uses the actual copied frame and source exponent. -/
def copiedStateTarget : Term := .limb (.load
  (.mul (.local (gpow 3)) (.pow (.load (.local (gpow 9)) (gpow 2)) 13)) 1) 2

#guard checkedSum copiedState copiedStateTarget (.constant 0)
#guard !(checkedSum (copiedState.eraseIdx 2) copiedStateTarget (.constant 0))
#guard !(checkedSum (copiedState.eraseIdx 3) copiedStateTarget (.constant 0))

/-- An actual indirect read stays defined when its normalized frame cell has no separate premise. -/
def indirectFrame : List Equation := [
  ⟨.local (gpow 7), .frame 1⟩,
  ⟨.load (.local (gpow 7)) (gpow 3), .constant 9⟩]

#guard (Derive.normalize indirectFrame (Derive.defined indirectFrame) [] 64 []
  (.load (.local (gpow 7)) (gpow 3))).any fun (normal, proof) =>
    checkTermEq indirectFrame (.load (.local (gpow 7)) (gpow 3)) normal proof
#guard (Derive.normalize (indirectFrame.take 1) (Derive.defined (indirectFrame.take 1)) [] 64 []
  (.load (.local (gpow 7)) (gpow 3))).isNone

/-- Lexical intermediates are independently checked once and remain valid under additional original premises. -/
def sharedIdentity : EqualityProof := .share 19 (.premise 0)
  (.trans (.reference 19) (.symm (.reference 19)))

#guard checkTermEq sumPremises (.load (.local (gpow 2)) 1) (.load (.local (gpow 2)) 1) sharedIdentity
#guard checkTermEq (sumPremises ++ [⟨.constant 0, .constant 0⟩]) (.load (.local (gpow 2)) 1) (.load (.local (gpow 2)) 1) sharedIdentity
#guard (EqualityProof.reference 19 |>.check sumPremises).isNone
#guard (EqualityProof.share 19 (.reference 19) (.premise 0) |>.check sumPremises).isNone
#guard (EqualityProof.share 19 (.premise 0) (.reference 20) |>.check sumPremises).isNone

/-- Compiler division by a literal retains the original multiplication constraint. -/
def literalDivision : List Equation := [⟨.mul (.local (gpow 2)) (.constant (ofK g)), .local (gpow 3)⟩]

#guard checkedSum literalDivision (.local (gpow 2)) (.mul (.local (gpow 3)) (.constant ((ofK g)⁻¹)))
#guard checkedSum literalDivision (.mul (.local (gpow 3)) (.constant ((ofK g)⁻¹))) (.local (gpow 2))
#guard !checkedSum [] (.local (gpow 2)) (.mul (.local (gpow 3)) (.constant ((ofK g)⁻¹)))
#guard !checkedSum [⟨.mul (.local (gpow 2)) (.constant 0), .local (gpow 3)⟩]
  (.local (gpow 2)) (.mul (.local (gpow 3)) (.constant 0))

/-- Literal division follows the actual defined scale cell rather than requiring an immediate operand. -/
def advisedLiteralDivision : List Equation := [⟨.local (gpow 4), .constant (ofK g)⟩,
  ⟨.mul (.local (gpow 2)) (.local (gpow 4)), .local (gpow 3)⟩]

#guard checkedSum advisedLiteralDivision (.local (gpow 2)) (.mul (.local (gpow 3)) (.constant ((ofK g)⁻¹)))
#guard !checkedSum advisedLiteralDivision.tail (.local (gpow 2)) (.mul (.local (gpow 3)) (.constant ((ofK g)⁻¹)))

/-- A saved return cell is read through the exact advised helper frame. -/
def savedReturnFacts : List Equation := [
  ⟨.load (.local (gpow 33)) (gpow 37), .local (gpow 50)⟩,
  ⟨.load (.load (.local (gpow 33)) (gpow 37)) 1, .constant (ofK (gpow 58501))⟩]

/-- Scaling the enclosing frame access preserves the saved return address. -/
def savedReturnTarget : Term := .load
  (.load (.mul (.local (gpow 33)) (.constant (ofK (gpow 37)))) 1) 1

/-- Literal-read lookup must retain an independently checked equality at the original requested endpoints. -/
def checkedSavedReturn (premises : List Equation) : Bool :=
  let index := { Derive.searchIndex premises (Derive.defined premises) with refinedReads := true }
  (Derive.normalizeClosed index 16 8 savedReturnTarget).any fun (value, proof) =>
    value == .constant (ofK (gpow 58501)) && checkTermEq premises savedReturnTarget value proof

#guard checkedSavedReturn savedReturnFacts
#guard !checkedSavedReturn (savedReturnFacts.take 1)

/-- Cached composite definedness retains an original checked premise at the complete endpoint. -/
def cachedComposite : Option EqualityProof :=
  (Derive.searchIndex sumPremises (Derive.defined sumPremises)).reflexive
    (.add (.local (gpow 4)) (.local (gpow 5)))

#guard cachedComposite.any (checkTermEq sumPremises
  (.add (.local (gpow 4)) (.local (gpow 5))) (.add (.local (gpow 4)) (.local (gpow 5))))

/-- A lexical overlay shadows an original endpoint without making its unbound reference acceptable. -/
def scopedComposite : Option EqualityProof :=
  let index := Derive.searchIndex sumPremises (Derive.defined sumPremises)
  (Derive.retainNormal index
    (.add (.local (gpow 4)) (.local (gpow 5)), .reference 77)).reflexive
      (.add (.local (gpow 4)) (.local (gpow 5)))

#guard scopedComposite.any (fun proof => (proof.check sumPremises).isNone)
#guard scopedComposite.any (fun proof => checkTermEq sumPremises
  (.add (.local (gpow 4)) (.local (gpow 5))) (.add (.local (gpow 4)) (.local (gpow 5)))
    (.share 77 (.left (.premise 2)) proof))

/-- A copied product's group equation requires the independently checked order of both factors. -/
def groupFacts : List Equation := [
  ⟨.pow (.local (gpow 10)) (2 ^ 64 - 1), .constant 1⟩,
  ⟨.pow (.local (gpow 11)) (2 ^ 64 - 1), .constant 1⟩,
  ⟨.mul (.local (gpow 10)) (.local (gpow 11)), .local (gpow 12)⟩]

#guard checkedSum groupFacts (.pow (.local (gpow 12)) (2 ^ 64 - 1)) (.constant 1)
#guard !(checkedSum groupFacts.tail (.pow (.local (gpow 12)) (2 ^ 64 - 1)) (.constant 1))
#guard !(checkedSum groupFacts (.pow (.local (gpow 13)) (2 ^ 64 - 1)) (.constant 1))

/-- Defined range-read aliases cannot displace the factors' exact original group certificates. -/
def groupAliases : List Equation := groupFacts ++ [
  ⟨.load (.local (gpow 20)) 1, .local (gpow 10)⟩,
  ⟨.load (.local (gpow 21)) 1, .local (gpow 11)⟩,
  ⟨.load (.local (gpow 22)) 1, .local (gpow 12)⟩]

#guard checkedSum groupAliases (.pow (.load (.local (gpow 22)) 1) (2 ^ 64 - 1)) (.constant 1)
#guard !(checkedSum (groupAliases.drop 1) (.pow (.local (gpow 12)) (2 ^ 64 - 1)) (.constant 1))

end LeanVmSecurityTests.GuestEqualitySearch
