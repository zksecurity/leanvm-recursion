/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressPowers
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CoefficientFacts
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.AddressPowers
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CoefficientFacts

/-! Coefficient normalization and actual-access consequences retain definedness and exact operands. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestImageFacts
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Coefficient transport follows an actual arithmetic relation and independently established canonicality. -/
def facts : List Equation :=
  [⟨.local (gpow 10), .add (.local (gpow 11)) (.local (gpow 12))⟩,
   ⟨.limb (.local (gpow 10)) 2, .constant 0⟩,
   ⟨.limb (.local (gpow 11)) 2, .constant 0⟩]

#guard (Derive.equality facts (.limb (.local (gpow 10)) 0)
  (.add (.limb (.local (gpow 11)) 0) (.limb (.local (gpow 12)) 0))).isSome
#guard checkTermEq facts (.limb (.local (gpow 10)) 0)
  (.add (.limb (.local (gpow 11)) 0) (.limb (.local (gpow 12)) 0))
  (.trans (.limb (.premise 0) 0) (.limbAdd (.operand 0 (.right (.premise 0))) (.operand 1 (.right (.premise 0))) 0))
#guard (Derive.equality (addressClosure (CoefficientFacts.facts facts)) (.limb (.local (gpow 12)) 2) (.constant 0)).isSome
#guard (Derive.equality facts (.limb (.local (gpow 3)) 2) (.constant 0)).isNone
#guard checkTermEq facts (.limb (.local (gpow 10)) 1) (.limb (.add (.local (gpow 11)) (.local (gpow 12))) 1)
  (.limb (.premise 0) 1)
#guard checkTermEq [] (.limb (.constant (ofK 42)) 2) (.constant 0) (.constantLimb (ofK 42) 2)

/-- Only a defined indirect access supplies the pointer's multiplicative-group equation. -/
def readFacts : List Equation := [⟨.load (.local (gpow 10)) g, .local (gpow 12)⟩]

#guard (AddressPowers.facts readFacts).any fun eq =>
  eq.left == (AddressPowers.equation (.local (gpow 10))).left && eq.right == .constant 1
#guard !(AddressPowers.facts [⟨.local (gpow 10), .local (gpow 10)⟩]).any fun eq =>
  eq.left == (AddressPowers.equation (.local (gpow 10))).left
#guard ((AddressPowers.facts readFacts).take readFacts.length).zip readFacts |>.all fun (a, b) =>
  a.left == b.left && a.right == b.right
#guard (Derive.nonzero (AddressPowers.facts readFacts) (.local (gpow 10))).isSome
#guard (Derive.nonzero readFacts (.local (gpow 10))).isNone
#guard (NonzeroProof.power (.constant 1)).check [] == none

/-- A checked finite-root equation supplies group membership even when its interval is large. -/
def boundedFacts : List Equation := [⟨.roots (.local (gpow 10)) 0 65536, .constant 0⟩]

#guard (Derive.nonzero (AddressPowers.facts boundedFacts) (.local (gpow 10))).isSome
#guard (AddressPowers.rootFacts ⟨.roots (.local (gpow 10)) 0 17, .constant 1⟩).isEmpty
#guard (AddressPowers.rootFacts ⟨.roots (.local (gpow 10)) 1 17, .constant 0⟩).isEmpty
#guard (AddressPowers.rootFacts ⟨.local (gpow 10), .constant 0⟩).isEmpty

end LeanVmSecurityTests.GuestImageFacts
