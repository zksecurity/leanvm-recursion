/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PowerSearch
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.PowerSearch
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive

/-! Binary power certificates must bind every executed squaring and the exact requested exponent. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestPowerSearch
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The pinned 641st-power lowering squares shared temporaries and multiplies the two odd powers. -/
def code : List Instr := [(2, 2, 7), (7, 7, 8), (8, 2, 9), (9, 9, 10), (10, 10, 11),
  (11, 11, 12), (12, 12, 13), (13, 13, 14), (14, 14, 15), (15, 15, 16), (16, 2, 17)].map
    (fun (a, b, c) => .mulNative (gpow a) (gpow b) (gpow c))

/-- Every candidate remains subject to the independent defined-equality checker. -/
def checked (instructions : List Instr) (exponent : Nat) : Bool :=
  let premises := instructions.filterMap instructionEquation
  let index := Derive.searchIndex premises (Derive.defined premises)
  match PowerSearch.power index (.local (gpow 2)) exponent with
  | none => false
  | some (term, proof) => term == .local (gpow 17) &&
      checkTermEq premises (.pow (.local (gpow 2)) exponent) (.local (gpow 17)) proof

#guard checked code 641
#guard !(checked code.tail 641)
#guard !(checked code 640)
#guard !(checked code (2 ^ 32))

/-- Every squaring has its actual independently defined instruction destination. -/
def facts (count : Nat) : List Equation :=
  ⟨.local 1, .local 1⟩ :: (List.range count).map fun i =>
    ⟨.mul (.local (gpow i)) (.local (gpow i)), .local (gpow (i + 1))⟩

/-- Binary synthesis must retain the exact source power and final instruction alias. -/
def accepted (count : Nat) : Bool :=
  let premises := facts count
  match PowerSearch.power (Derive.searchIndex premises (Derive.defined premises)) (.local 1) (2 ^ count) with
  | none => false
  | some (term, proof) => term == .local (gpow count) &&
      checkTermEq premises (.pow (.local 1) (2 ^ count)) term proof

#guard accepted 24
#guard !(checkTermEq [] (.local 1) (.local 1) (.square (.constant 1)))

/-- A carried loop counter's literal generator scale distributes through its exact field power. -/
def advancedPower : Bool :=
  let premises := [Equation.mk (.local (gpow 2)) (.local (gpow 2))]
  let source := Term.pow (.mul (.local (gpow 2)) (.constant (ofK g))) 13
  let target := Term.mul (.pow (.local (gpow 2)) 13) (.constant (ofK (gpow 13)))
  (Derive.equality premises source target).any (checkTermEq premises source target)

#guard advancedPower
#guard !((EqualityProof.mulPow (.left (.premise 0)) (.constant (ofK g)) 13).check []).isSome
#guard checkTermEq [] (.pow (.mul (.constant 2) (.constant 3)) 7)
  (.mul (.pow (.constant 2) 7) (.pow (.constant 3) 7)) (.mulPow (.constant 2) (.constant 3) 7)
#guard !(checkTermEq [] (.pow (.mul (.constant 2) (.constant 3)) 8)
  (.mul (.pow (.constant 2) 7) (.pow (.constant 3) 7)) (.mulPow (.constant 2) (.constant 3) 7))

/-- Unaliased large powers remain compact while retaining their complete independently checked equality. -/
def compactPower (exponent : Nat) : Bool :=
  let value := Term.local (gpow 2)
  let premises := [Equation.mk value value]
  let source := Term.pow value exponent
  match Derive.normalize premises (Derive.defined premises) [] 16 [] source with
  | none => false
  | some (term, proof) => term == source && checkTermEq premises source term proof

#guard compactPower 65535
#guard compactPower (2 ^ 64 - 1)

/-- Original power bases retain their compiler squarings before unrelated scalar aliases are expanded. -/
def originalPower : Bool :=
  let premises := [Equation.mk (.local (gpow 36)) (.mul (.local (gpow 2)) (.local (gpow 3))),
    ⟨.mul (.local (gpow 36)) (.local (gpow 36)), .local (gpow 41)⟩,
    ⟨.mul (.local (gpow 41)) (.local (gpow 41)), .local (gpow 42)⟩]
  let source := Term.pow (.local (gpow 36)) 4
  let target := Term.local (gpow 42)
  (Derive.equality premises source target).any (checkTermEq premises source target)

#guard originalPower

/-- Compact power identities require a defined base and retain exact exponents. -/
def powerPremises : List Equation := [⟨.local (gpow 2), .local (gpow 2)⟩]

#guard checkTermEq powerPremises (.mul (.pow (.local (gpow 2)) 128) (.pow (.local (gpow 2)) 8))
  (.pow (.local (gpow 2)) 136) (.powAdd (.premise 0) 128 8)
#guard !(checkTermEq [] (.mul (.pow (.local (gpow 2)) 128) (.pow (.local (gpow 2)) 8))
  (.pow (.local (gpow 2)) 136) (.powAdd (.premise 0) 128 8))
#guard !(checkTermEq powerPremises (.mul (.pow (.local (gpow 2)) 128) (.pow (.local (gpow 2)) 8))
  (.pow (.local (gpow 2)) 135) (.powAdd (.premise 0) 128 8))
#guard checkTermEq powerPremises (.pow (.pow (.local (gpow 2)) 2) 17)
  (.pow (.local (gpow 2)) 34) (.powMul (.premise 0) 2 17)

/-- Every binary factor of a claim stride retains its original scalar instruction. -/
def strideCode : List Instr := [(2,2,3), (3,3,4), (4,4,5), (5,5,6), (6,6,7),
  (7,7,8), (8,8,9), (9,5,10)].map fun (a,b,c) => .mulNative (gpow a) (gpow b) (gpow c)

/-- Address normalization retains the original read while combining a large counter stride compactly. -/
def compactStride (instructions : List Instr) : Bool :=
  let premises := instructions.filterMap instructionEquation ++
    [⟨.load (.mul (.local (gpow 11)) (.local (gpow 10))) 1, .local (gpow 12)⟩]
  let source := Term.load (.mul (.local (gpow 11)) (.pow (.local (gpow 2)) 136)) 1
  (Derive.equality premises source (.local (gpow 12))).any
    (checkTermEq premises source (.local (gpow 12)))

#guard compactStride strideCode
#guard !(compactStride strideCode.tail)

/-- A claim mark store retains both scalar instruction aliases and its original demanded pointer read. -/
def compactMarkStore (instructions : List Instr) : Bool :=
  let marks := Term.local (gpow 14)
  let scale := Term.constant (ofK (gpow 2))
  let target := Term.load (.mul (.local (gpow 13)) (.local (gpow 15))) 1
  let source := Term.mul (.mul marks (.pow (.local (gpow 2)) 136)) scale
  let premises := instructions.filterMap instructionEquation ++
    [⟨.local (gpow 16), .mul marks (.local (gpow 10))⟩,
      ⟨.local (gpow 17), .mul (.local (gpow 16)) scale⟩,
      ⟨target, .local (gpow 17)⟩]
  (Derive.equality premises target source).any (checkTermEq premises target source)

#guard compactMarkStore strideCode
#guard !(compactMarkStore strideCode.tail)

/-- Powers of compiler aliases expand their defined bases before compact exponent arithmetic. -/
def nestedStride (square : Bool) : Bool :=
  let counter := Term.local (gpow 2)
  let squared := Term.local (gpow 3)
  let target := Term.load (.local (gpow 4)) 1
  let source := Term.pow counter 136
  let premises := (if square then [Equation.mk squared (.mul counter counter)] else []) ++
    [⟨target, .pow (.mul (.pow squared 8) counter) 8⟩]
  (Derive.equality premises target source).any (checkTermEq premises target source)

#guard nestedStride true
#guard !(nestedStride false)

/-- Long unrolled mark copies retain every intervening literal scale and the actual final store. -/
def chainedMark (complete : Bool) : Bool :=
  let base := Term.local (gpow 2)
  let chain := (List.range 145).map fun i =>
    Equation.mk (.local (gpow (i + 3))) (.mul (.local (gpow (i + 2))) (.constant (ofK g)))
  let target := Term.load (.local (gpow 200)) 1
  let source := Term.mul base (.constant (ofK (gpow 145)))
  let premises := [Equation.mk base base] ++ (if complete then chain else chain.eraseIdx 70) ++
    [⟨target, .local (gpow 147)⟩]
  (Derive.equality premises target source).any (checkTermEq premises target source)

#guard chainedMark true
#guard !(chainedMark false)

/-- A scalar sponge-state pointer retains the exact captured counter and every compiler squaring. -/
def scalarStateStride (complete : Bool) : Bool :=
  let base := Term.local (gpow 2)
  let counter := Term.load (.load (.local (gpow 3)) g) (gpow 2)
  let square := Term.local (gpow 4)
  let fourth := Term.local (gpow 5)
  let eighth := Term.local (gpow 6)
  let twelfth := Term.local (gpow 7)
  let thirteenth := Term.local (gpow 8)
  let target := Term.local (gpow 9)
  let source := Term.mul base (.pow counter 13)
  let premises := [Equation.mk base base, ⟨counter, counter⟩] ++
    (if complete then [⟨square, .mul counter counter⟩] else []) ++
    [⟨fourth, .mul square square⟩, ⟨eighth, .mul fourth fourth⟩,
      ⟨twelfth, .mul eighth fourth⟩, ⟨thirteenth, .mul twelfth counter⟩,
      ⟨target, .mul base thirteenth⟩]
  (Derive.equality premises target source).any (checkTermEq premises target source)

#guard scalarStateStride true
#guard !(scalarStateStride false)

end LeanVmSecurityTests.GuestPowerSearch
