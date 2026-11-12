/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.TargetBindingsSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.TargetBindingsSynthesis

/-! Ordered physical and lexical match targets preserve source arity, exact offsets and all writes. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestTargetBindings
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Physical writes retain the enclosing stack allocation and scalar pointer. -/
def map : FrameMap := [("buffer", ⟨none, .stack 4 2⟩), ("heap", ⟨none, .scalar 2⟩)]

/-- All actual target cells and the new lexical result have independently fixed readings. -/
def facts : List Equation := [⟨.local (gpow 4), .constant (literal 5)⟩,
  ⟨.local (gpow 8), .constant (literal 7)⟩,
  ⟨.load (.mul (.local (gpow 2)) (.constant 1)) 1, .constant (literal 9)⟩]

/-- A complete tuple mixes stack writes, newly bound names and exact heap writes. -/
def targets : List Expr := [.index (.var "buffer") (.lit 0), .var "result", .index (.var "heap") (.gpow 0)]

/-- Each original returned component stays in source order. -/
def terms : List ValueTerm := [.scalar (.constant (literal 5)), .scalar (.constant (literal 7)), .scalar (.constant (literal 9))]

/-- Target construction consumes compiler locations only for new names. -/
def candidate : Option (List TargetBindings.Evidence × FrameMap) :=
  TargetBindingsSynthesis.candidate ⟨[], []⟩ facts map targets terms [⟨none, .scalar 8⟩]

#guard candidate.isSome
#guard candidate.any fun (proofs, next) => (TargetBindings.check ⟨[], []⟩ facts map targets terms proofs) == some next
#guard candidate.any fun (proofs, _) => (TargetBindings.check ⟨[], []⟩ facts map targets terms proofs.tail).isNone
#guard candidate.any fun (proofs, _) => (TargetBindings.check ⟨[], []⟩ facts map targets terms.reverse proofs).isNone
#guard candidate.any fun (proofs, _) => (TargetBindings.check ⟨[], []⟩ facts map
  [.index (.var "buffer") (.lit 2), .var "result", .index (.var "heap") (.gpow 0)] terms proofs).isNone
#guard candidate.any fun (proofs, _) => (TargetBindings.check ⟨[], []⟩ (facts.take 2) map targets terms proofs).isNone

end LeanVmSecurityTests.GuestTargetBindings
