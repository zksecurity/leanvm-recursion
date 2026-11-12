/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.DuplexSynthesis

/-! Short-duplex acceptance requires every omitted zero and the exact original source operands. -/

@[expose] public section
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl
namespace LeanVmSecurityTests.GuestDuplex

/-- A thirteen-cell capacity has eight unused leading words. -/
def map : FrameMap := [("a", ⟨none, .stack 10 2⟩), ("b", ⟨none, .stack 12 2⟩),
  ("out", ⟨none, .stack 40 13⟩), ("cap", ⟨none, .stack 20 13⟩)]

/-- The actual permutation consumes four independent rate words and five trailing capacity words. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[.keccak 10 11 12 13 100 28 29 40 false false]

/-- The source operation retains the complete capacity operand while consuming only its suffix. -/
def statement : Stmt := .call 1 "keccak"
  [.var "a", .var "b", .var "out", .call "__kw_cap" [.var "cap"]]

/-- The four omitted rate cells are explicitly constrained by the executed setup. -/
def zeros : List Equation := (List.range 4).map fun i => ⟨.local (gpow (100 + i)), .constant 0⟩

#guard (DuplexSynthesis.candidate ⟨[], []⟩ raw 0 map zeros statement).isSome
#guard (DuplexSynthesis.candidate ⟨[], []⟩ raw 0 map zeros.tail statement).isNone
#guard (DuplexSynthesis.candidate ⟨[], []⟩ raw 0 map
  (⟨.local (gpow 100), .constant 1⟩ :: zeros.tail) statement).isNone
#guard (DuplexSynthesis.candidate ⟨[], []⟩
  #[.keccak 10 11 12 13 100 28 29 40 true false] 0 map zeros statement).isNone
#guard (DuplexSynthesis.candidate ⟨[], []⟩ raw 0
  (("a", ⟨none, .stack 11 2⟩) :: map) zeros statement).isNone
#guard (DuplexSynthesis.candidate ⟨[], []⟩ raw 0
  (("out", ⟨none, .stack 41 13⟩) :: map) zeros statement).isNone
#guard (DuplexSynthesis.candidate ⟨[], []⟩ raw 0
  (("cap", ⟨none, .stack 20 5⟩) :: map) zeros statement).isNone

end LeanVmSecurityTests.GuestDuplex
