/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FullDuplexSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FullDuplexSynthesis

/-! Full-rate overwrite duplexes require every explicit source word at its exact instruction address. -/

@[expose] public section
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl
namespace LeanVmSecurityTests.GuestFullDuplex

/-- Original operands retain independent stack bases and a complete capacity state. -/
def map : FrameMap := [("a", ⟨none, .stack 10 2⟩), ("b", ⟨none, .stack 12 2⟩),
  ("tail", ⟨none, .stack 100 4⟩), ("out", ⟨none, .stack 40 13⟩), ("cap", ⟨none, .stack 20 13⟩)]

/-- The precompile reads every explicit rate word and only the capacity suffix. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[.keccak 10 11 12 13 100 28 29 40 false false]

/-- The complete source call preserves keyword order and the exact tail operand. -/
def statement : Stmt := .call 1 "keccak"
  [.var "a", .var "b", .var "out", .call "__kw_tail" [.var "tail"], .call "__kw_cap" [.var "cap"]]

#guard (FullDuplexSynthesis.candidate ⟨[], []⟩ raw 0 map [] statement).isSome
#guard (FullDuplexSynthesis.candidate ⟨[], []⟩ raw 0
  (("tail", ⟨none, .stack 101 4⟩) :: map) [] statement).isNone
#guard (FullDuplexSynthesis.candidate ⟨[], []⟩ raw 0
  (("tail", ⟨none, .stack 100 3⟩) :: map) [] statement).isNone
#guard (FullDuplexSynthesis.candidate ⟨[], []⟩ raw 0
  (("cap", ⟨none, .stack 21 13⟩) :: map) [] statement).isNone
#guard (FullDuplexSynthesis.candidate ⟨[], []⟩ raw 0
  (("out", ⟨none, .stack 40 3⟩) :: map) [] statement).isNone

end LeanVmSecurityTests.GuestFullDuplex
