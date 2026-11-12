/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EmptySpongeSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.EmptySpongeSynthesis

/-! Empty-message finalization retains exact prior-state operands, padding and physical outputs. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestEmptySponge
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The original intrinsic finalizes the entire prior state with an empty message. -/
def statement : Stmt := .call 1 "keccak_cells"
  [.listLit [.lit 0], .var "out", .call "__kw_state" [.var "state"], .call "__kw_len" [.lit 0]]

/-- State and output bindings retain disjoint exact physical runs. -/
def map : FrameMap := [("state", ⟨none, .stack 400 13⟩), ("out", ⟨none, .stack 300 13⟩)]

/-- Mixed instruction operand locations retain all thirteen input cells. -/
def instruction : LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  .keccak 10 11 12 13 100 200 201 300 false false

/-- Every original state word matches the precompile operand with its literal padding removed. -/
def facts : List Equation := List.ofFn fun i : Fin 13 =>
  ⟨.local (gpow (400 + i.val)), EmptySponge.stateTerm
    (Duplex.inputTerms (fun j => gpow (10 + j.val)) (gpow 100) (gpow 200) (gpow 201)) i⟩

#guard (EmptySpongeSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts statement).isSome
#guard (EmptySpongeSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map [] statement).isNone
#guard (EmptySpongeSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts.tail statement).isNone
#guard (EmptySpongeSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map (facts.take 12) statement).isNone
#guard (EmptySpongeSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  [("state", ⟨none, .stack 401 13⟩), ("out", ⟨none, .stack 300 13⟩)] facts statement).isNone
#guard (EmptySpongeSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  [("state", ⟨none, .stack 400 13⟩), ("out", ⟨none, .stack 301 13⟩)] facts statement).isNone
#guard (EmptySpongeSynthesis.candidate ⟨[], []⟩
  #[.keccak 10 11 12 13 100 200 201 300 true false] 0 1 map facts statement).isNone
#guard (EmptySpongeSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts
  (.call 1 "keccak_cells" [.listLit [.lit 0], .var "out", .call "__kw_state" [.var "state"], .call "__kw_len" [.lit 16]])).isNone

end LeanVmSecurityTests.GuestEmptySponge
