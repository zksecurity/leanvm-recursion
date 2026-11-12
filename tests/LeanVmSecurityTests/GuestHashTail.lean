/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.HashTailSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.HashTailSynthesis

/-! Byte-counted hashes reject altered counts, omitted zeros and changed physical input or output locations. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestHashTail
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Every byte-counted source operand retains its original expression. -/
def statement (count : Nat) : Stmt := .call 1 "keccak"
  [.listLit [.lit 0, .lit 0], .listLit [.lit 0, .lit 0], .var "out", .call "__kw_tail" [.listLit [.lit 0, .lit 0, .lit 0, .lit 0]], .call "__kw_len" [.lit count]]

/-- Output binding retains the complete actual state run. -/
def map : FrameMap := [("out", ⟨none, .stack 300 13⟩)]

/-- Mixed instruction operand locations retain all thirteen input cells. -/
def instruction : LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  .keccak 10 11 12 13 100 200 201 300 false false

/-- The empty source message has a domain byte in its first actual precompile cell. -/
def facts : List Equation := List.ofFn fun i : Fin 13 =>
  ⟨Duplex.inputTerms (fun j => gpow (10 + j.val)) (gpow 100) (gpow 200) (gpow 201) i,
    .constant (HashWholeSpec.fixed 0 i)⟩

#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts (statement 0)).isSome
#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map [] (statement 0)).isNone
#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts.tail (statement 0)).isNone
#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map (facts.take 8) (statement 0)).isNone
#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts (statement 16)).isNone
#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts (statement 1)).isNone
#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts (statement 144)).isNone
#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  [("out", ⟨none, .stack 301 13⟩)] facts (statement 0)).isNone
#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts
  (.call 1 "keccak" [.listLit [.lit 1, .lit 0], .listLit [.lit 0, .lit 0], .var "out", .call "__kw_len" [.lit 0]])).isNone

/-- Every complete-word count fixes its own domain cell and all following zero and final-bit cells. -/
def countedFacts (count : Fin 9) : List Equation := List.ofFn fun i : Fin 13 =>
  ⟨Duplex.inputTerms (fun j => gpow (10 + j.val)) (gpow 100) (gpow 200) (gpow 201) i,
    .constant (if i.val < count.val then 0 else HashWholeSpec.fixed ⟨count.val, by have := count.isLt; omega⟩ i)⟩

#guard (List.finRange 9).all fun n =>
  (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map (countedFacts n) (statement (16 * n.val))).isSome
#guard (HashTailSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map (countedFacts 2) (statement 48)).isNone

end LeanVmSecurityTests.GuestHashTail
