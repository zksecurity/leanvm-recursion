/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Hash64Synthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Hash64Synthesis

/-! Complete byte hashes require every domain, omitted-zero and final-bit cell at its actual address. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestHash64
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The source operands retain their original physical input and complete output runs. -/
def map : FrameMap := [("a", ⟨none, .stack 10 2⟩), ("b", ⟨none, .stack 12 2⟩),
  ("out", ⟨none, .stack 300 13⟩)]

/-- All fixed padding positions follow the actual fetched instruction's mixed operand layout. -/
def instruction : LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  .keccak 10 11 12 13 100 200 201 300 false false

/-- The source call hashes all four words with the default byte length and ordinary padding. -/
def statement : Stmt := .call 1 "keccak" [.var "a", .var "b", .var "out"]

/-- Established scalar instructions pin every fixed domain, zero and final-bit cell. -/
def facts : List Equation := List.ofFn fun i : Fin 9 =>
  ⟨Duplex.inputTerms (fun j => gpow (10 + j.val)) (gpow 100) (gpow 200) (gpow 201)
    ⟨4 + i.val, by omega⟩, .constant (Padded64.suffix i)⟩

#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts statement).isSome
#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map [] statement).isNone
#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts.tail statement).isNone
#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map (facts.take 8) statement).isNone
#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  (("a", ⟨none, .stack 11 2⟩) :: map) facts statement).isNone
#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  (("out", ⟨none, .stack 300 3⟩) :: map) facts statement).isNone
#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[.keccak 10 11 12 13 100 200 201 300 true false]
  0 1 map facts statement).isNone

/-- A two-cell destination is copied from the full precompile state by actual executed scalar instructions. -/
def copied : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[instruction, .xor 300 500 400, .xor 301 500 401]

/-- The digest run names the copy destinations, retaining its exact two-cell width. -/
def digestMap : FrameMap := ("out", ⟨none, .stack 400 2⟩) :: map

/-- The copy instructions use a zero already constrained by the enclosing function. -/
def copyFacts : List Equation := facts ++ [⟨.local (gpow 500), .constant 0⟩]

#guard (Hash64Synthesis.candidate ⟨[], []⟩ copied 0 3 digestMap copyFacts statement).isSome
#guard (Hash64Synthesis.candidate ⟨[], []⟩ copied 0 2 digestMap copyFacts statement).isNone
#guard (Hash64Synthesis.candidate ⟨[], []⟩ copied 0 1 digestMap copyFacts statement).isNone
#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction, .xor 300 500 400, .xor 301 500 402]
  0 3 digestMap copyFacts statement).isNone

/-- A heap message names its exact advised pointer and the full visible output run. -/
def heapMap : FrameMap := [("message", ⟨none, .scalar 600⟩), ("out", ⟨none, .stack 300 13⟩)]

/-- The two source slices preserve the message's original order and distinct starting offsets. -/
def heapStatement : Stmt := .call 1 "keccak"
  [.slice (.var "message") (.lit 0) (.lit 2), .slice (.var "message") (.lit 2) (.lit 4), .var "out"]

/-- Four actual instruction reads establish the complete heap message without reading another region. -/
def heapFacts : List Equation := facts ++ List.ofFn fun i : Fin 4 =>
  ⟨.load (.local (gpow 600)) (gpow i.val), .local (gpow (10 + i.val))⟩

#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction] 0 1 heapMap heapFacts heapStatement).isSome
#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction] 0 1 heapMap facts heapStatement).isNone
#guard (Hash64Synthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  (("message", ⟨none, .scalar 601⟩) :: heapMap) heapFacts heapStatement).isNone

end LeanVmSecurityTests.GuestHash64
