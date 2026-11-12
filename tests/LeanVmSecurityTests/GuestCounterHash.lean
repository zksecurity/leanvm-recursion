/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterHashSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterHashSynthesis

/-! Counter hashes reject altered byte counts, missing lanes, nonzero unused bytes and shifted output runs. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestCounterHash
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The exact source message contains three full cells and one four-byte counter. -/
def statement (length counter : Nat) : Stmt := .call 1 "keccak"
  [.listLit [.lit 0, .lit 0], .listLit [.lit 0, .lit counter], .var "out", .call "__kw_len" [.lit length]]

/-- Visible output uses the original thirteen-cell stack run. -/
def map : FrameMap := [("out", ⟨none, .stack 300 13⟩)]

/-- The fetched precompile retains its exact mixed input locations. -/
def instruction : LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  .keccak 10 11 12 13 100 200 201 300 false false

/-- Literal counter evidence retains the complete four-byte width. -/
def permutation : CounterPermutation.Certificate :=
  ⟨3, (fun _ => .constant 0), (fun _ => .constant 0), .literal 0, fun _ _ => .constant 0⟩

/-- Every original physical lane has its independently checked exact source value. -/
def facts : List Equation := List.ofFn fun i : Fin 25 =>
  let binding : PermutationTrace.Binding := ⟨(fun j => gpow (10 + j.val)), gpow 100, gpow 200, gpow 201, gpow 300, false, false⟩
  ⟨SpongeLanes.physical false (Duplex.inputTerms binding.message binding.tail binding.boundary binding.capacity) i,
    CounterPermutation.expected #[binding] permutation 0 i⟩

#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts (statement 52 0)).isSome
#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts.tail (statement 52 0)).isNone
#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts (statement 53 0)).isNone
#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1 map facts (statement 52 (2 ^ 32))).isNone
#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  [("out", ⟨none, .stack 301 13⟩)] facts (statement 52 0)).isNone
#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction] 0 0 map facts (statement 52 0)).isNone

/-- A second physical permutation preserves all twenty-five lanes of the first output. -/
def second : LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  .keccak 20 21 22 23 110 210 211 500 false false

/-- The longer source message crosses a full rate before its terminal counter. -/
def longStatement : Stmt := .call 2 "keccak_cells"
  [.listLit (List.replicate 9 (.lit 0) ++ [.lit 1]), .var "out", .call "__kw_len" [.lit 148]]

/-- Counter evidence retains all nine complete cells and the four-byte terminal word. -/
def longPermutation : CounterPermutation.Certificate :=
  ⟨9, (fun i => .constant (if i.val = 9 then 1 else 0)),
    (fun _ => .constant 0), .literal 1, fun _ _ => .constant 0⟩

/-- Every block retains its own exact input locations, capacity and output run. -/
def longBindings : Array PermutationTrace.Binding := WholeSpongeStep.bindings [instruction.instruction, second.instruction]

/-- Complete multi-block facts retain every state coefficient between successive permutations. -/
def longFacts : List Equation := (List.finRange longBindings.size).flatMap fun b =>
  (List.finRange 25).map fun i =>
    let binding := longBindings[b]
    ⟨SpongeLanes.physical binding.inputOdd
        (Duplex.inputTerms binding.message binding.tail binding.boundary binding.capacity) i,
      CounterPermutation.expected longBindings longPermutation b i⟩

#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction, second] 0 2
  [("out", ⟨none, .stack 500 13⟩)] longFacts longStatement).isSome
#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction, second] 0 2
  [("out", ⟨none, .stack 500 13⟩)] (longFacts.take 25) longStatement).isNone
#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  [("out", ⟨none, .stack 500 13⟩)] longFacts longStatement).isNone

/-- A symbolic bounded counter requires the width proof to supply its zero upper word. -/
def symbolicCounter : Term := .local (gpow 600)

/-- The original message retains the symbolic counter rather than replacing its full cell by advice. -/
def symbolicStatement : Stmt := .call 3 "keccak_cells"
  [.listLit [.lit 0, .lit 0, .lit 0, .var "counter"], .var "out", .call "__kw_len" [.lit 52]]

/-- The physical high counter lane retains its original scalar until the checked width proves it zero. -/
def symbolicFacts : List Equation :=
  [⟨FiniteRoots.term symbolicCounter 0 2, .constant 0⟩,
   ⟨.limb symbolicCounter 2, .constant 0⟩] ++
  (facts.zipIdx.map fun (equation, i) =>
    if i == 6 then {equation with right := .add (.limb symbolicCounter 0) (.constant (SpongeLanes.value 0x100000000))}
    else if i == 7 then {equation with right := .limb symbolicCounter 1}
    else equation)

#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  (("counter", ⟨none, .scalar 600⟩) :: map) symbolicFacts symbolicStatement).isSome
#guard (CounterHashSynthesis.candidate ⟨[], []⟩ #[instruction] 0 1
  (("counter", ⟨none, .scalar 600⟩) :: map) symbolicFacts.tail symbolicStatement).isNone

end LeanVmSecurityTests.GuestCounterHash
