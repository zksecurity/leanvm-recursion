/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.WholeSpongeSynthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.WholeSpongeSynthesis

/-! Multi-block sponge certificates retain intermediate parity, all source words and exact final padding. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestWholeSponge
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- A nine-cell zero message crosses the first rate boundary by one lane. -/
def statement : Stmt := .call 1 "keccak_cells" [.listLit (List.replicate 9 (.lit 0)), .var "out"]

/-- The source output retains the complete final physical run. -/
def map : FrameMap := [("out", ⟨none, .stack 500 13⟩)]

/-- Both precompiles and their padding XORs are checked at their exact original positions. -/
def code : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[
  .keccak 10 11 12 13 100 200 201 300 false true,
  .set 900 1 0 0,
  .set 901 0 0x8000000000000000 0,
  .xor 301 900 400,
  .xor 308 901 401,
  .keccak 300 400 302 303 304 401 309 500 true false]

/-- The first complete rate block is zero; later blocks retain their actual prior-state operands. -/
def facts : List Equation := List.ofFn fun i : Fin 13 =>
  ⟨Duplex.inputTerms (fun j => gpow (10 + j.val)) (gpow 100) (gpow 200) (gpow 201) i, .constant 0⟩

#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ code 0 code.size map facts statement).isSome
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ code 0 (code.size - 1) map facts statement).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ code 0 code.size map facts.tail statement).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩
  (code.set! 0 (.keccak 10 11 12 13 100 200 201 300 false false)) 0 code.size map facts statement).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩
  (code.set! 5 (.keccak 300 400 302 303 304 401 309 500 false false)) 0 code.size map facts statement).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩
  (code.set! 1 (.set 900 2 0 0)) 0 code.size map facts statement).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ code 0 code.size
  [("out", ⟨none, .stack 501 13⟩)] facts statement).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ code 0 code.size map facts
  (.call 1 "keccak_cells" [.listLit (List.replicate 8 (.lit 0) ++ [.lit 1]), .var "out"])).isNone

/-- A carried state is an explicit source keyword whose complete words must agree with actual absorption. -/
def carried (state : List Expr) : Stmt := .call 1 "keccak_cells"
  [.listLit (List.replicate 9 (.lit 0)), .var "out", .call "__kw_state" [.listLit state]]

#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ code 0 code.size map facts
  (carried (List.replicate 13 (.lit 0)))).isSome
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ code 0 code.size map facts
  (carried (.lit 1 :: List.replicate 12 (.lit 0)))).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ code 0 code.size map facts
  (carried (List.replicate 12 (.lit 0)))).isNone
#guard (SpongeInitial.check ⟨[], []⟩ [] [] none
  (.state (fun _ => .constant 0) (fun _ => .constant 0) (fun _ => .constant 0))) == false
#guard !(SpongeInitial.check ⟨[], []⟩ [] [] (some (.listLit (List.replicate 13 (.lit 0)))) .zero)

/-- A nonfinal four-word message consumes one permutation with an exact zero tail and no domain bits. -/
def nonfinal : Stmt := .call 1 "keccak_cells"
  [.listLit (List.replicate 4 (.lit 0)), .var "out", .call "__kw_final" [.lit 0]]

/-- Nonfinal absorption retains the same independently checked complete input and output operands. -/
def rawBlock : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[.keccak 10 11 12 13 100 200 201 500 false false]

#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ rawBlock 0 1 map facts nonfinal).isSome
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ rawBlock 0 1 map facts
  (.call 1 "keccak_cells" [.listLit (List.replicate 4 (.lit 0)), .var "out"])).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ rawBlock 0 1 map facts
  (.call 1 "keccak_cells" [.listLit (List.replicate 4 (.lit 0)), .var "out",
    .call "__kw_state" [.listLit (List.replicate 13 (.lit 0))], .call "__kw_final" [.lit 0]])).isSome
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ rawBlock 0 1 map facts
  (.call 1 "keccak_cells" [.listLit (List.replicate 4 (.lit 0)), .var "out",
    .call "__kw_state" [.listLit (.lit 1 :: List.replicate 12 (.lit 0))], .call "__kw_final" [.lit 0]])).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ rawBlock 0 1 map facts
  (.call 1 "keccak_cells" [.listLit (List.replicate 4 (.lit 0)), .var "out", .call "__kw_final" [.lit 1]])).isNone

/-- A complete state copied to a scaled heap slice retains every nested slice factor. -/
def heapState : Stmt := .call 1 "keccak_cells"
  [.listLit (List.replicate 4 (.lit 0)),
    .slice (.mul (.var "destination") (.gpow 13)) (.lit 0) (.lit 13),
    .call "__kw_final" [.lit 0]]

/-- Actual dereferences bind all thirteen heap destinations to their physical precompile outputs. -/
def heapCode : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  rawBlock ++ (List.range 13).toArray.map (fun i => .deref 600 (13 + i) (500 + i) .cell)

/-- The heap base remains the exact advised scalar cell throughout the nested output slice. -/
def heapMap : FrameMap := [("destination", ⟨none, .scalar 600⟩)]

#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ heapCode 0 heapCode.size heapMap facts heapState).isSome
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ heapCode 0 (heapCode.size - 1) heapMap facts heapState).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ (heapCode.set! 2 (.deref 600 15 501 .cell))
  0 heapCode.size heapMap facts heapState).isNone
#guard (WholeSpongeSynthesis.candidate ⟨[], []⟩ heapCode 0 heapCode.size
  [("destination", ⟨none, .scalar 601⟩)] facts heapState).isNone

end LeanVmSecurityTests.GuestWholeSponge
