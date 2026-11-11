/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowOccurrence
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopOccurrence

/-! Numeric occurrence transport is untrusted and rejects malformed tags, truncation and trailing data. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.OccurrenceData

/-- A decoder consumes the exact remaining numeric stream or rejects it. -/
abbrev Decoder := StateT (List Nat) Option

/-- Read one numeric field without inventing omitted data. -/
def number : Decoder Nat := do
  let head :: tail ← get | failure
  set tail
  pure head

/-- Optional naturals use zero for absence and a successor for a present value. -/
def optional : Decoder (Option Nat) := do
  match ← number with
  | 0 => pure none
  | n + 1 => pure (some n)

/-- Decode consecutive records with a tail-recursive accumulator while preserving their exact order. -/
def many {α : Type} (item : Decoder α) (count : Nat) : Decoder (List α) := go count []
where
  /-- The remaining finite count bounds decoder work independently of record contents. -/
  go : Nat → List α → Decoder (List α)
    | 0, acc => pure acc.reverse
    | n + 1, acc => do go n ((← item) :: acc)

/-- Physical compiler locations retain exact integer metadata, offsets and run widths. -/
def binding : Decoder Compiler.FrameBinding := do
  let integer ← optional
  let location ← match ← number with
    | 0 => do pure (Compiler.Location.scalar (← number))
    | 1 => do pure (.stack (← number) (← number))
    | 2 => do pure (.constant (← number, ← number, ← number))
    | 3 => do
      let base ← optional
      let exponent ← number
      let run ← match ← number with
        | 0 => pure none
        | 1 => do pure (some (← number, ← number))
        | _ => failure
      pure (.address base exponent run)
    | _ => failure
  pure ⟨integer, location⟩

/-- A length-prefixed binding list retains every tuple destination. -/
def bindings : Decoder (List Compiler.FrameBinding) := do many binding (← number)

/-- Each source occurrence retains its full ordered child forest. -/
def node : Nat → Decoder FlowOccurrence
  | 0 => failure
  | fuel + 1 => do
    let line ← number
    let start ← number
    let stop ← number
    let destinations ← bindings
    let children ← many (node fuel) (← number)
    pure (.node line start stop destinations children)

/-- Tokenization rejects nonnumeric text and requires a complete parse with no unused suffix. -/
def decode {α : Type} (parser : Nat → Decoder α) (text : String) : Option α := do
  let tokens ← (text.splitOn " ").mapM String.toNat?
  let (value, rest) ← parser tokens.length tokens
  guard rest.isEmpty
  pure value

/-- Decode a complete source forest with a depth bound supplied by its finite transport size. -/
def flow (text : String) : Option (List FlowOccurrence) :=
  decode (fun fuel => do many (node fuel) (← number)) text

/-- Decode every flat source destination in order. -/
def hints (text : String) : Option (List Synthesis.Hint) :=
  decode (fun _ => do many (do pure ⟨← number, ← bindings⟩) (← number)) text

/-- Decode an exact lexical map against its explicit variable-name sequence. -/
def frame (names : List String) (text : String) : Option FrameMap := do
  let values ← decode (fun _ => bindings) text
  guard (names.length = values.length)
  pure (names.zip values)

/-- A corpus indexes encoded forests without decoding unrelated functions. -/
structure FlowCorpus where
  /-- Exact compiler indices and complete numeric occurrence transports. -/
  entries : List (Nat × String)

/-- Missing indices and malformed forests are rejected before certificate synthesis. -/
def FlowCorpus.lookup (corpus : FlowCorpus) (index : Nat) : Option (List FlowOccurrence) := do
  flow (← corpus.entries.lookup index)

/-- One encoded loop retains its original source statement and lexical names. -/
structure LoopRecord where
  /-- Exact compiler identity of the recursive helper. -/
  index : Nat
  /-- Ordered lexical variable names. -/
  names : List String
  /-- Complete loop source statement before lowering. -/
  statement : Stmt
  /-- Encoded physical lexical bindings. -/
  outer : String
  /-- Encoded flat body occurrence destinations. -/
  body : String

/-- A loop corpus decodes only the helper selected for independent checking. -/
structure LoopCorpus where
  /-- All compiler-exported helper records. -/
  entries : List LoopRecord

/-- Decoding retains the exact original statement, complete lexical map and every body hint. -/
def LoopCorpus.lookup (corpus : LoopCorpus) (index : Nat) : Option LoopOccurrence := do
  let record ← corpus.entries.find? (fun record => record.index == index)
  pure ⟨index, ← frame record.names record.outer, record.statement, ← hints record.body⟩

end LeanVmSecurity.Recursion.Translation.Dsl.OccurrenceData
