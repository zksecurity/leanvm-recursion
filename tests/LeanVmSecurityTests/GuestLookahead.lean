/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceTraceSynthesis

/-! Fixed-image lookahead checks actual scheduling while preserving source order, premise indices and the VM cursor. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestLookahead
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- An unavoidable permutation precedes an independently constrained later scalar cell. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[.keccak 30 31 32 33 34 38 39 50 false false, .set 20 1 0 0]

/-- Observation retains every exact instruction, including the original permutation. -/
def code : List Instr := raw.toList.map (·.instruction)

/-- The source scalar retains its exact physical location despite instruction scheduling. -/
def target : Compiler.FrameBinding := ⟨some 1, .scalar 20⟩

/-- The source statement evaluates its literal and binds the actual constrained cell. -/
def statement : Stmt := .let_ 7 "value" (.lit 1)

/-- Source-step construction can use only the facts of the independently checked prefix. -/
def candidate : Option SourceTrace.Certificate := do
  let evidence ← Synthesis.clause ⟨[], []⟩ (Lookahead.facts 0 code []) [] statement ⟨7, [target]⟩
  pure (.observe code (.step evidence .done))

#guard candidate.isSome
#guard candidate.any fun certificate =>
  (SourceTrace.check ⟨[], []⟩ raw #[] #[] 0 [] [] [] [statement] certificate).any fun result => result.stop == 0
#guard candidate.any fun certificate =>
  (SourceTrace.check ⟨[], []⟩ (raw.set! 1 (.set 20 2 0 0)) #[] #[] 0 [] [] [] [statement] certificate).isNone
#guard candidate.any fun certificate =>
  (SourceTrace.check ⟨[], []⟩ (raw.set! 0 (.jump 30 31 32)) #[] #[] 0 [] [] [] [statement] certificate).isNone
#guard candidate.any fun certificate => match certificate with
  | .observe _ rest => (SourceTrace.check ⟨[], []⟩ raw #[] #[] 0 [] [] [] [statement] rest).isNone
  | _ => false
#guard (Lookahead.facts 0 code (Lookahead.facts 0 code [])).length == (Lookahead.facts 0 code []).length

end LeanVmSecurityTests.GuestLookahead
