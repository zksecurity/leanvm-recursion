/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisPinned
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Program
meta import LeanVmSecurity.Recursion.Guest.Translation.Program

/-! Compiler occurrence hints must justify actual source operations and exact physical destinations. -/

open LeanVmSecurity.Recursion.Translation
set_option maxRecDepth 16384
set_option maxHeartbeats 0

#guard Dsl.SynthesisPinned.checkedIndices.length == 156

#guard match Pinned.parsed with
  | none => false
  | some raw => Dsl.SynthesisPinned.check raw 194

#guard match Pinned.parsed with
  | none => false
  | some raw => (Dsl.Synthesis.range Dsl.Pinned.source raw Dsl.CompilerData.function194
      (Dsl.SynthesisHints.function194.map fun hint => { hint with line := hint.line + 1 })).isNone

#guard match Pinned.parsed with
  | none => false
  | some raw => (Dsl.Synthesis.range Dsl.Pinned.source raw Dsl.CompilerData.function194 []).isNone

#guard match Pinned.parsed with
  | none => false
  | some raw => (Dsl.Synthesis.range Dsl.Pinned.source raw
      { Dsl.CompilerData.function194 with entry := Dsl.CompilerData.function194.entry + 1 }
      Dsl.SynthesisHints.function194).isNone

#guard match Pinned.parsed with
  | none => false
  | some raw => (Dsl.Synthesis.range Dsl.Pinned.source raw Dsl.CompilerData.function194
      (Dsl.SynthesisHints.function194.map fun hint =>
        { hint with bindings := hint.bindings.map fun binding => { binding with location := .scalar 0 } })).isNone
