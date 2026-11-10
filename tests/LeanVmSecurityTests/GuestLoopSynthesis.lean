/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Program
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPinned
meta import LeanVmSecurity.Recursion.Guest.Translation.Program

/-! Compiler-driven finite loop certificates bind original source captures and exact recursive frame copies. -/

open LeanVmSecurity.Recursion.Translation
set_option maxRecDepth 16384
set_option maxHeartbeats 0

#guard match Pinned.parsed with
  | some raw => Dsl.LoopPinned.accepted raw
  | none => false

#guard match Pinned.parsed with
  | some raw => !Dsl.LoopPinned.check (raw.set! (Dsl.CompilerData.function34.entry + 13) (.mul 5 17 22)) 34
  | none => false

#guard match Pinned.parsed with
  | some raw => !Dsl.LoopPinned.check (raw.set! (Dsl.CompilerData.function34.entry + 15) (.mul 6 17 24)) 34
  | none => false
