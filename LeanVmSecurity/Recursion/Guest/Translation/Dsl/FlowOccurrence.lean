/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Occurrence

/-! Untrusted source occurrence trees retain exact compiler cursors and nested lexical scopes. -/

@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl

/-- An occurrence records a source line, relative end cursor, destination hints and nested statements. -/
inductive FlowOccurrence where
  /-- Every nested source statement retains its own exact cursor and destination list. -/
  | node (line start stop : Nat) (bindings : List Compiler.FrameBinding) (children : List FlowOccurrence)

end LeanVmSecurity.Recursion.Translation.Dsl
