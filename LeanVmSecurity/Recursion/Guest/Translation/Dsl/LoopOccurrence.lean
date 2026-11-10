/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Occurrence
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Environment

/-! Untrusted loop occurrences retain the original enclosing lexical map and every body destination. -/

@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl

/-- A compiler loop occurrence records its helper, original source statement, enclosing map and nested destinations. -/
structure LoopOccurrence where
  /-- The exact compiler function index of the recursive helper. -/
  index : Nat
  /-- Every enclosing source binding at the loop call. -/
  outer : FrameMap
  /-- The source loop statement before helper lowering. -/
  statement : Stmt
  /-- Every binding occurrence in the complete generated iteration body. -/
  hints : List Synthesis.Hint

end LeanVmSecurity.Recursion.Translation.Dsl
