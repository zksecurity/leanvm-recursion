/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Compiler

/-! Untrusted destination descriptors identify expanded source occurrences. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Synthesis

/-- A source occurrence retains its line and the compiler's destination descriptor when it binds a name. -/
structure Hint where
  /-- Source line of this expanded occurrence. -/
  line : Nat
  /-- Exact destination descriptor for a binding occurrence. -/
  binding : Option Compiler.FrameBinding

end LeanVmSecurity.Recursion.Translation.Dsl.Synthesis
