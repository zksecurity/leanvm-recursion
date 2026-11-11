/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.GlobalInitialization
public meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.GlobalInitialization

/-! Global dispatch facts are checked only against the unavoidable frame-one initialization. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestGlobalInitialization
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The first jump separates initialized table entries from later advised helper contents. -/
def raw : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction :=
  #[.set 2 17 0 0, .set 3 19 0 0, .jump 1 2 3, .set 4 23 0 0]

#guard (GlobalInitialization.initialCode raw).length == 2
#guard checkInterval (Range.program raw) 0 (GlobalInitialization.initialCode raw)
#guard GlobalInitialization.checkCell raw 2 (ofK (K.ofBits 17)) (.premise 0)
#guard GlobalInitialization.checkCell raw 3 (ofK (K.ofBits 19)) (.premise 1)
#guard !GlobalInitialization.checkCell raw 2 (ofK (K.ofBits 19)) (.premise 0)
#guard !GlobalInitialization.checkCell raw 3 (ofK (K.ofBits 17)) (.premise 0)
#guard !GlobalInitialization.checkCell raw 4 (ofK (K.ofBits 23)) (.premise 2)
#guard !GlobalInitialization.checkCell (raw.set! 0 (.set 2 18 0 0)) 2
  (ofK (K.ofBits 17)) (.premise 0)

end LeanVmSecurityTests.GuestGlobalInitialization
