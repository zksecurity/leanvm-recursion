/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramPinned
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ProgramPinned

/-! Reader bindings reject omitted allocations and shifted pointer cells in the simulated main frame. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestReaderBindings
open LeanVmSecurity.Recursion.Translation.Dsl

/-- Main's exact allocation bindings identify both stack regions and all eight heap-pointer cells. -/
def bindings : FrameMap := ProgramPinned.readerLocations.map fun (name, location) =>
  (name, ⟨none, location⟩)

#guard ProgramPinned.readerBindings bindings
#guard !ProgramPinned.readerBindings (bindings.filter fun (name, _) => name != "cover")
#guard !ProgramPinned.readerBindings (("cover", ⟨none, .scalar 70⟩) :: bindings)
#guard !ProgramPinned.readerBindings (("meta", ⟨none, .stack 3 8⟩) :: bindings)
#guard !ProgramPinned.readerBindings (("fs_seed", ⟨none, .stack 43 1⟩) :: bindings)
#guard !ProgramPinned.readerBindings (("child_carried", ⟨none, .scalar 421⟩) :: bindings)

end LeanVmSecurityTests.GuestReaderBindings
