/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.ReplayMemory
public import LeanVmSecurity.Recursion.Guest.Coverage
public import LeanVmSecurity.Recursion.Guest.ChildSlots

/-! Direct refinement of successful deployed-reader decoding to the guest statement boundary. -/

set_option autoImplicit false
set_option smartUnfolding false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Successful decoding binds the published statement to its actual supplied public input. -/
theorem decodeMemory_publicInput (setup : Setup) (input : PublicInput) (memory : Memory)
    (before after : Channels) (decoded : Decoded setup)
    (checked : decodeMemory setup input memory before = .ok (decoded, after)) :
    decoded.data.statement.publicInput = input := by
  change (decodeMemoryBound setup input memory before >>= fun pair =>
    Except.ok (pair.1.val, pair.2)) = .ok (decoded, after) at checked
  cases found : decodeMemoryBound setup input memory before with
  | error message =>
    simp only [found, bind, Except.bind] at checked
    cases checked
  | ok pair =>
    simp only [found, bind, Except.bind] at checked
    have same : pair.1.val = decoded := congrArg Prod.fst (Except.ok.inj checked)
    rw [← same]
    exact pair.1.property

/-- Successful image decoding retains the public input passed to the exact replay. -/
theorem decodeImage_publicInput (setup : Setup) (memoryLog fuel : Nat) (input : PublicInput)
    (image : ByteArray) (decoded : Decoded setup)
    (checked : decodeImage setup memoryLog fuel input image = .ok decoded) :
    decoded.data.statement.publicInput = input := by
  unfold decodeImage at checked
  cases executed : events setup.program memoryLog fuel input image with
  | error message =>
    simp only [executed, bind, Except.bind] at checked
    cases checked
  | ok pair =>
    simp only [executed, bind, Except.bind] at checked
    change (decodeMemory setup input pair.1 (channels pair.2)).map Prod.fst = .ok decoded at checked
    cases read : decodeMemory setup input pair.1 (channels pair.2) with
    | error message => rw [read] at checked; cases checked
    | ok result =>
      rw [read] at checked
      have same : result.1 = decoded := Except.ok.inj checked
      rw [← same]
      exact decodeMemory_publicInput setup input pair.1 (channels pair.2) result.2 result.1 read

/-- Represented successful stack decoding binds its statement to the same valid execution's input. -/
theorem decoded_publicInput (setup : Setup) (input : PublicInput) (stack : Protocol.Stack setup.program)
    (trace : Trace setup.program) (valid : ValidExecution setup.program input trace)
    (represented : Arithmetization.AssignmentRepresents stack.execution trace) (decoded : Decoded setup)
    (checked : decodeStack setup stack = .ok decoded) : decoded.data.statement.publicInput = input := by
  rw [represented_decodeStack setup input stack trace valid represented] at checked
  exact decodeImage_publicInput setup trace.κ (stack.execution.occurrences.length + 1)
    input (imageBytes trace.image) decoded checked

end LeanVmSecurity.Recursion.GuestReader
