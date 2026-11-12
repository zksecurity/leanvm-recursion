module
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowPinned
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowPinned
import LeanVmSecurity.Recursion.Guest.Translation.Program
meta import LeanVmSecurity.Recursion.Guest.Translation.Program
open LeanVmSecurity.Recursion.Translation
set_option maxRecDepth 16384
set_option maxHeartbeats 0
#eval match Pinned.parsed with
  | none => false
  | some raw => (Dsl.FlowPinned.canonical raw).isSome
