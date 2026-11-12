module
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisPinned
import LeanVmSecurity.Recursion.Guest.Translation.Program
open LeanVmSecurity.Recursion.Translation.Dsl
set_option maxRecDepth 65536
set_option maxHeartbeats 0
public def main : IO Unit := do
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
  for i in SynthesisPinned.checkedIndices do
    IO.println s!"STATIC checking {i}"
    (← IO.getStdout).flush
    let start ← IO.monoMsNow
    IO.println s!"STATIC {i}: {SynthesisPinned.check raw i}"
    IO.println s!"STATIC {i} ms={(← IO.monoMsNow)-start}"
    (← IO.getStdout).flush
