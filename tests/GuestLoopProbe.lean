import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPinned
import LeanVmSecurity.Recursion.Guest.Translation.Program
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl
set_option maxRecDepth 16384
set_option maxHeartbeats 0
#eval do
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
  let helper := CompilerData.function34
  let some statement := LoopPinned.sourceLoop 4471 | throw (IO.userError "source")
  let some ob := LoopPinned.obligation LoopPinned.outer0 helper statement | throw (IO.userError "obligation")
  let code := ((raw.extract helper.entry (helper.entry + helper.size - 2)).toList).map LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction.instruction
  let facts := extendFacts helper.entry code ob.equations []
  let jump := Instr.jump (gpow 13) (gpow 16) (gpow 15)
  let facts := (facts.1 ++ instructionReadEquations jump, facts.2 ++ instructionBaseFacts jump)
  let pointer := Term.local (gpow 15)
  for (name,a,b) in [("comparison", Term.local (gpow 13), Term.add LoopTail.advanced ob.stop),
      ("destination", .local (gpow 16), .constant (ofK (gpow helper.entry))),
      ("return", .local (gpow 17), .constant 1),
      ("pc", .load pointer 1, .local 1), ("fp", .load pointer g, .local g),
      ("counter", .load pointer (gpow 2), LoopTail.advanced),
      ("stop", ob.stop.inFrame pointer, ob.stop)] do
    IO.println s!"{name}: {(Derive.equality facts.1 a b).isSome}"
  for (eq,i) in ob.equations.zipIdx do
    IO.println s!"invariant {i}: {(Derive.equality facts.1 (eq.left.inFrame pointer) (eq.right.inFrame pointer)).isSome}"
  IO.println s!"captures {(LoopSynthesis.captures facts.1 (Derive.searchIndex facts.1 (Derive.defined facts.1)) facts.2 pointer 3 helper.source.params.tail).isSome}"
  IO.println s!"tail {(LoopSynthesis.tail raw helper ob.stop ob.equations []).isSome}"
  IO.println s!"body {(LoopSynthesis.body Pinned.source facts.1 100 (LoopState.sourceMap LoopPinned.outer0 ob.counter) ob.body ob.hints).isSome}"
