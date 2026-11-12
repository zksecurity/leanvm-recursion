module
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisPinned
import LeanVmSecurity.Recursion.Guest.Translation.Program
open LeanVmSecurity.Recursion.Translation.Dsl
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def inspect (facts : List Equation) (index : DerivationIndex) : Nat → FrameMap → List Stmt → List Synthesis.Hint → IO Unit
  | 0, _, _, _ => throw (IO.userError "fuel")
  | fuel + 1, map, statements, hints => do
    match statements with
    | .return_ .. :: _ => IO.println "returned"
    | .if_ _ eq a b yes no _ :: rest =>
      let some x := map.integer Pinned.source a | throw (IO.userError "left integer")
      let some y := map.integer Pinned.source b | throw (IO.userError "right integer")
      inspect facts index fuel map ((if (x == y) == eq then yes else no) ++ rest) hints
    | .unroll _ name lo hi inner :: rest =>
      let some l := map.integer Pinned.source lo | throw (IO.userError "lo")
      let some h := map.integer Pinned.source hi | throw (IO.userError "hi")
      inspect facts index fuel map (unrollBody name inner l (h-l) ++ rest) hints
    | stmt :: rest =>
      let hint :: hints := hints | throw (IO.userError "hints")
      IO.println s!"checking {hint.line} {fuel}"
      (← IO.getStdout).flush
      let start ← IO.monoMsNow
      let some certificate := Synthesis.Indexed.clause Pinned.source facts index map stmt hint | throw (IO.userError s!"clause {repr stmt}")
      IO.println s!"generated ms={(← IO.monoMsNow)-start}"
      (← IO.getStdout).flush
      let some next := checkFrameStep Pinned.source map facts stmt certificate | throw (IO.userError "check")
      IO.println s!"checked ms={(← IO.monoMsNow)-start}"
      (← IO.getStdout).flush
      inspect facts index fuel next rest hints
    | [] => IO.println "fallthrough"
public def main (args : List String) : IO Unit := do
  let some n := args.head?.bind String.toNat? | throw (IO.userError "index")
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
  let some helper := CompilerData.functions[n]? | throw (IO.userError "function")
  let some hints := SynthesisHints.candidates.lookup n | throw (IO.userError "hints")
  let some map := Range.parameters 2 helper.source.params | throw (IO.userError "parameters")
  let code := Range.linearCode raw helper
  let facts := addressClosure (code.filterMap instructionEquation)
  let start ← IO.monoMsNow
  IO.println s!"facts {facts.length}"
  (← IO.getStdout).flush
  let index := Derive.searchIndex facts (Derive.defined facts)
  IO.println s!"index {index.paths.size} ms={(← IO.monoMsNow)-start}"
  (← IO.getStdout).flush
  if args.tail == ["detail"] then return ← inspect facts index 10000 map helper.source.body hints
  let generated := Synthesis.Indexed.body Pinned.source facts index (hints.length + helper.size + 1) map helper.source.body hints
  IO.println s!"body {generated.isSome} ms={(← IO.monoMsNow)-start}"
  (← IO.getStdout).flush
  let some (certificate, _, _) := generated | return
  IO.println s!"checked {(checkStaticBody Pinned.source facts map helper.source.body certificate).isSome} ms={(← IO.monoMsNow)-start}"
