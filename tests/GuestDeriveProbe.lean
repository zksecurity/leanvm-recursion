import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisPinned
import LeanVmSecurity.Recursion.Guest.Translation.Program
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def prettyTerm : Term → String
  | .constant value => s!"C({value.limb 0 |>.toBitVec.toNat},{value.limb 1 |>.toBitVec.toNat},{value.limb 2 |>.toBitVec.toNat})"
  | .local offset => s!"L({offset.toBitVec.toNat})"
  | .frame offset => s!"F({offset.toBitVec.toNat})"
  | .load pointer offset => s!"load({prettyTerm pointer},{offset.toBitVec.toNat})"
  | .add a b => s!"({prettyTerm a}+{prettyTerm b})"
  | .mul a b => s!"({prettyTerm a}*{prettyTerm b})"
  | .pow a n => s!"pow({prettyTerm a},{n})"

def inspectBody (premises : List Equation) : Nat → FrameMap → List Stmt → List Synthesis.Hint → String
  | 0, _, _, _ => "fuel"
  | fuel + 1, map, statements, hints => Id.run do
    match statements with
    | .return_ _ es :: _ =>
      if (es.mapM (map.encode Pinned.source)).isSome then return "return-evidence" else return "return-expression"
    | .if_ _ eq a b yes no _ :: rest =>
      match map.integer Pinned.source a, map.integer Pinned.source b with
      | some x, some y => return inspectBody premises fuel map ((if (x == y) == eq then yes else no) ++ rest) hints
      | _, _ => return "runtime branch"
    | .unroll _ name lo hi inner :: rest =>
      match map.integer Pinned.source lo, map.integer Pinned.source hi with
      | some l, some h => return inspectBody premises fuel map (unrollBody name inner l (h-l) ++ rest) hints
      | _, _ => return "unroll bound"
    | stmt :: rest =>
      match hints with
      | [] => return "missing hints"
      | hint :: hints =>
        match Synthesis.clause Pinned.source premises map stmt hint with
        | none =>
          let details := match stmt with
            | .store _ base index expression => Id.run do
              let some target := encodeStore Pinned.source map base index | return "target failed"
              let some (.scalar source) := map.encode Pinned.source expression | return "source failed"
              let normal := fun term => match Derive.normalize premises (Derive.defined premises) [] 8 [] term with
                | some (term, _) => prettyTerm term | none => "NONE"
              let directed := match Derive.normalize premises (Derive.defined premises) [source] 8 [] target with
                | none => "NONE"
                | some (term, proof) => let endpoints := match proof.check premises with
                    | some eq => s!"{prettyTerm eq.left} = {prettyTerm eq.right}"
                    | none => "NONE"
                  s!"{prettyTerm term} endpoints={endpoints} checked={checkTermEq premises target source proof}"
              return s!"target={prettyTerm target} source={prettyTerm source}\nnormalized target={normal target} source={normal source}\ndirected={directed}"
            | _ => ""
          return reprStr stmt ++ "\n" ++ details
        | some clause => match checkFrameStep Pinned.source map premises stmt clause with
          | none => return "rejected clause: " ++ reprStr stmt
          | some next => return inspectBody premises fuel next rest hints
    | [] => return "fallthrough"
def main : IO Unit := do
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
  let f := CompilerData.function160
  let some hints := SynthesisHints.candidates.lookup 160 | throw (IO.userError "hints")
  let some map := Range.parameters 2 f.source.params | throw (IO.userError "params")
  let facts := addressClosure ((Range.linearCode raw f).filterMap instructionEquation)
  IO.println (inspectBody facts 100 map f.source.body hints)
