module
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.RegistryPinned
import LeanVmSecurity.Recursion.Guest.Translation.Program
open LeanVmSecurity.Recursion.Translation.Dsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics
set_option maxRecDepth 65536
set_option maxHeartbeats 0
public def main : IO Unit := do
  let some raw := LeanVmSecurity.Recursion.Translation.Pinned.parsed | throw (IO.userError "raw")
  let some home := CompilerData.functions[370]? | throw (IO.userError "home")
  let some source := Pinned.source.function "child_claim_list_mono_last" | throw (IO.userError "source")
  let some specialized := FrameMap.specialize [] Pinned.source source.params
    [.var "last", .var "region", .var "base", .var "limit_g", .lit 0] source.body | throw (IO.userError "specialize")
  IO.println s!"syntax={SyntaxEquality.statements specialized home.source.body}"
  let globals := GlobalInitialization.equations raw
  let location := Term.local (gpow 2112)
  let expected := Term.constant (ofK (gpow home.entry))
  IO.println s!"global={(globals.find? (fun (eq : Equation) => eq.left == location && eq.right == expected)).isSome}"
  IO.println s!"contract={(ContractConstruction.contract Pinned.source home "child_claim_list_mono_last" [("k",.lit 0)]).isSome}"
  for eq in globals.filter (fun (eq : Equation) => eq.left == location) do IO.println (reprStr eq.right)
