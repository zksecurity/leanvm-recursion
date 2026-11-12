module
import GuestTableFacts
meta import GuestTableFacts
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.NonzeroCasesSynthesis
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def pretty : Term → String
  | .constant value => s!"C({value.limb 0 |>.toBitVec.toNat},{value.limb 1 |>.toBitVec.toNat},{value.limb 2 |>.toBitVec.toNat})"
  | .local offset => s!"L({offset.toBitVec.toNat})"
  | .frame offset => s!"F({offset.toBitVec.toNat})"
  | .load pointer offset => s!"load({pretty pointer},{offset.toBitVec.toNat})"
  | .add a b => s!"({pretty a}+{pretty b})"
  | .mul a b => s!"({pretty a}*{pretty b})"
  | .pow a n => s!"pow({pretty a},{n})"
  | .limb a i => s!"limb({pretty a},{i.val})"
  | .roots a start count => s!"roots({pretty a},{start},{count})"

public def main : IO Unit := do
  let facts := TailFacts.facts
  let index := Derive.searchIndex facts (Derive.defined facts)
  let some equation := TailFacts.invariants.head? | throw (IO.userError "target")
  let quotient := Term.local (K.ofBits 1225278165807529984)
  let before ← IO.monoMsNow
  IO.println s!"MULTIPLICATION {(Derive.equalityIndexed facts index (.mul quotient equation.right) equation.left).isSome} ms={(← IO.monoMsNow)-before}"
  (← IO.getStdout).flush
  IO.println s!"NONZERO {(NonzeroCasesSynthesis.division facts index equation.left equation.right quotient).isSome} ms={(← IO.monoMsNow)-before}"
  (← IO.getStdout).flush
  IO.println s!"QUOTIENT {(ArgumentSynthesis.quotient facts equation.left equation.right).isSome} ms={(← IO.monoMsNow)-before}"
  (← IO.getStdout).flush
  let value := Term.mul quotient (.constant (ofK g⁻¹))
  let accessed := Term.load value 1
  IO.println s!"ACCESS {(Derive.equalityIndexed facts index accessed accessed).isSome} ms={(← IO.monoMsNow)-before}"
  (← IO.getStdout).flush
  IO.println s!"NORMAL {(Derive.normalizeIndexed index [] 16 [] value).map (pretty ∘ Prod.fst)}"
  let complement := Term.local (K.ofBits 4901112663230119936)
  let upper := Term.constant (ofK (K.ofBits 13258782582107712005))
  IO.println s!"COMPLEMENT {(Derive.equalityIndexed facts index (.load complement 1) (.load complement 1)).isSome}"
  IO.println s!"PRODUCT {(Derive.equalityIndexed facts index (.mul (.mul value complement) (.constant (ofK g))) upper).isSome} ms={(← IO.monoMsNow)-before}"
