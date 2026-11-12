module
import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Derive
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def c : Term := .local (gpow 2)
def d : Term := .local (gpow 3)
def q : Term := .local (gpow 4)
def facts : List Equation := [⟨.pow c (2 ^ 64 - 1), .constant 1⟩, ⟨.mul q d, .mul c (.constant (ofK g))⟩]
#eval (Derive.nonzero facts c).isSome
#eval (Derive.nonzero facts (.constant (ofK g))).isSome
#eval (Derive.nonzeroProduct facts (Derive.searchIndex facts (Derive.defined facts)) 4 (.mul c (.constant (ofK g)))).isSome
#eval (Derive.equality facts (.mul q d) (.mul c (.constant (ofK g)))).isSome
#eval ((NonzeroProof.power (.equal (.premise 0) (.constant 1))).check facts).isSome
