/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis

/-! Integer offsets retain their source field value independently of compiler integer folding. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestCompileTime
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl

/-- The source offset has integer reading thirty-nine and field reading twenty-three. -/
def statement : Stmt := .let_ 1 "at" (.mul (.lit 13) (.sub (.lit 4) (.lit 1)))

/-- Compiler hints retain the folded integer's actual literal descriptor. -/
def hint : Synthesis.Hint := ⟨1, [⟨some 39, .constant (39, 0, 0)⟩]⟩

/-- Source arithmetic is checked before its independent integer reading is retained. -/
def checked : Option FrameMap := do
  let clause ← Synthesis.clause ⟨[], []⟩ [] [] statement hint
  checkFrameStep ⟨[], []⟩ [] [] statement clause

#guard checked.isSome
#guard checked.any (fun map => map.integer ⟨[], []⟩ (.var "at") == some 39)
#guard checked.any (fun map =>
  (map.encode ⟨[], []⟩ (.var "at")).any fun value =>
    (value.eval (fun _ => none) 1).any fun | .scalar x => x == literal 23 | _ => false)
#guard checked.any (fun map =>
  (map.encode ⟨[], []⟩ (.var "at")).any fun value =>
    (value.eval (fun _ => none) 1).any fun | .scalar x => x != literal 39 | _ => false)
#guard checked.any (fun map =>
  map.encode ⟨[], []⟩ (.genPow (.var "at")) == some (.scalar (.constant (ofK (gpow 39)))))

end LeanVmSecurityTests.GuestCompileTime
