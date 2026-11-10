/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Synthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerData
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! Every selected occurrence certificate must independently validate its complete pinned range. -/

set_option autoImplicit false
set_option maxRecDepth 16384
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.SynthesisPinned

/-- Explicit coverage obligations cannot silently disappear when certificate construction fails. -/
def checkedIndices : List Nat := [
  2, 3, 16, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 92, 93, 94, 95, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 391, 404, 406, 418, 420, 447, 463, 481, 500
]

/-- Candidate checking rejects missing occurrence hints and failed complete-range construction. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : Option (List Synthesis.Hint)) : Bool :=
  match hints with
  | some hints => (Synthesis.range Pinned.source raw f hints).isSome
  | none => false

/-- Candidate acceptance inherits the independent complete-range validator's soundness theorem. -/
theorem candidate_sound (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : Option (List Synthesis.Hint)) (checked : candidate raw f hints = true) :
    Range.Correct Pinned.source raw f := by
  cases hints with
  | none => cases checked
  | some hints =>
    cases generated : Synthesis.range Pinned.source raw f hints with
    | none => simp only [candidate, generated, Option.isSome_none] at checked; contradiction
    | some certificate => exact Synthesis.range_sound _ _ _ _ _ generated

/-- A missing function is rejected independently of the occurrence certificate. -/
def indexed (raw : Array Translation.Pinned.RawInstruction) (f : Option Compiler.Function)
    (hints : Option (List Synthesis.Hint)) : Bool :=
  match f with
  | some f => candidate raw f hints
  | none => false

/-- A selected index must resolve both its compiler function and its complete occurrence hints. -/
def check (raw : Array Translation.Pinned.RawInstruction) (index : Nat) : Bool :=
  indexed raw CompilerData.functions[index]? (SynthesisHints.candidates.lookup index)

/-- Acceptance requires successful independent validation of every explicit coverage obligation. -/
def accepted (raw : Array Translation.Pinned.RawInstruction) : Bool :=
  checkedIndices.all (check raw)

/-- Each accepted indexed range has complete universal source execution and exact return-ABI simulation. -/
theorem accepted_sound (raw : Array Translation.Pinned.RawInstruction) (checked : accepted raw = true)
    (index : Nat) (member : index ∈ checkedIndices) (f : Compiler.Function)
    (found : CompilerData.functions[index]? = some f) : Range.Correct Pinned.source raw f := by
  have valid := List.all_eq_true.mp checked index member
  have same := congrArg (fun function => indexed raw function (SynthesisHints.candidates.lookup index)) found
  intro κ
  exact candidate_sound raw f _ (same.symm.trans valid)

end LeanVmSecurity.Recursion.Translation.Dsl.SynthesisPinned
