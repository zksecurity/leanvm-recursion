/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.MemorySynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CompilerData
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Source

/-! Every selected occurrence certificate must independently validate its complete pinned range. -/

set_option autoImplicit false
set_option maxRecDepth 16384
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.MemoryPinned

/-- Explicit coverage obligations cannot silently disappear when certificate construction fails. -/
def checkedIndices : List Nat := [4, 22, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299]

/-- Candidate checking rejects missing occurrence hints and failed complete-range construction. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : Option (List Synthesis.Hint)) : Bool :=
  match hints with
  | some hints => (MemorySynthesis.range Pinned.source raw f hints).isSome
  | none => false

/-- Candidate acceptance inherits the independent complete-range validator's soundness theorem. -/
theorem candidate_sound (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (hints : Option (List Synthesis.Hint)) (checked : candidate raw f hints = true) :
    MemoryRange.Correct Pinned.source raw f := by
  cases hints with
  | none => cases checked
  | some hints =>
    cases generated : MemorySynthesis.range Pinned.source raw f hints with
    | none => simp only [candidate, generated, Option.isSome_none] at checked; contradiction
    | some certificate => exact MemorySynthesis.range_sound _ _ _ _ _ generated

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

/-- Each accepted indexed range has complete source and exact return-ABI simulation under the verifier memory bound. -/
theorem accepted_sound (raw : Array Translation.Pinned.RawInstruction) (checked : accepted raw = true)
    (index : Nat) (member : index ∈ checkedIndices) (f : Compiler.Function)
    (found : CompilerData.functions[index]? = some f) : MemoryRange.Correct Pinned.source raw f := by
  have valid := List.all_eq_true.mp checked index member
  have same := congrArg (fun function => indexed raw function (SynthesisHints.candidates.lookup index)) found
  intro κ
  exact candidate_sound raw f _ (same.symm.trans valid)

end LeanVmSecurity.Recursion.Translation.Dsl.MemoryPinned
