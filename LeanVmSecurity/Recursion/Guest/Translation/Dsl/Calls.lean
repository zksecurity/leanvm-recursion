/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Range
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Segments

/-! Complete static callee ranges export their exact return continuation for runtime call composition. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.Range
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Raw instruction lookup fixes the actual fetched instruction within the program's code width. -/
theorem fetch_raw (raw : Array Translation.Pinned.RawInstruction) (index : Nat)
    (ins : Translation.Pinned.RawInstruction) (width : index < 2 ^ 19)
    (selected : raw[index]? = some ins) : (program raw).fetch (gpow index) = some ins.instruction := by
  obtain ⟨bound, same⟩ := Array.getElem?_eq_some_iff.mp selected
  have code : (program raw).code ⟨index, width⟩ = ins.instruction := by
    simp only [program, bound, ↓reduceDIte]
    exact congrArg Translation.Pinned.RawInstruction.instruction same
  rw [← code]
  exact (program raw).fetch_gpow ⟨index, width⟩

/-- A complete accepted static callee must return to its saved caller registers before the shorter continuation. -/
theorem exit_sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (f : Compiler.Function)
    (map : FrameMap) (certificate : Certificate) (checked : validateAt ast raw f map certificate = true)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp pc caller : K)
    (savedPc : image.read fp = some (ofK pc))
    (savedFp : image.read (fp * g) = some (ofK caller))
    (execution : run (program raw) image steps ⟨gpow f.entry, fp⟩ = some (Regs.final (program raw))) :
    ∃ remaining, steps = f.size + remaining ∧
      run (program raw) image remaining ⟨pc, caller⟩ = some (Regs.final (program raw)) := by
  have condition := returnConditionAt_sound ast raw f map certificate checked image steps fp execution
  have finalJump := checkReturn_sound raw f certificate.condition (by
    simp only [validateAt, Bool.and_eq_true] at checked
    exact checked.1.1.2)
  simp only [validateAt, Bool.and_eq_true] at checked
  have size : (linearCode raw f).length + 1 = f.size := by
    simpa only [beq_iff_eq] using checked.1.1.1.1.2
  obtain ⟨before, fetched⟩ := checkInterval_sound (program raw) f.entry (linearCode raw f) checked.1.1.1.2
  obtain ⟨rest, count, _, suffix⟩ := linearPrefix_split (program raw) image (linearCode raw f)
    f.entry steps fp before fetched execution
  have index : f.entry + (linearCode raw f).length = f.entry + f.size - 1 := by omega
  have finalFetch := fetch_raw raw (f.entry + f.size - 1) (.jump certificate.condition 0 1)
    (by change _ < 2 ^ 19 - 1 at before; omega) finalJump
  rw [← index] at finalFetch
  change (program raw).fetch (gpow (f.entry + (linearCode raw f).length)) =
    some (.jump (gpow certificate.condition) (gpow 0) (gpow 1)) at finalFetch
  obtain ⟨remaining, restCount, continuation⟩ := jump_split (program raw) image
    (gpow (f.entry + (linearCode raw f).length)) fp rest (gpow certificate.condition)
    (gpow 0) (gpow 1) pc caller (beforeSentinel (program raw) _ fp before) finalFetch condition
    (by simpa only [pow_zero, mul_one] using savedPc)
    (by simpa only [pow_one] using savedFp) suffix
  exact ⟨remaining, by omega, continuation⟩

end LeanVmSecurity.Recursion.Translation.Dsl.Range
