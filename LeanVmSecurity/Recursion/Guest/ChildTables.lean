/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.MetaPrefix
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.GlobalInitialization

/-! Actual pinned execution initializes both complete child residual dispatch tables. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option smartUnfolding false
@[expose] public section
namespace LeanVmSecurity.Recursion.GuestReader.ChildTables
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation LeanVmSecurity.Recursion.Translation.Dsl

/-- The residual helper entry selected by the any encoding for each count from zero through sixteen. -/
def anyTarget (k : Fin 17) : Nat := #[297484, 297509, 297553, 297607, 297688, 297778, 297891, 298021, 298170, 298336, 298520, 298722, 298942, 299180, 299435, 299709, 300000][k.val]

/-- The residual helper entry selected by the mono encoding for each count from zero through sixteen. -/
def monoTarget (k : Fin 17) : Nat := #[302674, 302704, 302756, 302814, 302896, 302984, 303092, 303214, 303352, 303504, 303671, 303853, 304050, 304262, 304488, 304730, 304986][k.val]

/-- The exact two table blocks are retained by the confined concrete bytecode import. -/
theorem raw_table : MetaPrefix.raw.extract 1640 1674 = Pinned.childTableRaw :=
  MetaPrefix.imported (fun raw => raw.extract 1640 1674) _ Pinned.parsed_checked.2.2.2.2.2.2.2

/-- Every retained initializer record is the instruction at its actual pinned PC. -/
theorem table_instruction (i : Fin 34) :
    Pinned.program.code ⟨1640 + i.val, by have := i.isLt; change 1640 + i.val < 2 ^ 19; omega⟩ =
      Pinned.childTableRaw[i.val].instruction := by
  have rawBound : 1640 + i.val < MetaPrefix.raw.size := by rw [MetaPrefix.raw_size]; have := i.isLt; omega
  have inside : i.val < (MetaPrefix.raw.extract 1640 1674).size := by
    simp only [Array.size_extract, MetaPrefix.raw_size]; have := i.isLt; omega
  have retained : i.val < Pinned.childTableRaw.size := i.isLt
  have copied := congrArg (fun data : Array Pinned.RawInstruction => data[i.val]?) raw_table
  have actual : MetaPrefix.raw[1640 + i.val] = Pinned.childTableRaw[i.val] := by
    simpa only [Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem retained,
      Array.getElem_extract, Option.some.injEq] using copied
  rw [MetaPrefix.code_raw _ rawBound (by have := i.isLt; omega), actual]

/-- Every retained table instruction occurs in the unavoidable initializer. -/
theorem table_member (i : Fin 34) : Pinned.childTableRaw[i.val].instruction ∈ MetaPrefix.initializer := by
  have inside : 1640 + i.val < 16555 := by have := i.isLt; omega
  apply List.mem_of_getElem? (i := 1640 + i.val)
  simpa only [MetaPrefix.initializer, List.getElem?_ofFn, inside, ↓reduceDIte] using
    congrArg some (table_instruction i)

/-- Every table-store equation holds in every valid execution's actual fixed memory image. -/
theorem table_equation (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (i : Fin 34) (equation : Equation)
    (selected : instructionEquation Pinned.childTableRaw[i.val].instruction = some equation) :
    equation.Holds trace.image.read 1 := by
  have equations := prefixEquations_sound Pinned.program trace.image MetaPrefix.initializer 0 trace.steps 1
    (by rw [MetaPrefix.initializer_length]; decide)
    (by simpa only [Nat.zero_add] using MetaPrefix.initializer_fetched) valid.2
  exact equations _ (List.mem_filterMap.mpr ⟨_, table_member i, selected⟩)

/-- All any-encoding table records contain their exact residual helper entry powers. -/
theorem any_record (k : Fin 17) :
    Pinned.childTableRaw[k.val].instruction =
      .setConstant (gpow (2095 + k.val)) (ofK (gpow (anyTarget k))) := by
  fin_cases k <;> decide +kernel

/-- All mono-encoding table records contain their exact residual helper entry powers. -/
theorem mono_record (k : Fin 17) :
    (Pinned.childTableRaw[17 + k.val]'(by change 17 + k.val < 34; omega)).instruction =
      .setConstant (gpow (2112 + k.val)) (ofK (gpow (monoTarget k))) := by
  fin_cases k <;> decide +kernel

/-- Every valid execution initializes all seventeen any residual dispatch cells to their exact target powers. -/
theorem any_of_valid (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (k : Fin 17) :
    trace.image.read (gpow (2095 + k.val)) = some (ofK (gpow (anyTarget k))) := by
  have bound : k.val < 34 := by have := k.isLt; omega
  obtain ⟨value, stored, literal⟩ := table_equation input trace valid ⟨k.val, bound⟩
    ⟨.local (gpow (2095 + k.val)), .constant (ofK (gpow (anyTarget k)))⟩ (by rw [any_record]; rfl)
  have same := stored.trans literal.symm
  change trace.image.read (1 * gpow _) = some _ at same
  simpa only [one_mul] using same

/-- Every valid execution initializes all seventeen mono residual dispatch cells to their exact target powers. -/
theorem mono_of_valid (input : PublicInput) (trace : Trace Pinned.program)
    (valid : ValidExecution Pinned.program input trace) (k : Fin 17) :
    trace.image.read (gpow (2112 + k.val)) = some (ofK (gpow (monoTarget k))) := by
  have bound : 17 + k.val < 34 := by have := k.isLt; omega
  obtain ⟨value, stored, literal⟩ := table_equation input trace valid ⟨17 + k.val, bound⟩
    ⟨.local (gpow (2112 + k.val)), .constant (ofK (gpow (monoTarget k)))⟩ (by rw [mono_record]; rfl)
  have same := stored.trans literal.symm
  change trace.image.read (1 * gpow _) = some _ at same
  simpa only [one_mul] using same

/-- Every original initializer record belongs to the global initialization equation scan. -/
theorem initial_member (index : Nat) (before : index < 16555)
    (bound : index < MetaPrefix.raw.size) :
    MetaPrefix.raw[index].instruction ∈ GlobalInitialization.initialCode MetaPrefix.raw := by
  have allowed : ∀ record ∈ MetaPrefix.raw.toList.take 16555,
      (record.instruction.opcode != .jump) = true := by
    intro record member
    obtain ⟨j, inside, same⟩ := List.mem_iff_getElem.mp member
    have short : j < 16555 := by
      simp only [List.length_take, Array.length_toList, MetaPrefix.raw_size] at inside
      omega
    have rawBound : j < MetaPrefix.raw.size := by rw [MetaPrefix.raw_size]; omega
    have original : MetaPrefix.raw[j] = record := by
      simpa only [List.getElem_take, Array.getElem_toList] using same
    have extractBound : j < (MetaPrefix.raw.extract 0 16555).size := by
      simp only [Array.size_extract, MetaPrefix.raw_size]; omega
    have checked := Array.all_eq_true.mp MetaPrefix.raw_initializer j extractBound
    have nonjump : MetaPrefix.raw[j].isJump = false := by
      simpa only [Array.getElem_extract, Nat.zero_add, Bool.not_eq_true'] using checked
    rw [← original]
    exact bne_iff_ne.mpr (MetaPrefix.nonjump _ nonjump)
  have selected : MetaPrefix.raw[index] ∈ MetaPrefix.raw.toList.take 16555 := by
    apply List.mem_of_getElem? (i := index)
    rw [List.getElem?_take_of_lt before, Array.getElem?_toList, Array.getElem?_eq_getElem bound]
  apply List.mem_map.mpr
  refine ⟨MetaPrefix.raw[index], ?_, rfl⟩
  have split := List.take_append_drop 16555 MetaPrefix.raw.toList
  rw [← split, List.takeWhile_append_of_pos allowed]
  exact List.mem_append_left _ selected

/-- Every exact table-store equation is among the established global initialization facts. -/
theorem table_equation_of_facts (read : K → Option E)
    (facts : GlobalInitialization.Facts MetaPrefix.raw read) (i : Fin 34) (equation : Equation)
    (selected : instructionEquation Pinned.childTableRaw[i.val].instruction = some equation) :
    equation.Holds read 1 := by
  have rawBound : 1640 + i.val < MetaPrefix.raw.size := by rw [MetaPrefix.raw_size]; have := i.isLt; omega
  have codeBound : 1640 + i.val < 2 ^ 19 := by have := i.isLt; omega
  have actual : MetaPrefix.raw[1640 + i.val].instruction = Pinned.childTableRaw[i.val].instruction :=
    (MetaPrefix.code_raw _ rawBound codeBound).symm.trans (table_instruction i)
  apply facts
  apply List.mem_filterMap.mpr
  refine ⟨_, ?_, selected⟩
  rw [← actual]
  exact initial_member _ (by have := i.isLt; omega) rawBound

/-- Established initialization facts fix every any residual table cell to its actual helper entry. -/
theorem any_of_facts (read : K → Option E)
    (facts : GlobalInitialization.Facts MetaPrefix.raw read) (k : Fin 17) :
    read (gpow (2095 + k.val)) = some (ofK (gpow (anyTarget k))) := by
  have bound : k.val < 34 := by have := k.isLt; omega
  obtain ⟨value, stored, literal⟩ := table_equation_of_facts read facts ⟨k.val, bound⟩
    ⟨.local (gpow (2095 + k.val)), .constant (ofK (gpow (anyTarget k)))⟩ (by rw [any_record]; rfl)
  have same := stored.trans literal.symm
  change read (1 * gpow _) = some _ at same
  simpa only [one_mul] using same

/-- Established initialization facts fix every mono residual table cell to its actual helper entry. -/
theorem mono_of_facts (read : K → Option E)
    (facts : GlobalInitialization.Facts MetaPrefix.raw read) (k : Fin 17) :
    read (gpow (2112 + k.val)) = some (ofK (gpow (monoTarget k))) := by
  have bound : 17 + k.val < 34 := by have := k.isLt; omega
  obtain ⟨value, stored, literal⟩ := table_equation_of_facts read facts ⟨17 + k.val, bound⟩
    ⟨.local (gpow (2112 + k.val)), .constant (ofK (gpow (monoTarget k)))⟩ (by rw [mono_record]; rfl)
  have same := stored.trans literal.symm
  change read (1 * gpow _) = some _ at same
  simpa only [one_mul] using same

end LeanVmSecurity.Recursion.GuestReader.ChildTables
