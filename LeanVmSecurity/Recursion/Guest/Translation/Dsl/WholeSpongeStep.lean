/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.WholeSponge
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CoefficientFacts

/-! Whole sponge steps consume their exact complete nonjump instruction stream and all visible result copies. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.WholeSpongeStep
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The exact consumed code supplies every permutation in original execution order. -/
def bindings (code : List Instr) : Array PermutationTrace.Binding := (code.filterMap PermutationTrace.binding).toArray

/-- Complete source hashing retains instruction facts, every precompile read and exact canonicality consequences. -/
def facts (start : Nat) (code : List Instr) (premises : List Equation) : List Equation :=
  addressClosure (CoefficientFacts.facts ((extendFacts start code
    (premises ++ (bindings code).toList.flatMap (·.facts)) []).1))

/-- Every source word and block lane must agree with its exact fetched nonjump instruction stream. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) (code : List Instr) (certificate : WholeSponge.Certificate) : Option (List Equation) := do
  let .call _ name args := stmt | none
  guard (name = "keccak_cells")
  let (message, out, state, finalize) ← SpongeCall.decode args
  guard (checkInterval (Range.program raw) start code)
  let established := facts start code premises
  let _ ← WholeSponge.check ast map established message out state finalize (bindings code) certificate
  pure established

/-- Every retained word, canonicality equation and scalar fact follows from the exact unavoidable nonjump prefix. -/
theorem facts_sound (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (code : List Instr)
    (premises : List Equation) (interval : checkInterval (Range.program raw) start code = true)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K)
    (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    ∀ eq ∈ facts start code premises, eq.Holds image.read fp := by
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code interval
  have permutations : ∀ b ∈ (bindings code).toList, b.Holds image.read fp := by
    simpa only [bindings, List.toList_toArray] using PermutationTrace.sound (Range.program raw) image code start steps fp before fetched execution
  have precompileFacts : ∀ eq ∈ premises ++ (bindings code).toList.flatMap (·.facts), eq.Holds image.read fp := by
    intro eq member
    rcases List.mem_append.mp member with old | extra
    · exact valid eq old
    · obtain ⟨binding, selected, present⟩ := List.mem_flatMap.mp extra
      exact binding.facts_sound image.read fp (permutations binding selected) eq present
  have scalarFacts := (extendFacts_sound raw image start steps fp code _ [] precompileFacts
    (by intro term member; cases member) interval execution).1
  exact addressClosure_sound _ image.read fp (CoefficientFacts.sound _ image.read fp scalarFacts)

/-- Accepted complete sponge steps reconstruct the original source call and exact shorter same-frame continuation. -/
theorem sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) (code : List Instr) (certificate : WholeSponge.Certificate)
    (established : List Equation) (checked : check ast raw start map premises stmt code certificate = some established)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp) (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    (∀ eq ∈ established, eq.Holds image.read fp) ∧ Statement ast image.read env stmt (.next env) ∧
      ∃ remaining, steps = code.length + remaining ∧
        run (Range.program raw) image remaining ⟨gpow (start + code.length), fp⟩ = some (Regs.final (Range.program raw)) := by
  unfold check at checked
  cases stmt <;> try cases checked
  rename_i line name args
  obtain ⟨nameSame, tailCheck⟩ := guard_some checked
  subst name
  obtain ⟨⟨message, out, state, finalize⟩, decoded, tailCheck⟩ := Option.bind_eq_some_iff.mp tailCheck
  obtain ⟨interval, tailCheck⟩ := guard_some tailCheck
  obtain ⟨outputSize, sourceChecked, same⟩ := Option.bind_eq_some_iff.mp tailCheck
  cases same
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code interval
  have permutations : ∀ b ∈ (bindings code).toList, b.Holds image.read fp := by
    simpa only [bindings, List.toList_toArray] using PermutationTrace.sound (Range.program raw) image code start steps fp before fetched execution
  have precompileFacts : ∀ eq ∈ premises ++ (bindings code).toList.flatMap (·.facts), eq.Holds image.read fp := by
    intro eq member
    rcases List.mem_append.mp member with old | extra
    · exact valid eq old
    · obtain ⟨binding, selected, present⟩ := List.mem_flatMap.mp extra
      exact binding.facts_sound image.read fp (permutations binding selected) eq present
  have scalarFacts := (extendFacts_sound raw image start steps fp code _ [] precompileFacts
    (by intro term member; cases member) interval execution).1
  have establishedFacts := addressClosure_sound _ image.read fp (CoefficientFacts.sound _ image.read fp scalarFacts)
  obtain ⟨values, arguments, intrinsic⟩ := WholeSponge.sound ast map _ message out state finalize (bindings code) certificate
    outputSize sourceChecked image.read fp env represented establishedFacts permutations
  obtain ⟨remaining, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image code start steps fp before fetched execution
  rw [← SpongeCall.decode_sound args message out state finalize decoded] at arguments
  exact ⟨establishedFacts, .intrinsic arguments intrinsic, remaining, count, suffix⟩

end LeanVmSecurity.Recursion.Translation.Dsl.WholeSpongeStep
