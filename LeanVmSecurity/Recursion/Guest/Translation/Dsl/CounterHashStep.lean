/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CounterHash
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.WholeSpongeStep
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.CoefficientFacts

/-! Counter hash steps consume every original nonjump instruction and retain exact source byte counts. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.CounterHashStep
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- The supported source forms retain their exact message operands and byte-count keyword. -/
def decode : Stmt → Option (CounterHash.Input × Expr × Expr)
  | .call _ "keccak_cells" [message, out, .call "__kw_len" [length]] => some (.cells message, out, length)
  | .call _ "keccak" [a, b, out, .call "__kw_len" [length]] => some (.short a b, out, length)
  | _ => none

/-- Decoding retains the exact source name and original ordered argument list. -/
theorem decode_sound (stmt : Stmt) (input : CounterHash.Input) (out length : Expr)
    (decoded : decode stmt = some (input, out, length)) :
    ∃ line, stmt = .call line input.name (input.arguments out length) := by
  unfold decode at decoded
  split at decoded <;> try contradiction
  all_goals cases decoded; exact ⟨_, rfl⟩

/-- Every source word and block lane must agree with its exact fetched nonjump instruction stream. -/
def check (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) (code : List Instr) (certificate : CounterHash.Certificate) : Option (List Equation) := do
  let (input, out, length) ← decode stmt
  guard (checkInterval (Range.program raw) start code)
  let established := WholeSpongeStep.facts start code premises
  let _ ← CounterHash.check ast map established input out length (WholeSpongeStep.bindings code) certificate
  pure established

/-- Accepted complete sponge steps reconstruct the original source call and exact shorter same-frame continuation. -/
theorem sound (ast : Ast) (raw : Array Translation.Pinned.RawInstruction) (start : Nat) (map : FrameMap)
    (premises : List Equation) (stmt : Stmt) (code : List Instr) (certificate : CounterHash.Certificate)
    (established : List Equation) (checked : check ast raw start map premises stmt code certificate = some established)
    {κ : Nat} (image : MemImage κ) (steps : Nat) (fp : K) (env : Env)
    (represented : map.Represents env image.read fp) (valid : ∀ eq ∈ premises, eq.Holds image.read fp)
    (execution : run (Range.program raw) image steps ⟨gpow start, fp⟩ = some (Regs.final (Range.program raw))) :
    (∀ eq ∈ established, eq.Holds image.read fp) ∧ Statement ast image.read env stmt (.next env) ∧
      ∃ remaining, steps = code.length + remaining ∧
        run (Range.program raw) image remaining ⟨gpow (start + code.length), fp⟩ = some (Regs.final (Range.program raw)) := by
  unfold check at checked
  obtain ⟨⟨input, out, length⟩, decoded, tailCheck⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨line, sameStmt⟩ := decode_sound stmt input out length decoded
  obtain ⟨interval, tailCheck⟩ := guard_some tailCheck
  obtain ⟨outputSize, sourceChecked, same⟩ := Option.bind_eq_some_iff.mp tailCheck
  cases same
  obtain ⟨before, fetched⟩ := checkInterval_sound (Range.program raw) start code interval
  have permutations : ∀ b ∈ (WholeSpongeStep.bindings code).toList, b.Holds image.read fp := by
    simpa only [WholeSpongeStep.bindings, List.toList_toArray] using PermutationTrace.sound (Range.program raw) image code start steps fp before fetched execution
  have establishedFacts := WholeSpongeStep.facts_sound raw start code premises interval image steps fp valid execution
  obtain ⟨values, arguments, intrinsic⟩ := CounterHash.sound ast map _ input out length (WholeSpongeStep.bindings code) certificate
    outputSize sourceChecked image.read fp env represented establishedFacts permutations
  obtain ⟨remaining, count, _, suffix⟩ := linearPrefix_split (Range.program raw) image code start steps fp before fetched execution
  rw [sameStmt]
  change _ ∧ Statement ast image.read env (.call line input.name (input.arguments out length)) (.next env) ∧ _
  exact ⟨establishedFacts, .intrinsic arguments (by cases input <;> exact intrinsic), remaining, count, suffix⟩

end LeanVmSecurity.Recursion.Translation.Dsl.CounterHashStep
