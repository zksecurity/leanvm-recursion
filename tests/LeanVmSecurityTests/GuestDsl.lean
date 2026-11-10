/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Pinned
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Validator
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Pinned
meta import LeanVmSecurity.Semantics.Instruction

/-! Acceptance, malicious-certificate rejection and explicit unsupported-source regressions. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestDsl
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Recursion.Translation.Dsl

/-- A scalar source main advises a word, checks it and returns. -/
def scalarSource : Ast := ⟨[⟨"main", [], [],
  [.letHintWitness 1 "x" "advice", .assertEq 2 (.var "x") (.lit 7), .return_ 3 []], false⟩], []⟩

/-- A scalar program fixes the advised cell before a halting jump. -/
def scalarProgram : Program := ⟨2, by decide, fun i => if i.val = 0 then
  .setConstant (gpow 2) (literal 7) else .jump (gpow 0) (gpow 1) (gpow 3)⟩

/-- The scalar certificate binds source advice to a checked bytecode write. -/
def scalarCertificate : Certificate :=
  ⟨[.setConstant (gpow 2) (literal 7)], [.hint (.local (gpow 2)), .proof (.premise 0)]⟩

#guard validate scalarSource scalarProgram scalarCertificate
#guard !validate scalarSource scalarProgram ⟨[], scalarCertificate.clauses⟩
#guard !validate scalarSource scalarProgram ⟨scalarCertificate.code,
  [.hint (.local (gpow 3)), .proof (.premise 0)]⟩
#guard !validate scalarSource scalarProgram ⟨scalarCertificate.code,
  [.hint (.local (gpow 2)), .proof (.premise 1)]⟩
#guard !validate scalarSource scalarProgram ⟨scalarCertificate.code,
  [.hint (.local (gpow 2)), .proof (.symm (.premise 0))]⟩
#guard (EqualityProof.trans (.constant 0) (.constant 1)).check [] |>.isNone
#guard (EqualityProof.add (.constant 0) (.premise 0)).check [] |>.isNone
#guard !validateAssertion [] [] (.assertEq 0 (.var "missing") (.lit 0)) (.constant 0)
#guard !validateAssertion [] [] (.assertEq 0 (.fieldDiv (.lit 0) (.lit 0)) (.lit 0)) (.constant 0)
#guard !validateAssertion [] [] (.assertEq 0 (.lit (2 ^ 128)) (.lit 0)) (.constant 0)
#guard integer ⟨[], []⟩ [] (.sub (.lit 1) (.lit 2)) |>.isNone
#guard integer ⟨[], []⟩ [] (.div (.lit 7) (.lit 0)) |>.isNone
#guard integer ⟨[], []⟩ [] (.add (.lit 3) (.lit 5)) = some 8
#guard encode [] (.add (.lit 3) (.lit 5)) = some (.add (.constant (literal 3)) (.constant (literal 5)))

#guard substituteBlock "i" (.lit 2)
    [.let_ 1 "x" (.var "i"), .let_ 2 "i" (.add (.var "i") (.lit 1)),
      .assertEq 3 (.var "i") (.lit 3)] ==
    [.let_ 1 "x" (.lit 2), .let_ 2 "i" (.add (.lit 2) (.lit 1)),
      .assertEq 3 (.var "i") (.lit 3)]
#guard (Expr.listComp (.var "i") "i" (.var "i") (.lit 4)).substitute "i" (.lit 2) ==
    .listComp (.var "i") "i" (.lit 2) (.lit 4)
#guard substituteBlock "k" (.lit 2)
    [.match_ 1 [.var "k", .index (.var "sb") (.var "k")] (.var "k") [.var "k"],
      .assertEq 2 (.var "k") (.lit 2)] ==
    [.match_ 1 [.var "k", .index (.var "sb") (.lit 2)] (.lit 2) [.lit 2],
      .assertEq 2 (.var "k") (.lit 2)]
#guard substituteBlock "i" (.lit 2)
    [.unroll 1 "i" (.var "i") (.lit 4) [.assertEq 2 (.var "i") (.lit 3)]] ==
    [.unroll 1 "i" (.lit 2) (.lit 4) [.assertEq 2 (.var "i") (.lit 3)]]
#guard specializeBody scalarSource [] [⟨"k", .const⟩] [.gen]
    [.assertEq 1 (.var "k") (.gpow 1)] == some [.assertEq 1 (.gpow 1) (.gpow 1)]
#guard (specializeBody scalarSource [] [⟨"k", .const⟩] [] []).isNone
#guard (constArgument scalarSource [] (.add (.lit (2 ^ 32 - 1)) (.lit 1))).isNone

/-- A static unroll counter does not replace a surrounding binding of the same name. -/
theorem unroll_preserves_counter (ast : Ast) (read : K → Option E) (env : Env) :
    Unroll ast read env "i" [] 0 1 (.next env) :=
  .step (by decide) .nil .done

/-- Multiplication alone permits the quotient one when both division operands are zero. -/
theorem division_constraint_zero : (1 : E) * 0 = 0 := mul_zero 1

/-- Strict source division cannot evaluate zero divided by zero to any value. -/
theorem division_zero_rejected (ast : Ast) (read : K → Option E) (env : Env) (v : Value) :
    ¬ Eval ast read env (.fieldDiv (.lit 0) (.lit 0)) v := by
  intro h
  cases h with
  | fieldDiv _ denominator nonzero =>
    cases denominator with
    | lit _ => exact nonzero rfl
    | intOnly _ impossible =>
      obtain ⟨_, _, impossible⟩ := impossible
      rcases impossible with h | h | h <;> cases h
  | intOnly _ impossible =>
    obtain ⟨_, _, impossible⟩ := impossible
    rcases impossible with h | h | h <;> cases h

/-- Successful scalar validation has the same universal valid-execution conclusion as the generic checker. -/
theorem scalar_sound (input : PublicInput) (trace : Trace scalarProgram)
    (valid : ValidExecution scalarProgram input trace) : Main scalarSource trace.image.read :=
  validate_sound scalarSource scalarProgram scalarCertificate (by decide) input trace valid

/-- An unreadable source term cannot satisfy a checked equality. -/
theorem unreadable_not_equal (fp offset : K) :
    ¬ Equation.Holds (fun _ => none) fp ⟨.local offset, .local offset⟩ := by
  rintro ⟨x, h, _⟩
  cases h

end LeanVmSecurityTests.GuestDsl
