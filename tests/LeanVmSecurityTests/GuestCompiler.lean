/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Environment
meta import LeanVmSecurity.Recursion.Guest.Translation.Dsl.Compiler

/-! Compiler-certificate mutation checks and exact, non-eager source frame interpretations. -/

@[expose] public section
namespace LeanVmSecurityTests.GuestCompiler
open LeanVmSecurity.Field LeanVmSecurity.Semantics
open LeanVmSecurity.Recursion.Translation.Dsl
open Compiler

/-- A one-instruction source range with an empty runtime ABI. -/
def callee : Function := ⟨⟨"f", [], [], [.return_ 1 []], false⟩, 3, 1, 4, [], 0, 0⟩

/-- A dispatch initializer writes precisely the callee's global entry into its named frame cell. -/
def dispatch : Array LeanVmSecurity.Recursion.Translation.Pinned.RawInstruction := #[.set 2 (laneWord (gpow 3)).toNat 0 0]

#guard checkTarget dispatch #[callee] 0 ⟨2, 0, 0⟩
#guard !checkTarget dispatch #[callee] 0 ⟨3, 0, 0⟩
#guard !checkTarget dispatch #[callee] 0 ⟨2, 1, 0⟩
#guard !checkTarget dispatch #[callee] 0 ⟨2, 0, 1⟩
#guard !checkTarget dispatch #[callee] 1 ⟨2, 0, 0⟩
#guard Function.check callee 3
#guard !Function.check callee 2
#guard !Function.check { callee with arguments := [("missing", 2, 1)] } 3
#guard (record "1,0,4,2,0,23,0,1" >>= event).isSome
#guard (record "1,0,4,2,0,23,0" >>= event).isNone
#guard (record "1,0,4,9,0,23" >>= event).isNone
#guard (record "1,no,4" >>= event).isNone

/-- One source statement's exact entry and exit scopes. -/
def boundaries : Array Event := #[⟨0, 0, 2, [], []⟩, ⟨1, 0, 4, [0, 1], [(0, some 0)]⟩,
  ⟨2, 1, 4, [0], []⟩]

#guard checkEvents 1 0 1 #[⟨none, .stack 2 2⟩] callee boundaries
#guard !checkEvents 1 0 1 #[⟨none, .stack 2 3⟩] callee boundaries
#guard !checkEvents 0 0 1 #[⟨none, .stack 2 2⟩] callee boundaries
#guard !checkEvents 1 0 1 #[⟨none, .stack 2 2⟩] callee (boundaries.set! 2 ⟨2, 1, 4, [1], []⟩)
#guard !checkEvents 1 0 1 #[⟨none, .stack 2 2⟩] callee (boundaries.set! 2 ⟨2, 2, 4, [0], []⟩)
#guard !checkEvents 1 0 1 #[⟨none, .stack 2 2⟩] callee (boundaries.extract 0 2)

/-- Allocation selects the certificate's exact run even when every memory read is unavailable. -/
theorem unreadable_stack_allocation (ast : Ast) (fp : K) (offset size : Nat) :
    ∃ next, Statement ast (fun _ => none) [] (.let_ 1 "buffer" (.stackBuf size)) (.next next) ∧
      (stackAllocation [] "buffer" offset size).Represents next (fun _ => none) fp :=
  stackAllocation_sound ast _ fp [] [] (by intro name; rfl) 1 "buffer" offset size

/-- An unused heap pointer is arbitrary advice, with no base-field or allocation-origin check. -/
theorem unreadable_heap_allocation (ast : Ast) (fp : K) (offset size : Nat) :
    ∃ next, Statement ast (fun _ => none) [] (.let_ 1 "pointer" (.heapBuf size)) (.next next) ∧
      (heapAllocation [] "pointer" (.scalar offset)).Represents next (fun _ => none) fp :=
  heapAllocation_sound ast _ fp [] [] (by intro name; rfl) 1 "pointer" offset size

end LeanVmSecurityTests.GuestCompiler
