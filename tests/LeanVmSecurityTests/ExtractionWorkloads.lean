/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Fast.NativeExecute

/-! Source programs for extraction without serialized fixtures or compiler artifacts. -/
@[expose] public section
namespace LeanVmSecurityTests.ExtractionWorkloads
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Prover

/-- SET writes seven into the first private memory cell and reaches its sentinel. -/
def set : Executable :=
  ⟨⟨1, by decide, ![.setConstant (gpow 2) (E.ofLimbs (K.ofBits 7) 0 0), .xor 1 1 1]⟩,
    4, fun _ => []⟩

/-- Fibonacci-in-the-exponent at N=1000, publishing its result through write-once memory. -/
def fibonacci : Executable :=
  ⟨⟨10, by decide, fun i =>
    if i.val = 0 then .setConstant (gpow 2) 1
    else if i.val = 1 then .setConstant (gpow 3) (ofK g)
    else if i.val < 1002 then .mulNative (gpow i.val) (gpow (i.val+1)) (gpow (i.val+2))
    else if i.val = 1002 then .setConstant (gpow 1004) 1
    else if i.val = 1003 then .deref (gpow 1004) 1 (gpow 1002) .cell
    else if i.val = 1004 then .setConstant (gpow 1005) (ofK (gpow 1023))
    else if i.val = 1005 then .setConstant (gpow 1006) 1
    else if i.val = 1006 then .jump (gpow 1004) (gpow 1005) (gpow 1006)
    else .xor 1 1 1⟩, 1007, fun _ => []⟩

/-- Independent source recurrence computing the published Fibonacci exponent value. -/
def fibonacciValue : BF64.Word :=
  ((List.range 1000).foldl (fun (pair : BF64.Word × BF64.Word) _ =>
    (pair.2, pair.1 * pair.2)) (⟨1⟩, ⟨2⟩)).1

/-- Four public base limbs, with the Fibonacci result in the first memory word. -/
def input (fib : Bool) : PublicInput :=
  ⟨fun i => if fib && i.val = 0 then fibonacciValue.toField else 0⟩

end LeanVmSecurityTests.ExtractionWorkloads
