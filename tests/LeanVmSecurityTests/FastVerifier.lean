/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.WireFixture
public import LeanVmSecurity.Wire.FastVerifier
public import LeanVmSecurity.Instance.EvaluatedClaims

/-! Certified production fixture setup for native byte verification. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

@[expose] public section
namespace LeanVmSecurityTests.FastVerifier
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Instance
open LeanVmSecurity.Wire Wire

/-- The SET and Fibonacci fixtures share the production dimension-19 ladder. -/
def schedule : Pcs.EvaluatedSchedule 19 :=
  .more 6 (Pcs.evaluatedEncoding 13 1 (by decide)) 223
    (.more 4 (Pcs.evaluatedEncoding 9 4 (by decide)) 56
      (.last 4 5 (Pcs.evaluatedEncoding 5 7 (by decide)) 32))

/-- Physical SET columns as certified multilinear evaluators. -/
@[macro_inline] def columns : ColumnClaim → Pcs.EvaluatedClaim 19 :=
  Wire.stack_eq ▸ columnEvaluatedShared Wire.program Wire.layout

/-- Erasing the physical SET evaluators gives the exact existing fixture columns. -/
theorem columns_claim (claim : ColumnClaim) : (columns claim).claim = Wire.fixtureColumns claim := by
  unfold columns Wire.fixtureColumns
  rw [columnEvaluatedShared_eq]
  rw [Pcs.EvaluatedClaim.cast_apply_claim]
  have erasure : (fun c => (columnEvaluated Wire.program Wire.layout c).claim) =
      columnClaimFast Wire.program Wire.layout := funext (columnEvaluated_claim _ _)
  rw [erasure]

/-- Production SET setup retaining tensors and query factors through the terminal check. -/
def config : FastSetup Wire.program 19 5 :=
  let sharedColumns := columns
  let lift := pieceLiftEvaluator Wire.program Wire.layout .keccak
  let permutation := Compose.initialPermutation Wire.schedule
  { programImage := Commit.programBytes Wire.program
    programImage_eq := rfl
    layout := Wire.layout
    columnClaim := fun claim => permuteEvaluated permutation (sharedColumns claim)
    packedLift := fun point =>
      let lifted := Wire.stack_eq ▸ lift
        (Vector.cast (packed_height Wire.program Wire.layout).symm (Vector.ofFn point))
      Vector.ofFn fun i => lifted[permutation i]
    schedule := schedule
    initialRowWords := 38 }

/-- Dimension transport commutes with reading every coordinate of a vector family. -/
theorem lift_vector_cast {A : Type} {n m : Nat} (h : n = m) (values : A → Vector E n) :
    (fun a (i : Fin m) => ((h ▸ values a) : Vector E m)[i]) =
      (h ▸ (fun a (i : Fin n) => (values a)[i])) := by
  cases h
  rfl

/-- Every byte-verifier theorem for the certified SET setup applies to the fast setup. -/
theorem config_setup : config.setup = Wire.config := by
  unfold config FastSetup.setup Wire.config
  congr 1
  · funext claim
    rw [permuteEvaluated_claim, columns_claim]
  · funext point i
    simp only [Vector.getElem_ofFn, Fin.getElem_fin]
    change (Wire.stack_eq ▸ pieceLift Wire.program Wire.layout .keccak
      (Vector.cast (packed_height Wire.program Wire.layout).symm (Vector.ofFn point)))[Compose.initialPermutation Wire.schedule i] = _
    have transport := lift_vector_cast Wire.stack_eq (fun point : Fin 15 → E =>
      pieceLift Wire.program Wire.layout .keccak
        (Vector.cast (packed_height Wire.program Wire.layout).symm (Vector.ofFn point)))
    exact congrFun (congrFun transport point) (Compose.initialPermutation Wire.schedule i)

/-- Exact production decisions transfer for arbitrary setup, statement, bytecode and proof bytes. -/
theorem verify_eq (setup statement bytecode : ByteArray) (proof : ProofBytes) :
    verifyBytesFast config setup statement bytecode proof =
      verifyBytes Wire.config setup statement bytecode proof := by
  rw [verifyBytesFast_eq, config_setup]

end LeanVmSecurityTests.FastVerifier

namespace LeanVmSecurityTests.FastVerifier
open LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Instance
open LeanVmSecurity.Wire

/-- Announced executed table row counts of the pinned Fibonacci-in-the-exponent N=1000 execution. -/
def fibonacciLayout : Layout := ⟨![1, 1009, 8, 13, 4, 0], 16⟩

/-- Runtime Fibonacci setup at its checked committed dimension. -/
def fibonacciConfig (prog : Semantics.Program) (dimension : stackVars prog fibonacciLayout = 19) :
    FastSetup prog 19 5 :=
  let columns := columnEvaluatedShared prog fibonacciLayout
  let lift := pieceLiftEvaluator prog fibonacciLayout .keccak
  let permutation := Compose.initialPermutation Wire.schedule
  { programImage := Commit.programBytes prog
    programImage_eq := rfl
    layout := fibonacciLayout
    columnClaim := fun claim => permuteEvaluated permutation
      ((dimension ▸ columns) claim)
    packedLift := fun point =>
      let lifted := dimension ▸ lift
        (Vector.cast (packed_height prog fibonacciLayout).symm (Vector.ofFn point))
      Vector.ofFn fun i => lifted[permutation i]
    schedule := schedule
    initialRowWords := ((blocks prog fibonacciLayout).total + 2 ^ 13 - 1) / 2 ^ 13 }

end LeanVmSecurityTests.FastVerifier
