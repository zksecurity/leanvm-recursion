/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Prover.Bus.PackedColumns
public import LeanVmSecurity.Prover.Fast.NativeExecute

/-! Two-point quadratic table messages and running-claim endpoint reconstruction. -/
@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open CompStark.Sumcheck

/-- Accumulate the low endpoint and quadratic slope, omitting the unused high product. -/
@[inline] def endpointZeroStep (p : Scalar × Scalar × Scalar) (a b c d : Scalar) :
    Scalar × Scalar × Scalar :=
  (add p.1 (mul a c), p.2.1, add p.2.2 (mul (add a b) (add c d)))

/-- Accumulate the high endpoint and quadratic slope, omitting the unused low product. -/
@[inline] def endpointOneStep (p : Scalar × Scalar × Scalar) (a b c d : Scalar) :
    Scalar × Scalar × Scalar :=
  (p.1, add p.2.1 (mul b d), add p.2.2 (mul (add a b) (add c d)))

/-- Accumulate one selected endpoint and the quadratic slope with native row indices. -/
@[specialize] def PackedColumns.endpointRoundWith
    (step : (Scalar × Scalar × Scalar) → Scalar → Scalar → Scalar → Scalar → Scalar × Scalar × Scalar)
    (select : (Scalar × Scalar × Scalar) → Scalar) (table : PackedColumns)
    (count : USize) (equality : ScalarBuffer) : Vector Scalar 2 :=
  let half := (table.height / 2).toUSize
  let p := indexFold half (fun i p =>
    let row := table.rowWith step count half i
    let w := equality.getD i zero
    (add p.1 (mul w (select row)), add p.2 (mul w row.2.2))) 0 (zero, zero)
  #v[p.1, p.2]

/-- A zero equality coordinate selects the high endpoint; all other coordinates select the low one. -/
def PackedColumns.endpointRound (table : PackedColumns) (count : USize)
    (equality : ScalarBuffer) (atOne : Bool) : Vector Scalar 2 :=
  if atOne then table.endpointRoundWith endpointOneStep (fun p => p.2.1) count equality
  else table.endpointRoundWith endpointZeroStep (fun p => p.1) count equality

/-- Recover the omitted endpoint from the running claim and the waiting-table debt. -/
def endpointCubic (z claim waiting endpoint slope : Scalar) : Vector Scalar 3 :=
  let eqz := add one z
  let endpoints := if equal z zero then (add claim waiting, endpoint)
    else (endpoint, mul (add (add claim waiting) (mul eqz endpoint)) (Fast.Native.inverse z))
  let h2 := add (add (add (mul eqz slope) endpoints.1) endpoints.2) slope
  #v[mul eqz endpoints.1, h2, slope]

/-- Advance the scalar sumcheck claim by the cubic reconstructed from its three transmitted coefficients. -/
def evaluateCubic (claim : Scalar) (coeffs : Vector Scalar 3) (r : Scalar) : Scalar :=
  add coeffs[0] (mul r (add (add claim (add coeffs[1] coeffs[2]))
    (mul r (add coeffs[1] (mul r coeffs[2])))))

end LeanVmSecurity.Prover.Bus
