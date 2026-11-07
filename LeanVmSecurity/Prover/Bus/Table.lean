/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.Endpoint
public import LeanVmSecurity.Prover.Bus.Opening

/-! Compressed cubic table messages, disjoint AIR powers, and descending-variable late joins. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Arithmetization

/-- Successive powers in the production xi order. -/
def powers (xi : Scalar) (count : Nat) : Array Scalar := Id.run do
  let mut values := #[]
  let mut power := one
  for _ in [:count] do
    values := values.push power
    power := mul power xi
  return values

/-- AIR residuals use disjoint xi powers; three side powers are shared across tables. -/
def tableForms (bus : Result) (xi : Scalar) : Vector Form 6 :=
  let pows := powers xi (constraintCountExec + 3)
  Vector.ofFn fun t => normalize (
    ((opcodeOperations (tableOpcode t)).constraints.zipIdx.flatMap fun (e, i) =>
      scale pows[constraintOffsetExec t + i]! (compile e)) ++
    ((List.finRange 3).flatMap fun s => scale pows[constraintCountExec + s.val]! (bus.forms[s])[t]))

/-- A table's quadratic coefficient uses exactly its degree-two monomials. -/
def quadraticPart (form : Form) : Form := form.filter fun term => term.2.length == 2

/-- The cofactor's three coefficients from the row endpoints and quadratic slopes. -/
def tableRound (form : Form) (rows : Array (Array Scalar)) (equality : Array Scalar) : Vector Scalar 3 := Id.run do
  let half := rows.size / 2
  let homogeneous := quadraticPart form
  let mut p0 := zero
  let mut p1 := zero
  let mut p2 := zero
  for i in [:half] do
    let lo := rows[i]!
    let hi := rows[i + half]!
    let atZero := eval form (fun c => lo[c]!)
    let atOne := eval form (fun c => hi[c]!)
    let slope := eval homogeneous (fun c => add lo[c]! hi[c]!)
    p0 := add p0 (mul equality[i]! atZero)
    p1 := add p1 (mul equality[i]! (add (add atZero atOne) slope))
    p2 := add p2 (mul equality[i]! slope)
  return #v[p0, p1, p2]

/-- Three transmitted coefficients of eq(zeta,Y) times the quadratic cofactor. -/
def compressedCubic (zeta : Scalar) (p : Vector Scalar 3) : Vector Scalar 3 :=
  #v[mul (add one zeta) p[0], add p[1] (mul (add one zeta) p[2]), p[2]]

/-- Bind the highest remaining row coordinate, keeping logical column order. -/
def bindHigh (rows : Array (Array Scalar)) (r : CompStark.Sumcheck.Prepared) : Array (Array Scalar) :=
  Array.ofFn fun i : Fin (rows.size / 2) =>
    let lo := rows[i.val]!
    let hi := rows[i.val + rows.size / 2]!
    Array.ofFn fun c : Fin lo.size => r.interpolate lo[c.val]! hi[c.val]!

/-- Nested table points and terminal column values in production column order. -/
structure TableResult where
  /-- Low-variable-first point shared by every table prefix. -/
  point : Array Scalar
  /-- Per-table values in the exact transmitted coordinate order. -/
  values : Vector (Array Scalar) 6
  /-- The sampled constraint-and-bus batching challenge. -/
  xi : Scalar

/-- Run the six tables' shared sumcheck; waiting tables join only at their first active round. -/
def proveTables (prog : Semantics.Program) (input : Input prog) (bus : Result) (writer : Writer) :
    Except String (TableResult × Writer) := do
  let (xi, sampled) := writer.sample
  let mut writer := sampled
  let forms := (tableForms bus xi).map Grouped.ofForm
  let pows := powers xi (constraintCountExec + 3)
  let sigmas : Vector Scalar 6 := Vector.ofFn fun t =>
    (List.finRange 3).foldl (fun acc side =>
      add acc (mul pows[constraintCountExec + side.val]! (bus.sigmas[side])[t])) zero
  let mut claim := sum sigmas.toArray
  let mut waitingWeight := one
  let n := (List.ofFn input.layout.height).foldl max 0
  let mut states : Vector (Option PackedColumns) 6 := Vector.replicate 6 none
  let mut weights : Vector Scalar 6 := Vector.replicate 6 one
  let mut point := Array.replicate n zero
  for j in [:n] do
    let m := n - 1 - j
    let equality ← ScalarBuffer.ofArray (equalityTable (bus.gkr.point.extract 0 m))
    let z := bus.gkr.point[m]!
    let atOne := equal z zero
    let waiting := mul waitingWeight ((List.finRange 6).foldl (fun acc t =>
      if input.layout.height t ≤ m then add acc sigmas[t] else acc) zero)
    let mut p := #v[zero, zero]
    for t in List.finRange 6 do
      if m < input.layout.height t then
        let rows ← match states[t] with
          | some rows => pure rows
          | none => PackedColumns.ofRows (forms[t]).width ((forms[t]).join input.rows[t])
        states := states.set t (some rows)
        let coefficients := rows.endpointRound (forms[t]).groups.size.toUSize equality atOne
        p := Vector.ofFn fun c => add p[c] (mul weights[t] coefficients[c])
    let coeffs := endpointCubic z claim waiting p[0] p[1]
    writer := writer.writeAll coeffs.toArray
    let (r, sampled) := writer.sample
    writer := sampled
    point := point.set! m r
    claim := evaluateCubic claim coeffs r
    waitingWeight := mul waitingWeight r
    let shared := CompStark.Sumcheck.prepare r
    for t in List.finRange 6 do
      if m < input.layout.height t then
        weights := weights.set t (mul weights[t] (add (add one bus.gkr.point[m]!) r))
        let some rows := states[t] | throw "active table is missing its packed columns"
        states := states.set t (some (rows.bindHigh shared))
      else weights := weights.set t (mul weights[t] r)
  let preparedPoint := point.map CompStark.Sumcheck.prepare
  let values ← (Vector.ofFn fun t =>
    (Array.ofFn fun c : Fin (tableValueWidth t) =>
      columnOpening input.rows[t] (tableValueColumn t c)
        (preparedPoint.extract 0 (input.layout.height t))).mapM id).mapM id
  for table in values do writer := writer.writeAll table
  return (⟨point, values, xi⟩, writer)

end LeanVmSecurity.Prover.Bus
