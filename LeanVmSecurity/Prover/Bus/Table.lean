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

/-- Batch the three private side debts in the same xi powers as the table forms. -/
@[inline] def tableSigmas (bus : Result) (xi : Scalar) : Vector Scalar 6 :=
  let pows := powers xi (constraintCountExec + 3)
  Vector.ofFn fun t =>
    (List.finRange 3).foldl (fun acc side =>
      add acc (mul pows[constraintCountExec + side.val]! (bus.sigmas[side])[t])) zero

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

/-- Retained packed columns at a descending table-sumcheck round boundary. -/
structure TableRoundState where
  /-- Factor columns, materialized only after their table joins. -/
  tables : Vector (Option PackedColumns) 6
  /-- Processed equality factors and unused-coordinate monomials. -/
  weights : Vector Scalar 6
  /-- Low-variable-first challenges, with unsampled coordinates zero. -/
  point : Array Scalar
  /-- Current compressed-sumcheck claim. -/
  claim : Scalar
  /-- Product of every sampled high coordinate. -/
  waitingWeight : Scalar
  /-- Transcript after the sampled high coordinates. -/
  writer : Writer

/-- A waiting table materializes its factor columns at its first active round. -/
def joinTable (form : Grouped) (rows : Array (Array BF64.Word)) (height remaining : Nat)
    (state : Option PackedColumns) : Except String (Option PackedColumns) := do
  if remaining < height then
    let packed ← match state with
      | some packed => pure packed
      | none => PackedColumns.ofRows form.width (form.join rows)
    return some packed
  else return state

/-- Prepare the six active table states in production table order. -/
def joinTables {prog : Semantics.Program} (input : Input prog) (forms : Vector Grouped 6)
    (remaining : Nat) (tables : Vector (Option PackedColumns) 6) :
    Except String (Vector (Option PackedColumns) 6) :=
  (Vector.ofFn fun t : Fin 6 =>
    joinTable forms[t] input.rows[t] (input.layout.height t) remaining tables[t]).mapM id

/-- Accumulate the active tables' selected quadratic endpoints and slopes. -/
def tableCoefficients {prog : Semantics.Program} (input : Input prog) (forms : Vector Grouped 6)
    (remaining : Nat) (tables : Vector (Option PackedColumns) 6) (weights : Vector Scalar 6)
    (equality : ScalarBuffer) (atOne : Bool) : Except String (Vector Scalar 2) := do
  let mut p := #v[zero, zero]
  for t in List.finRange 6 do
    if remaining < input.layout.height t then
      let some rows := tables[t] | throw "active table is missing its packed columns"
      let coefficients := rows.endpointRound (forms[t]).groups.size.toUSize equality atOne
      p := Vector.ofFn fun c => add p[c] (mul weights[t] coefficients[c])
  return p

/-- Restrict an active table at the shared challenge while retaining waiting tables. -/
def bindTable (height remaining : Nat) (shared : CompStark.Sumcheck.Prepared)
    (state : Option PackedColumns) : Except String (Option PackedColumns) := do
  if remaining < height then
    let some rows := state | throw "active table is missing its packed columns"
    return some (rows.bindHigh shared)
  else return state

/-- Restrict all six table states using a single prepared round challenge. -/
def bindTables {prog : Semantics.Program} (input : Input prog) (remaining : Nat)
    (shared : CompStark.Sumcheck.Prepared) (tables : Vector (Option PackedColumns) 6) :
    Except String (Vector (Option PackedColumns) 6) :=
  (Vector.ofFn fun t : Fin 6 => bindTable (input.layout.height t) remaining shared tables[t]).mapM id

/-- Execute one descending table round, including late joins and the claim-aware cubic update. -/
def tableRoundStep {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) (remaining : Nat) (state : TableRoundState) :
    Except String TableRoundState := do
  let equality ← ScalarBuffer.ofArray (equalityTable (bus.gkr.point.extract 0 remaining))
  let z := bus.gkr.point[remaining]!
  let waiting := mul state.waitingWeight ((List.finRange 6).foldl (fun acc t =>
    if input.layout.height t ≤ remaining then add acc sigmas[t] else acc) zero)
  let joined ← joinTables input forms remaining state.tables
  let p ← tableCoefficients input forms remaining joined state.weights equality (equal z zero)
  let coeffs := endpointCubic z state.claim waiting p[0] p[1]
  let (r, sampled) := (state.writer.writeAll coeffs.toArray).sample
  let shared := CompStark.Sumcheck.prepare r
  let tables ← bindTables input remaining shared joined
  let weights := Vector.ofFn fun t : Fin 6 =>
    mul state.weights[t] (if remaining < input.layout.height t then add (add one z) r else r)
  return ⟨tables, weights, state.point.set! remaining r,
    evaluateCubic state.claim coeffs r, mul state.waitingWeight r, sampled⟩

/-- Descend all table coordinates in highest-variable-first order. -/
def tableRounds {prog : Semantics.Program} (input : Input prog) (bus : Result)
    (forms : Vector Grouped 6) (sigmas : Vector Scalar 6) :
    Nat → TableRoundState → Except String TableRoundState
  | 0, state => .ok state
  | count + 1, state => do
    let next ← tableRoundStep input bus forms sigmas count state
    tableRounds input bus forms sigmas count next

/-- Run the six tables' shared sumcheck; waiting tables join only at their first active round. -/
def proveTables (prog : Semantics.Program) (input : Input prog) (bus : Result) (writer : Writer) :
    Except String (TableResult × Writer) := do
  let (xi, sampled) := writer.sample
  let forms := (tableForms bus xi).map Grouped.ofForm
  let sigmas := tableSigmas bus xi
  let n := (List.ofFn input.layout.height).foldl max 0
  let state ← tableRounds input bus forms sigmas n
    ⟨Vector.replicate 6 none, Vector.replicate 6 one, Array.replicate n zero,
      sum sigmas.toArray, one, sampled⟩
  let point := state.point
  let mut writer := state.writer
  let preparedPoint := point.map CompStark.Sumcheck.prepare
  let values ← (Vector.ofFn fun t =>
    (Array.ofFn fun c : Fin (tableValueWidth t) =>
      columnOpening input.rows[t] (tableValueColumn t c)
        (preparedPoint.extract 0 (input.layout.height t))).mapM id).mapM id
  for table in values do writer := writer.writeAll table
  return (⟨point, values, xi⟩, writer)

end LeanVmSecurity.Prover.Bus
