/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurityTests.WhirAlignment
public import LeanVmSecurity.Compose.GkrEncoding
meta import LeanVmSecurityTests.WhirAlignment
meta import LeanVmSecurity.Compose.GkrEncoding
meta import Lean.Data.Json
meta import Lean.Elab.Command

/-! Full honest-transcript replay and the exact transmitted GKR message shape. -/

open Lean LeanVmSecurity LeanVmSecurity.Field LeanVmSecurity.Commit LeanVmSecurity.Transcript
open LeanVmSecurityTests.WhirAlignment
open scoped BigOperators

/-- Decode the fixture's three unrestricted little-endian field limbs. -/
meta def fixtureScalar (json : Json) : IO E := do
  let limbs ← IO.ofExcept json.getArr?
  unless limbs.size = 3 do throw (IO.userError "A fixture scalar must have three limbs")
  let a ← IO.ofExcept limbs[0]!.getNat?
  let b ← IO.ofExcept limbs[1]!.getNat?
  let c ← IO.ofExcept limbs[2]!.getNat?
  return E.ofLimbs (K.ofBits a) (K.ofBits b) (K.ofBits c)

/-- Materialize capacity lanes between steps to avoid nesting permutation closures. -/
meta def materializeState (state : State) : State :=
  let capacity := Vector.ofFn state.capacity
  { state with capacity := capacity.get }

/-- Read a nonabsorbed polynomial reconstruction at its unique production round. -/
meta def fixturePolynomial (records : Array Json) (name : String) : IO (Array E) := do
  for record in records do
    if (← IO.ofExcept (record.getObjValAs? String "op")) = "polynomial" then
      if (← IO.ofExcept (record.getObjValAs? String "row")) = name ++ ".decoded" then
        let coefficients ← IO.ofExcept (← IO.ofExcept (record.getObjVal? "coefficients")).getArr?
        return ← coefficients.mapM fixtureScalar
  throw (IO.userError s!"Missing polynomial reconstruction {name}")

/-- A full coefficient vector is evaluated in constant-first order. -/
meta def fixtureEval (coefficients : Array E) (x : E) : E :=
  coefficients.toList.reverse.foldl (fun value coefficient => value*x+coefficient) 0

/-- Every compressed Boolean round reconstructs the recorded omitted linear coefficient. -/
meta def checkCompressedBlock {n d : Nat} (records : Array Json) (names : Fin n → String)
    (messages : Fin n → Sumcheck.CompressedMessage E d) (point : Fin n → E) (target : E) : IO E := do
  let mut current := target
  for i in List.finRange n do
    let coefficients ← fixturePolynomial records (names i)
    unless coefficients.size = d+2 do throw (IO.userError s!"Wrong degree at {names i}")
    let msg := messages i
    let expectedLinear := current - 2*msg.1 - ∑ j, msg.2 j
    unless coefficients[0]! = msg.1 ∧ coefficients[1]! = expectedLinear ∧
        (List.finRange d).all (fun j => coefficients[j.val+2]! = msg.2 j) do
      throw (IO.userError s!"Compressed reconstruction differs at {names i}")
    let next := (Sumcheck.compressedOps d).evaluate current msg (point i)
    unless next = fixtureEval coefficients (point i) do
      throw (IO.userError s!"Compressed evaluation differs at {names i}")
    current := next
  return current

/-- Check every absorb and squeeze, including grinding outputs, and round-trip the authored GKR wire. -/
meta def checkHonestTranscript : IO Unit := do
  let fixture ← IO.ofExcept (Json.parse (← IO.FS.readFile "LeanVmSecurity/Wire/TRANSCRIPT.json"))
  let records ← IO.ofExcept (← IO.ofExcept (fixture.getObjVal? "records")).getArr?
  let rows ← IO.ofExcept (← IO.ofExcept (fixture.getObjVal? "rows")).getArr?
  let mut state := materializeState (seed (programBytes replayProgram) (Vector.replicate 32 0))
  let mut absorbed := 0
  let mut squeezed := 0
  let mut tablePoint : List (List E) := []
  for record in records do
    let op ← IO.ofExcept (record.getObjValAs? String "op")
    if op = "absorb" then
      let value ← fixtureScalar (← IO.ofExcept (record.getObjVal? "value"))
      let tag ← IO.ofExcept (record.getObjValAs? Nat "tag")
      let item ← match tag with
        | 1 => pure (Item.scalar value)
        | 4 => pure (Item.nonce value)
        | _ => throw (IO.userError s!"Unexpected absorb tag {tag}")
      state := materializeState (absorb state item)
      absorbed := absorbed + 1
    else if op = "squeeze" then
      let expected ← fixtureScalar (← IO.ofExcept (record.getObjVal? "value"))
      let (actual, next) := squeeze state
      unless actual = expected do
        throw (IO.userError s!"Honest transcript squeeze {squeezed} differs")
      state := materializeState next
      squeezed := squeezed + 1
      let row ← IO.ofExcept (record.getObjValAs? String "row")
      if row.startsWith "table.round" then tablePoint := [actual] :: tablePoint
  unless absorbed = 1886 ∧ squeezed = 434 do
    throw (IO.userError s!"Incomplete replay: {absorbed} absorbs, {squeezed} squeezes")
  let mut history := tablePoint
  for row in rows do
    let name ← IO.ofExcept (row.getObjValAs? String "row")
    if name.startsWith "keccak." then
      let op ← IO.ofExcept (row.getObjValAs? String "op")
      if op = "absorb" ∨ op = "squeeze" then
        let start ← IO.ofExcept (row.getObjValAs? Nat "record_start")
        let count ← IO.ofExcept (row.getObjValAs? Nat "count")
        let mut values := []
        for i in [start:start+count] do
          let record ← match records[i]? with
            | some record => pure record
            | none => throw (IO.userError "Fixture row exceeds its event stream")
          let value ← fixtureScalar (← IO.ofExcept (record.getObjVal? "value"))
          values := values ++ [value]
        history := history ++ if op = "absorb" then [values] else values.map List.singleton
  unless history.map List.length = Compose.transcriptWidths 5 do
    throw (IO.userError "GKR transmitted message widths differ from the typed schedule")
  let decoded := Compose.decodeTranscript 5 history
  unless Keccak.Gkr.transcriptMessages decoded = history do
    throw (IO.userError "GKR transcript encoding differs from the honest wire")
  let mut oldPoint : Fin 6 → E := fun i =>
    if h : i.val < 5 then decoded.instancePoint ⟨i.val+4, by omega⟩ else decoded.segment
  for d in List.finRange 12 do
    let layer := decoded.layers d
    let mut current := Keccak.Gkr.polyEval layer.product layer.point
    for i in List.finRange 6 do
      let name := s!"keccak.layer{d.val}.pack{i.val}"
      let coefficients ← fixturePolynomial records name
      let msg := layer.packPolys i
      unless coefficients.size = 3 ∧ coefficients[0]! = current + oldPoint i*(msg.1+msg.2 0) ∧
          coefficients[1]! = msg.1 ∧ coefficients[2]! = msg.2 0 do
        throw (IO.userError s!"Cofactor reconstruction differs at {name}")
      let next := (Keccak.Gkr.cofactorOps (oldPoint i)).evaluate current msg (layer.packPoint i)
      unless next = (1+oldPoint i+layer.packPoint i)*fixtureEval coefficients (layer.packPoint i) do
        throw (IO.userError s!"Equality-factored cubic differs at {name}")
      current := next
    let _ ← checkCompressedBlock records (fun i => s!"keccak.layer{d.val}.position{i.val}")
      layer.positionPolys layer.positionPoint current
    oldPoint := layer.packPoint
  let _ ← checkCompressedBlock records (fun i => s!"keccak.output_slot{i.val}")
    decoded.openings.outputPolys decoded.openings.outputPoint decoded.middleValue
  let last := decoded.layers (Fin.last 11)
  let inputTarget := last.evaluations 0 + last.beta*last.evaluations 1 + last.beta^2*last.evaluations 2
  let _ ← checkCompressedBlock records
    (fun i => if i.val < 4 then s!"keccak.input_low{i.val}" else s!"keccak.input_slot{i.val-4}")
    decoded.openings.inputPolys decoded.openings.inputPoint inputTarget

run_cmd do
  Elab.Command.liftIO checkHonestTranscript
