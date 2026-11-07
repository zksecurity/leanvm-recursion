/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Pcs
public import LeanVmSecurity.Prover.PackedRing
public import LeanVmSecurity.Prover.WhirBoundary
public import LeanVmSecurity.Commit.Bytes
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! Honest PCS completeness, rejection and physical packed ring-switch Rust conformance. -/

@[expose] public section
namespace LeanVmSecurityTests.ProverPcs
open LeanVmSecurity LeanVmSecurity.Field

/-- Full-limb deterministic field values shared with the external Rust harness. -/
def value (i : Nat) : E :=
  BF64.WordExt3.toField ⟨⟨UInt64.ofNat (0x123456789abcdef0 + 31 * i)⟩,
    ⟨UInt64.ofNat (0xfedcba9876543210 + i * i)⟩,
    ⟨UInt64.ofNat (0x8000000000000001 + 17 * i)⟩⟩

/-- Canonical little-endian extension scalars, constant limb first. -/
def bytes (values : Array E) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for x in values do
    let w := BF64.WordExt3.ofField x
    for limb in #[w.c0.val, w.c1.val, w.c2.val] do
      for i in [:8] do out := out.push (limb >>> (8 * i).toUInt64).toUInt8
  return out

/-- An actual additive encoding with one folded coordinate and a two-variable terminal table. -/
def schedule : Whir.Schedule K 3 := .last 1 2 (Pcs.encoding 2 1 (by decide)) 3

/-- Fixed explicit coins preserve repeated query positions and every closing challenge. -/
def coins : CompStark.Pcs.WhirCoins K E schedule :=
  (value 3, fun _ => value 7, fun i => ⟨i.val, by change i.val < 8; omega⟩,
    value 13, fun i => value (i.val + 17))

/-- Exercise complete honest messages and reject an inconsistent input claim. -/
def checkHonest : Bool :=
  let table : Whir.Table K 3 := fun u => K.ofBits ((Pcs.cubeEquiv 3).symm u).val
  let weight : Whir.Table E 3 := fun u => value ((Pcs.cubeEquiv 3).symm u).val
  let claim : Whir.Claim E 3 :=
    ⟨weight, CompStark.Pcs.dot weight (fun u => ofK (table u))⟩
  let opening := Prover.Pcs.prove schedule table [claim] coins
  let initial := fun x u => ofK (opening.initial x u)
  Whir.accepts (algebraMap K E) schedule initial [claim] opening.transcript &&
    !Whir.accepts (algebraMap K E) schedule initial [⟨weight, claim.value + 1⟩] opening.transcript

/-- Compare all 64 physical bit-slice values and the six-map target against pinned Rust bytes. -/
def checkPhysical (name : String) : IO Unit := do
  let raw ← IO.FS.readBinFile s!"tests/fixtures/witness/{name}/q-keccak.bin"
  unless raw.size == 8 * 2 ^ 15 do throw (IO.userError "packed ring fixture shape mismatch")
  let packed : Vector K (2 ^ 15) := Vector.ofFn fun i =>
    BF64.Word.toField ⟨Commit.readWord raw (8 * i.val)⟩
  let point : Fin 15 → E := fun i => value (i.val + 101)
  let slices := Prover.RingSwitch.packedSlices packed point
  let expected ← IO.FS.readBinFile s!"tests/fixtures/pcs/{name}/slices.bin"
  unless bytes slices.toArray == expected do throw (IO.userError s!"{name}: packed slice byte mismatch")
  let statement : Protocol.RingSwitch.Statement 15 := ⟨point, fun i => slices[i]⟩
  let target := Prover.RingSwitch.target statement (Vector.ofFn fun i => value (i.val + 19))
  let expected ← IO.FS.readBinFile s!"tests/fixtures/pcs/{name}/target.bin"
  unless bytes #[target] == expected do throw (IO.userError s!"{name}: ring target byte mismatch")
  IO.println s!"{name}: physical packed slices and ring target match Rust"

/-- Run the honest PCS and physical packed conformance checks as compiled code. -/
def check : IO Unit := do
  unless checkHonest do throw (IO.userError "honest PCS acceptance or inconsistent-claim rejection failed")
  for name in ["set", "fibonacci", "keccak"] do checkPhysical name

end LeanVmSecurityTests.ProverPcs

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "LeanVmSecurity.Prover.RingSwitch." ||
        name.toString.startsWith "LeanVmSecurity.Prover.Pcs." then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
