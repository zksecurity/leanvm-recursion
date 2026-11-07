/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Encoding
public import LeanVmSecurity.Prover.Pcs
public import LeanVmSecurity.Prover.PackedRing
public import LeanVmSecurity.Prover.WhirBoundary
public import LeanVmSecurity.Commit.Bytes
public import LeanVmSecurity.Prover.PcsNativeInitial
public import LeanVmSecurity.Prover.PcsBasisOpen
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

/-- Two encoded levels exercise residual lookahead, OOD introductions and terminal batching. -/
def wireSchedule : Whir.Schedule K 4 := .more 1 (Pcs.encoding 3 1 (by decide)) 3 schedule

/-- A repeated sample is retained in its original position in each query batch. -/
def wireCoins : CompStark.Pcs.WhirCoins K E wireSchedule :=
  (value 23, fun _ => value 29, fun i => value (i.val + 31),
    fun i => ⟨if i.val = 2 then 0 else i.val, by change _ < 16; split_ifs <;> omega⟩, coins)

/-- Check the actual separated production path and reject a corrupted OOD introduction. -/
def checkWire : Bool :=
  let table : Whir.Table K 4 := fun u => K.ofBits ((Pcs.cubeEquiv 4).symm u).val
  let weight : Whir.Table E 4 := fun u => value ((Pcs.cubeEquiv 4).symm u).val
  let claims : List (Whir.Claim E 4) :=
    [⟨weight, CompStark.Pcs.dot weight (fun u => ofK (table u))⟩]
  let opening := Prover.Pcs.proveWire wireSchedule table claims wireCoins
  let ⟨lambda, first, fold, residual, oracle, z, answer, ood, xs, next⟩ := opening.transcript
  let corrupted : (Compiled.whirWireProtocol wireSchedule).tree.ExecutionPath :=
    ⟨lambda, first, fold, residual, oracle, z, answer, (ood.1 + 1, ood.2), xs, next⟩
  let initial := fun x u => ofK (opening.initial x u)
  let projection := Compiled.whirProjection wireSchedule (fun _ => id)
  Whir.accepts (algebraMap K E) wireSchedule initial claims (projection.path opening.transcript) &&
    !Whir.accepts (algebraMap K E) wireSchedule initial claims (projection.path corrupted)

/-- Read the transmitted scalar stream from both actual production boundaries and the close. -/
def wireScalarMessages : Array E :=
  let table : Whir.Table K 4 := fun u => K.ofBits ((Pcs.cubeEquiv 4).symm u).val
  let weight : Whir.Table E 4 := fun u => value ((Pcs.cubeEquiv 4).symm u).val
  let claim : Whir.Claim E 4 := ⟨weight, CompStark.Pcs.dot weight (fun u => ofK (table u))⟩
  let opening := Prover.Pcs.proveWire wireSchedule table [claim] wireCoins
  let ⟨_, first, _, residual, _, _, answer, ood, _, next⟩ := opening.transcript
  let ⟨_, query, _, residual', plaintext, _, _, close, _, close', _, _⟩ := next
  #[first.1, first.2 0, residual.1, residual.2 0, answer, ood.1, ood.2 0,
    query.1, query.2 0, residual'.1, residual'.2 0] ++
    (Array.ofFn fun i : Fin 4 => plaintext (Pcs.mask 2 i)) ++
    #[close.1, close.2 0, close'.1, close'.2 0]

/-- An empty fold block and empty terminal block preserve the honest scalar constant. -/
def checkEmptyWire : Bool :=
  let schedule : Whir.Schedule K 0 := .last 0 0 (Pcs.encoding 0 1 (by decide)) 2
  let coins : CompStark.Pcs.WhirCoins K E schedule :=
    (value 1, Fin.elim0, fun _ => ⟨0, by decide⟩, value 2, Fin.elim0)
  let opening := Prover.Pcs.proveWire schedule (fun _ => K.ofBits 19) [] coins
  Whir.accepts (algebraMap K E) schedule (fun x u => ofK (opening.initial x u)) []
    ((Compiled.whirProjection schedule (fun _ => id)).path opening.transcript)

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

/-- Compare every native extension-encoding output word with the public Rust NTT. -/
def checkEncoding : IO Unit := do
  let input : BF64.Packed.Buffer (2 ^ 6 * (3 * 2 ^ 4)) := AdditiveNTT.Packed.tabulate _ fun i =>
    let a := BF64.WordExt3.ofField (value (i.val / 3))
    if i.val % 3 = 0 then a.c0 else if i.val % 3 = 1 then a.c1 else a.c2
  let plan := AdditiveNTT.Bitsliced.Plan.create AdditiveNTT.Packed.flatBasis 8 (by decide)
  let encoded := Prover.Encoding.encode (vars := 6) (rate := 2) (lanes := 4)
    (by decide) plan (by decide) input (by decide)
  let actual := bytes (Array.ofFn fun i : Fin 4096 =>
    encoded ⟨i.val / 16, by omega⟩ (Pcs.mask 4 ⟨i.val % 16, by omega⟩))
  let expected ← IO.FS.readBinFile "tests/fixtures/pcs/encoded.bin"
  unless actual == expected do throw (IO.userError "native extension encoding differs from Rust")
  IO.println "WHIR: native bit-plane E encoding matches Rust"

/-- Run the honest PCS and physical packed conformance checks as compiled code. -/
def check : IO Unit := do
  checkEncoding
  unless checkHonest do throw (IO.userError "honest PCS acceptance or inconsistent-claim rejection failed")
  unless checkWire do throw (IO.userError "separated WHIR acceptance or OOD corruption rejection failed")
  unless checkEmptyWire do throw (IO.userError "empty WHIR block regression failed")
  let expected ← IO.FS.readBinFile "tests/fixtures/pcs/whir-rounds.bin"
  unless bytes wireScalarMessages == expected do
    throw (IO.userError "separated WHIR scalar messages differ from pinned Rust kernels")
  IO.println "WHIR: separated introductions, folded tables and closing messages match Rust"
  for name in ["set", "fibonacci", "keccak"] do checkPhysical name

end LeanVmSecurityTests.ProverPcs

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "LeanVmSecurity.Prover.RingSwitch." ||
        name.toString.startsWith "LeanVmSecurity.Prover.Pcs." ||
        name.toString.startsWith "LeanVmSecurity.Prover.Encoding." ||
        name.toString.startsWith "LeanVmSecurity.Prover.PcsNative." then
      for axiomName in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
