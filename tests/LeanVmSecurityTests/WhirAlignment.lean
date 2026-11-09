/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Terminal
public import LeanVmSecurity.Compiled.Leaves
public import LeanVmSecurity.Commit.Program
meta import LeanVmSecurity.Compiled.Terminal
meta import LeanVmSecurity.Commit.Program

/-! Canonical bytecode, setup seeding, compressed boundary messages and omitted initial rows. -/

set_option autoImplicit false
@[expose] public section
namespace LeanVmSecurityTests.WhirAlignment
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Commit LeanVmSecurity.Compiled
open LeanVmSecurity.Transcript

/-- The honest replay fixture's two SET instructions, with generator-power offsets. -/
def replayProgram : Program := ⟨1, by decide,
  ![.setConstant (gpow 2) (E.ofLimbs (K.ofBits 7) 0 0), .setConstant (gpow 3) 0]⟩

#guard (programWords replayProgram).map laneWord =
  [0,0, 0,0, 0,0, 4,4, 4,8, 7,0, 0,0, 0,0, 0,0, 0,0, 0,0, 0,0, 0,0, 0,0, 0,0, 0,0]
#guard (List.range 4).map (fun i => readWord ⟨(programIV (programBytes replayProgram)).toArray⟩ (8*i)) =
  [10472988853915872942, 17035565227506439550, 15325437872986358263, 13764265126810975616]
#guard (decodeProgram (programBytes replayProgram)).map programBytes = some (programBytes replayProgram)
#guard decodeProgram ByteArray.empty |>.isNone
#guard decodeProgram ((programBytes replayProgram).push 0) |>.isNone
#guard decodeProgram ⟨(programBytes replayProgram).data.extract 0 255⟩ |>.isNone
#guard decodeProgram ⟨(programBytes replayProgram).data.set! 0 1⟩ |>.isNone
#guard decodeProgram ⟨(programBytes replayProgram).data.set! (8 * 3 * 2) 255⟩ |>.isNone

/-- A program with every instruction family and both Keccak flag alignments. -/
def allInstructions : Program := ⟨3, by decide,
  ![.xor 1 2 3, .mulNative 4 5 6, .setConstant 7 (E.ofLimbs 8 9 10),
    .deref 1 2 3 .cell, .deref 4 5 6 .pc, .deref 7 8 9 .fp,
    .keccak ![1,2,3,4] 5 6 7 8 true false, .jump 9 10 11]⟩

#guard (decodeProgram (programBytes allInstructions)).map programBytes = some (programBytes allInstructions)
#guard (LoadedProgram.load allInstructions).bytes == programBytes allInstructions
#guard (LoadedProgram.decode (programBytes allInstructions)).map LoadedProgram.bytes =
  some (programBytes allInstructions)
#guard LoadedProgram.decode ((programBytes allInstructions).push 0) |>.isNone
#guard LoadedProgram.decode ⟨(programBytes allInstructions).data.set! 0 1⟩ |>.isNone


/-- The honest fixture's checked announcement and initial root, before the first bus draw. -/
def honestPrefix : State :=
  absorbAll (seed (programBytes replayProgram) (Vector.replicate 32 0))
    (([16,0,0,1,0,0,0,1].map (fun n => Item.scalar (E.ofLimbs (K.ofBits n) 0 0))) ++
      [.scalar (E.ofLimbs (K.ofBits 3723130037131374898) (K.ofBits 9388222889218812862) 0),
       .scalar (E.ofLimbs (K.ofBits 4236323093987015741) (K.ofBits 17634292381200018097) 0)])

/-- Consecutive scalar outputs, materializing capacity lanes between permutations. -/
def sampledLimbs : ℕ → State → List (List UInt64)
  | 0, _ => []
  | count + 1, state =>
      let capacity := Vector.ofFn state.capacity
      let result := squeeze { state with capacity := capacity.get }
      [laneWord (result.1.limb 0), laneWord (result.1.limb 1), laneWord (result.1.limb 2)] ::
        sampledLimbs count result.2

#guard sampledLimbs 5 honestPrefix =
  [[227899457718910270, 4154147069909557396, 13046701115235394523],
   [9707325881585104534, 13178178804938074399, 13664669709805288286],
   [6101793842825346598, 18190947406982703388, 10298235214161577711],
   [968349008938030878, 11898171221250976360, 10726788646808134508],
   [13166173667061483055, 13971954897504077675, 2335375613009113116]]

example {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : LeanVmSecurity.Compose.Parameters prog input M p) :
    setupScalars params 0 = E.ofLimbs (K.ofBits params.layout.memoryLog) 0 0 := rfl

example {prog : Program} {input : PublicInput} {M p : ℕ}
    (params : LeanVmSecurity.Compose.Parameters prog input M p) (rate : ℕ)
    (checked : LeanVmSecurity.Compose.initialRate params.schedule = rate) :
    setupScalars params 7 = E.ofLimbs (K.ofBits rate) 0 0 := by
  change E.ofLimbs (K.ofBits (LeanVmSecurity.Compose.initialRate params.schedule)) 0 0 = _
  rw [checked]

/-- Distinct transmitted pairs expose both coefficients in the boundary combinations. -/
def residual : Whir.Quadratic E := (E.ofLimbs 2 3 5, fun _ => E.ofLimbs 7 11 13)

/-- The OOD introduction carries a different pair from the retained residual. -/
def ood : Whir.Quadratic E := (E.ofLimbs 17 19 23, fun _ => E.ofLimbs 29 31 37)

/-- The query introduction is the only mapped sender after the batching draw. -/
def query : Whir.Quadratic E := (E.ofLimbs 41 43 47, fun _ => E.ofLimbs 53 59 61)

example : quadraticEvents residual = [.absorb (.scalar residual.1), .absorb (.scalar (residual.2 0))] := rfl
#guard Whir.evalQuadratic (E.ofLimbs 1 2 3) residual 0 +
  Whir.evalQuadratic (E.ofLimbs 1 2 3) residual 1 = E.ofLimbs 1 2 3
#guard Whir.evalQuadratic (1 + y * 2 + y^2 * 3) (combineQuadratic residual ood query y) (y+1) =
  Whir.evalQuadratic 1 residual (y+1) + y * Whir.evalQuadratic 2 ood (y+1) +
    y^2 * Whir.evalQuadratic 3 query (y+1)
#guard Whir.evalQuadratic (1 + y * 3) (combineLastQuadratic residual query y) (y+1) =
  Whir.evalQuadratic 1 residual (y+1) + y * Whir.evalQuadratic 3 query (y+1)
#guard restoreLeaf 8 [K.ofBits 3, K.ofBits 2, K.ofBits 1] =
  [0,0,0,0,0,K.ofBits 3,K.ofBits 2,K.ofBits 1]

end LeanVmSecurityTests.WhirAlignment
