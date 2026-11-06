/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Fast.Kernels
public import CompStark.Sumcheck.Fold
public import LeanVmSecurity.Transcript.Duplex

/-! Executable word scalars and a transcript writer for bus and table messages. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Bus
open LeanVmSecurity.Field LeanVmSecurity.Semantics

/-- Three machine words in production polynomial-basis limb order. -/
abbrev Scalar := BF64.WordExt3

/-- The additive identity in the word carrier. -/
def zero : Scalar := ⟨⟨0⟩, ⟨0⟩, ⟨0⟩⟩

/-- The multiplicative identity in the word carrier. -/
def one : Scalar := ⟨⟨1⟩, ⟨0⟩, ⟨0⟩⟩

/-- Word scalars have a canonical zero for checked array access. -/
instance : Inhabited Scalar := ⟨zero⟩

/-- Word addition. -/
@[inline] def add (a b : Scalar) : Scalar := BF64.WordExt3.add a b

/-- Word multiplication. -/
@[inline] def mul (a b : Scalar) : Scalar := BF64.WordExt3.mul a b

/-- Embed a base-field word without converting to the specification carrier. -/
@[inline] def base (a : BF64.Word) : Scalar := ⟨a, ⟨0⟩, ⟨0⟩⟩

/-- Interpolate the low-first Boolean endpoints. -/
@[inline] def interpolate (a b r : Scalar) : Scalar := add a (mul r (add a b))

/-- Scalar equality compares the three complete words. -/
@[inline] def equal (a b : Scalar) : Bool := decide (a = b)

/-- Scalar equality is faithful to the specification carrier. -/
theorem equal_iff (a b : Scalar) : equal a b = true ↔ a.toField = b.toField := by
  simp only [equal, decide_eq_true_eq]
  exact ⟨congrArg BF64.WordExt3.toField, fun h => BF64.WordExt3.toField_injective h⟩

/-- Production coefficient encoding. -/
def scalarBytes (a : Scalar) : ByteArray :=
  Commit.leafBytes [a.c0.toField, a.c1.toField, a.c2.toField]

/-- Scalar zero agrees with the extension field. -/
@[simp] theorem zero_toField : zero.toField = (0 : E) := rfl

/-- Scalar one agrees with the extension field. -/
@[simp] theorem one_toField : one.toField = (1 : E) := rfl

/-- The word embedding is the specification base-field embedding. -/
@[simp] theorem base_toField (a : BF64.Word) : (base a).toField = ofK a.toField := rfl

/-- Word interpolation is exactly affine interpolation in the specification field. -/
@[simp] theorem interpolate_toField (a b r : Scalar) :
    (interpolate a b r).toField = (1 - r.toField) * a.toField + r.toField * b.toField := by
  simp only [interpolate, add, mul, BF64.WordExt3.toField_add, BF64.WordExt3.toField_mul]
  rw [CharTwo.sub_eq_add]
  ring

/-- Shared scalar permutation for the production overwrite duplex. -/
def squeeze (s : Transcript.State) : LeanVmSecurity.Field.E × Transcript.State :=
  let lanes := CompStark.Keccak.f1600 (Array.ofFn fun i : Fin 25 =>
    if h : i.val < 16 then (Transcript.rateBlock s.pending)[i.val]!
    else s.capacity ⟨i.val - 16, by omega⟩)
  (LeanVmSecurity.Field.E.ofLimbs (wordLane lanes[0]!) (wordLane lanes[1]!) (wordLane lanes[2]!),
    ⟨fun i => lanes[16 + i.val]!, [], by decide⟩)

/-- The scalar permutation gives the exact production challenge and capacity. -/
theorem squeeze_eq (s : Transcript.State) : squeeze s = Transcript.squeeze s := by
  rw [Transcript.squeeze_code]
  simp only [squeeze, Transcript.squeezeExec, CompStark.Keccak.f1600_eq]

/-- Bind a scalar, flushing a full rate through the same shared scalar permutation. -/
def absorb (s : Transcript.State) (item : Transcript.Item) : Transcript.State :=
  let flushed := if s.pending.length = 4 then (squeeze s).2 else s
  ⟨flushed.capacity, flushed.pending ++ [item], by
    dsimp [flushed]; split
    · simp only [squeeze, List.nil_append, List.length_singleton]; omega
    · have := s.bounded
      simp only [List.length_append, List.length_singleton]; omega⟩

/-- Scalar absorption has exactly the specification's complete state transition. -/
theorem absorb_eq (s : Transcript.State) (item : Transcript.Item) :
    absorb s item = Transcript.absorb s item := by
  simp only [absorb, squeeze_eq, Transcript.absorb]

/-- A retained transcript prefix and its transmitted scalar stream. -/
structure Writer where
  /-- The exact statement-seeded overwrite duplex. -/
  state : Transcript.State
  /-- Messages alone; verifier challenges are not transmitted. -/
  stream : Array Scalar := #[]
  /-- Challenges in squeeze order, retained for byte-identity diagnostics. -/
  challenges : Array Scalar := #[]

/-- Bind and transmit one scalar together. -/
def Writer.write (writer : Writer) (a : Scalar) : Writer :=
  { writer with
    state := absorb writer.state (.scalar a.toField)
    stream := writer.stream.push a }

/-- A transmitted word scalar binds the same exact scalar in the protocol transcript. -/
theorem Writer.write_refines (writer : Writer) (a : Scalar) :
    (writer.write a).state = Transcript.absorb writer.state (.scalar a.toField) := by
  simp only [Writer.write, absorb_eq]

/-- Transmit a coefficient array in its original order. -/
def Writer.writeAll (writer : Writer) (values : Array Scalar) : Writer :=
  values.foldl Writer.write writer

/-- A complete transmitted coefficient block has the specification's ordered absorption trace. -/
theorem Writer.writeAll_refines (writer : Writer) (values : Array Scalar) :
    (writer.writeAll values).state = Transcript.absorbAll writer.state
      (values.toList.map fun a => .scalar a.toField) := by
  have h := Array.foldl_hom (fun w : Writer => w.state) (xs := values) (init := writer)
    (g₁ := Writer.write) (g₂ := fun s a => Transcript.absorb s (.scalar a.toField))
    (fun w a => (Writer.write_refines w a).symm)
  simpa only [Writer.writeAll, Transcript.absorbAll, ← Array.foldl_toList, List.foldl_map] using h.symm

/-- Draw one challenge, advancing the duplex without adding a message. -/
def Writer.sample (writer : Writer) : Scalar × Writer :=
  let result := squeeze writer.state
  let scalar := BF64.WordExt3.ofField result.1
  (scalar, {writer with state := result.2, challenges := writer.challenges.push scalar})

/-- The writer's sample is exactly the specification duplex draw. -/
theorem Writer.sample_refines (writer : Writer) :
    (writer.sample.1.toField, writer.sample.2.state) = Transcript.squeeze writer.state := by
  simp only [Writer.sample, squeeze_eq, BF64.WordExt3.toField_ofField]

end LeanVmSecurity.Prover.Bus
