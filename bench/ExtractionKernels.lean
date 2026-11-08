/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanVmSecurity.Pcs.ExactDecoder
public import LeanVmSecurity.Field.WordProduct
public import LeanVmSecurity.Pcs.Weights
public import LeanVmSecurity.Pcs.ParallelClaims
open LeanVmSecurity LeanVmSecurity.Field
set_option maxRecDepth 8192
@[expose] public section
/-- Acknowledged instruction-counter boundary for one extraction kernel. -/
def extractionMark (directory label : String) (start : Bool) : IO Unit := do
  let control ← IO.FS.Handle.mk (directory ++ "/ctl") .write
  let acknowledgment ← IO.FS.Handle.mk (directory ++ "/ack") .read
  control.putStr ((if start then "begin" else "end " ++ label) ++ "\n")
  control.flush
  unless (← acknowledgment.getLine).trimAscii.toString == "ok" do
    throw (IO.userError "extraction perf acknowledgment failed")

/-- Dense accumulation matching the specification before compiler simplification. -/
def tensorDense {n : Nat} (terms : List (E × (Fin n → E))) : Vector E (2 ^ n) :=
  terms.foldr (fun term accumulated =>
    let weights := Pcs.sparseCubeWeights term.2
    Vector.ofFn fun i => Pcs.sparseAdd (Pcs.sparseMul term.1 weights[i]) accumulated[i])
    (Vector.replicate (2 ^ n) 0)

/-- The dense benchmark and optimized tensor image have the same specification. -/
theorem tensorDense_eq {n : Nat} (terms : List (E × (Fin n → E))) :
    tensorDense terms = Pcs.tensorCombinationImage terms := rfl

/-- Assemble indices through the list-based numeric specification. -/
def indexDense (n : Nat) (u : Whir.Cube n) : Nat := Pcs.bitsIndex (List.ofFn u)

/-- The index comparator has exactly the specified bounded coordinate value. -/
theorem indexDense_eq (n : Nat) (u : Whir.Cube n) :
    indexDense n u = (Pcs.cubeIndexNat n u).val := rfl

/-- Exercise Boolean-coordinate lookup on a million twenty-four-bit vertices. -/
def indexChecksum (index : (n : Nat) → Whir.Cube n → Nat) : Nat :=
  (List.range (2^20)).foldl (fun acc i => acc + index 24 (fun j => i.testBit j.val)) 0

/-- Measure inverse recovery, both complete recognizers and a selector-constrained ring tensor. -/
def run (mark : String → Bool → IO Unit) : IO Unit := do
  let vars := 13
  let lanes := 6
  let word : Whir.Word K lanes (2 ^ (vars + 1)) := fun _ _ => 0
  let start ← IO.monoMsNow
  mark "inverse" true
  let coefficients ← IO.lazyPure fun _ => Pcs.recoverCodeword vars 1 lanes (by decide) word
  mark "inverse" false
  IO.println s!"inverse: {(← IO.monoMsNow)-start} ms"
  let candidate := Pcs.recoveredTable vars lanes coefficients
  let imageEntry := fun i : Fin (2^(lanes+vars)) => ofK (candidate (Pcs.mask (lanes+vars) i))
  let start ← IO.monoMsNow
  mark "candidate-image" true
  let image ← IO.lazyPure fun _ => Vector.ofFn imageEntry
  mark "candidate-image" false
  IO.println s!"candidate image: {(← IO.monoMsNow)-start} ms; size={image.toArray.size}"
  let start ← IO.monoMsNow
  mark "generic-agreement" true
  let count ← IO.lazyPure fun _ => Pcs.candidateAgreementCount (RingHom.id K) vars 1 lanes (by decide) Pcs.baseGsContext word candidate
  mark "generic-agreement" false
  IO.println s!"agreement: {(← IO.monoMsNow)-start} ms; count={count}"
  let start ← IO.monoMsNow
  mark "packed-agreement" true
  let recognized ← IO.lazyPure fun _ => Pcs.baseCodewordCheck vars 1 lanes (by decide) word coefficients
  mark "packed-agreement" false
  if !recognized then throw (IO.userError "packed codeword recognition")
  IO.println s!"packed agreement: {(← IO.monoMsNow)-start} ms"
  let terms : List (E × (Fin 19 → E)) := (List.range 64).map fun j =>
    (E.ofLimbs (K.ofBits (j+1)) (K.ofBits 2) (K.ofBits 3), fun i =>
      if i.val < 6 then 0 else E.ofLimbs (K.ofBits (i.val+1)) (K.ofBits 2) (K.ofBits 3))
  let start ← IO.monoMsNow
  mark "dense-tensor" true
  let dense ← IO.lazyPure fun _ => tensorDense terms
  mark "dense-tensor" false
  IO.println s!"dense ring tensor n=19 terms=64: {(← IO.monoMsNow)-start} ms; size={dense.toArray.size}"
  let start ← IO.monoMsNow
  mark "compressed-tensor" true
  let tensor ← IO.lazyPure fun _ => Pcs.tensorCombinationImage terms
  mark "compressed-tensor" false
  IO.println s!"sparse ring tensor n=19 terms=64: {(← IO.monoMsNow)-start} ms; size={tensor.toArray.size}"
  unless dense == tensor do throw (IO.userError "compressed tensor differs from dense specification")
  let entries : List (Fin (2^19) × E) := (List.finRange (2^19)).map fun i =>
    (i, ofK (K.ofBits (i.val + 1)))
  let weight := Pcs.cachedEqWeight (fun i : Fin 19 =>
    E.ofLimbs (K.ofBits (i.val+1)) (K.ofBits 2) (K.ofBits 3))
  let start ← IO.monoMsNow
  mark "field-inner-product" true
  let original ← IO.lazyPure fun _ => Pcs.entriesInnerProduct weight entries
  mark "field-inner-product" false
  IO.println s!"field inner product: {(← IO.monoMsNow)-start} ms"
  let start ← IO.monoMsNow
  mark "word-inner-product" true
  let streamed ← IO.lazyPure fun _ => Pcs.entriesInnerProductWords weight entries
  mark "word-inner-product" false
  IO.println s!"streamed word inner product: {(← IO.monoMsNow)-start} ms"
  unless original == streamed do throw (IO.userError "word inner product differs")
  let start ← IO.monoMsNow
  mark "index-list" true
  let denseIndex ← IO.lazyPure fun _ => indexChecksum indexDense
  mark "index-list" false
  IO.println s!"list coordinate index: {(← IO.monoMsNow)-start} ms"
  let start ← IO.monoMsNow
  mark "index-loop" true
  let directIndex ← IO.lazyPure fun _ => indexChecksum (fun n u => (Pcs.cubeIndexNat n u).val)
  mark "index-loop" false
  IO.println s!"direct coordinate index: {(← IO.monoMsNow)-start} ms"
  unless denseIndex == directIndex do throw (IO.userError "direct coordinate index differs")

/-- Run standalone clocks or the acknowledged extraction workload used by the counter harness. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => run fun _ _ => pure ()
  | ["gate", "extraction", directory] => run (extractionMark directory)
  | _ => throw (IO.userError "expected gate extraction DIRECTORY or no arguments")
