/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.Scalar
public import LeanVmSecurity.Compiled.Presentation
public import CompStark.Keccak.Prepared
public import CompStark.Keccak.Merkle

/-! Production PCS challenge draws and authenticated transport. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace LeanVmSecurity.Prover.PcsTransport
open LeanVmSecurity.Field
open Bus

/-- Draw exactly the requested number of independent extension-field challenges. -/
def sampleMany : (count : Nat) → Writer → Vector Scalar count × Writer
  | 0, writer => (#v[], writer)
  | count + 1, writer =>
    let first := writer.sample
    let rest := sampleMany count first.2
    (Vector.ofFn (Fin.cons first.1 (fun i => rest.1[i])), rest.2)

/-- Native draws preserve every scalar and the complete production duplex state. -/
theorem sampleMany_refines (count : Nat) (writer : Writer) :
    ((sampleMany count writer).1.map BF64.WordExt3.toField,
      (sampleMany count writer).2.state) = Compiled.squeezeMany count writer.state := by
  induction count generalizing writer with
  | zero => simp only [sampleMany, Compiled.squeezeMany, Vector.map_empty]
  | succ count ih =>
    have first := writer.sample_refines
    have hs : writer.sample.2.state = (Transcript.squeeze writer.state).2 := congrArg Prod.snd first
    have rest := ih writer.sample.2
    apply Prod.ext
    · apply Vector.ext
      intro i hi
      simp only [sampleMany, Compiled.squeezeMany, Vector.getElem_map, Vector.getElem_ofFn]
      cases i with
      | zero =>
        change writer.sample.1.toField = (Transcript.squeeze writer.state).1
        exact congrArg Prod.fst first
      | succ i =>
        change (sampleMany count writer.sample.2).1[i].toField =
          (Compiled.squeezeMany count (Transcript.squeeze writer.state).2).1[i]
        rw [← hs]
        simpa only [Vector.getElem_map] using
          congrArg (fun v : Vector E count => v[i]'(by omega)) (congrArg Prod.fst rest)
    · change (sampleMany count writer.sample.2).2.state =
        (Compiled.squeezeMany count (Transcript.squeeze writer.state).2).2
      rw [← hs]
      exact congrArg Prod.snd rest

/-- Concatenate all three physical words in little-endian bit order. -/
def scalarBits (value : Scalar) : Nat :=
  value.c0.val.toNat + 2 ^ 64 * value.c1.val.toNat + 2 ^ 128 * value.c2.val.toNat

/-- The physical word concatenation is exactly the protocol's polynomial-basis integer. -/
theorem scalarBits_eq (value : Scalar) : scalarBits value = Compiled.scalarBits value.toField := by
  rfl

/-- Decode consecutive disjoint query windows, preserving repeats and transcript order. -/
def queryPositions (queries logColumns : Nat)
    (scalars : Vector Scalar ((queries + 192 / logColumns - 1) / (192 / logColumns))) :
    Fin queries → Fin (2 ^ logColumns) := fun i =>
  let sample := scalars.toArray[i.val / (192 / logColumns)]?.getD zero
  ⟨(scalarBits sample / 2 ^ ((i.val % (192 / logColumns)) * logColumns)) % 2 ^ logColumns,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Native query decoding agrees with every production bit window, including limb crossings. -/
theorem queryPositions_refines (queries logColumns : Nat)
    (scalars : Vector Scalar ((queries + 192 / logColumns - 1) / (192 / logColumns))) :
    queryPositions queries logColumns scalars =
      (Compiled.queryDraw queries logColumns).decode (scalars.map BF64.WordExt3.toField) := by
  funext i
  apply Fin.ext
  simp only [queryPositions, Compiled.queryDraw, Vector.toArray_map,
    Array.getElem?_map, scalarBits_eq]
  cases scalars.toArray[i.val / (192 / logColumns)]? <;> rfl

/-- Production query sampling consumes precisely the ceil-divided number of squeezes. -/
def sampleQueries (queries logColumns : Nat) (writer : Writer) :
    (Fin queries → Fin (2 ^ logColumns)) × Writer :=
  let result := sampleMany ((Compiled.queryDraw queries logColumns).width) writer
  (queryPositions queries logColumns result.1, result.2)

/-- Sampling and decoding preserve the exact production draw and its final state. -/
theorem sampleQueries_refines (queries logColumns : Nat) (writer : Writer) :
    ((sampleQueries queries logColumns writer).1,
      (sampleQueries queries logColumns writer).2.state) =
      (Compiled.queryDraw queries logColumns).run writer.state := by
  have draws := sampleMany_refines ((Compiled.queryDraw queries logColumns).width) writer
  have values := congrArg Prod.fst draws
  have state := congrArg Prod.snd draws
  simp only [sampleQueries, Compiled.Draw.run]
  apply Prod.ext
  · rw [← values]
    exact queryPositions_refines queries logColumns _
  · exact state

/-- Production overwrite-duplex rate: sixteen lanes with nine capacity lanes. -/
def rate : CompStark.Keccak.Duplex.Rate := ⟨16, by decide, by decide⟩

/-- Materialize exactly the pending production frames and carried capacity. -/
def duplexState (state : Transcript.State) : CompStark.Keccak.Duplex.State rate Unit :=
  ⟨Array.ofFn (fun i : Fin 25 => if h : i.val < 16 then
    (Transcript.rateBlock state.pending)[i.val]! else state.capacity ⟨i.val - 16, by omega⟩),
    Array.size_ofFn, 4 * state.pending.length, by have := state.bounded; dsimp [rate]; omega, ()⟩

/-- Full output lanes of a native production squeeze. -/
def squeezeLanes (state : Transcript.State) : Array UInt64 :=
  CompStark.Keccak.f1600 (duplexState state).lanes

/-- The materialized squeeze has precisely the scalar and capacity of the native writer. -/
theorem squeezeLanes_eq (state : Transcript.State) :
    (E.ofLimbs (Semantics.wordLane (squeezeLanes state)[0]!)
      (Semantics.wordLane (squeezeLanes state)[1]!)
      (Semantics.wordLane (squeezeLanes state)[2]!),
      (⟨fun i => (squeezeLanes state)[16 + i.val]!, [], by decide⟩ : Transcript.State)) =
      Bus.squeeze state := rfl

/-- A complete protocol leaf image as a native authenticated Merkle row. -/
def merkleRow (words : List K) (h : 8 * words.length < USize.size) :
    CompStark.Keccak.Merkle.Row :=
  have size : (Commit.leafBytes words).size = 8 * words.length := by
    clear h
    change (words.flatMap Commit.wordBytes).length = _
    induction words with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, Commit.wordBytes_length,
        List.length_cons, ih]
      omega
  ⟨Commit.leafBytes words, by rw [size]; exact h, by rw [size]; omega⟩

/-- Hashing a framed row gives exactly the production leaf digest. -/
theorem merkleRow_hash (words : List K) (h : 8 * words.length < USize.size) :
    (CompStark.Keccak.Merkle.hashRow (merkleRow words h)).val.data =
      (Commit.hashLeaf words).toArray := by
  rw [CompStark.Keccak.Merkle.hashRow_eq]
  rfl

/-- Wire rows omit only the announced leading zero words; authentication retains the full image. -/
def openingRows (zeroPrefix : Nat) (opening : CompStark.Keccak.Merkle.Opening) : List ByteArray :=
  opening.leafData.map fun row => row.bytes.extract (8 * zeroPrefix) row.bytes.size

/-- Canonical Merkle hints serialize bottom-up, preserving the authenticated sibling order. -/
def openingHashes (opening : CompStark.Keccak.Merkle.Opening) : ByteArray :=
  opening.siblingHashes.foldl (fun bytes hash => bytes ++ hash.val) ByteArray.empty

open CompStark.Keccak.Merkle BinaryTree in
/-- Authenticate a query batch with one shared domain-size calculation. -/
def openPrepared {depth : Nat} (tree : Tree depth) (queries : List Nat) :
    Except String Opening :=
  let domain := 2 ^ depth
  if queries.isEmpty || !(queries.all (· < domain)) then
    .error "Merkle queries must be nonempty and within the committed domain"
  else
    let qs := positions queries
    .ok ⟨qs.map fun q => tree.rows.get (SkeletonLeafIndex.ofNat depth q),
      MixedMerkleTree.prune ⟨ByteArray.mk (Array.replicate 32 0), by rfl⟩ depth qs
        (qs.map tree.path)⟩

/-- Sharing the domain size preserves rejection, rows and every authentication byte. -/
@[csimp] theorem open_prepared_code :
    @CompStark.Keccak.Merkle.Tree.open = @openPrepared := by
  rfl

/-- Honest nonce frames use only the low word and domain four. -/
def nonceFrame (nonce : Nat) : Array UInt64 := #[nonce.toUInt64, 0, 0, 4]

/-- Test the production contiguous low-bit grinding window. -/
def acceptNonce (bits : Nat) (output : Array UInt64) : Bool :=
  decide (output[0]!.toNat % 2 ^ (min bits 64) = 0)

/-- Search all representable honest nonces in increasing order using CompStark's grinder. -/
def grind (bits : Nat) (state : CompStark.Keccak.Duplex.State rate Unit) :
    Option (Nat × CompStark.Keccak.Duplex.State rate Unit) :=
  CompStark.Keccak.Duplex.grind rate (fun _ _ _ => ()) state nonceFrame (acceptNonce bits) (2 ^ 64)

/-- Production nonce search with a prepared frame and deterministic parallel chunks. -/
def grindPrepared (bits : Nat) (state : CompStark.Keccak.Duplex.State rate Unit) :
    Option (Nat × CompStark.Keccak.Duplex.State rate Unit) :=
  CompStark.Keccak.Duplex.grindNonce rate (fun _ _ _ => ()) state bits (2 ^ 64)

/-- Prepared probing retains the exact smallest nonce, carried state and transcript framing. -/
@[csimp] theorem grind_prepared_code : grind = grindPrepared := by
  funext bits state
  rw [grindPrepared, CompStark.Keccak.Duplex.grindNonce_eq]
  rfl

/-- The complete native grind, including its carried capacity, refines the VCVio permutation. -/
theorem grind_refines (bits : Nat) (state : CompStark.Keccak.Duplex.State rate Unit) :
    grind bits state =
      CompStark.Keccak.Duplex.grindWith VCVio.Algorithms.Keccak.f1600
        CompStark.Keccak.Duplex.spec_width rate (fun _ _ _ => ()) state nonceFrame
        (acceptNonce bits) (2 ^ 64) := by
  exact CompStark.Keccak.Duplex.grind_eq ..

/-- Every successful grind chooses the smallest acceptable honest nonce. -/
theorem grind_min (bits : Nat) (state : CompStark.Keccak.Duplex.State rate Unit)
    (nonce : Nat) (next : CompStark.Keccak.Duplex.State rate Unit)
    (h : grind bits state = some (nonce, next)) :
    let probe := fun n => (CompStark.Keccak.Duplex.flushWith CompStark.Keccak.f1600
      CompStark.Keccak.Duplex.fast_width rate (fun o _ _ => o)
      (CompStark.Keccak.Duplex.absorbWith CompStark.Keccak.f1600
        CompStark.Keccak.Duplex.fast_width rate (fun o _ _ => o) state (nonceFrame n))).1
    nonce < 2 ^ 64 ∧ acceptNonce bits (probe nonce) = true ∧
      ∀ m, m < nonce → acceptNonce bits (probe m) = false :=
  CompStark.Keccak.Duplex.grind_min rate (fun _ _ _ => ()) state nonceFrame
    (acceptNonce bits) (2 ^ 64) nonce next h

end LeanVmSecurity.Prover.PcsTransport
