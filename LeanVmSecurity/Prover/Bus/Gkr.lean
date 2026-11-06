/-
Copyright (c) 2026 zkSecurity.
Adapted from leanEthereum/leanMultisig (Apache-2.0), revision 9d8bce818aa7c7e18e67026e522a9b1539d0a57d.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Prover.Bus.Scalar

/-! The three product trees and their common radix-four GKR descent. -/

@[expose] public section
namespace LeanVmSecurity.Prover.Bus
set_option maxRecDepth 4096

/-- Sum scalar arrays in coefficient order. -/
def sum (values : Array Scalar) : Scalar := values.foldl add zero

/-- The low-first equality table at a fixed point. -/
def equalityTable (point : Array Scalar) : Array Scalar := Id.run do
  let mut table := #[one]
  for r in point do
    table := (table.map fun w => mul w (add one r)) ++ (table.map fun w => mul w r)
  return table

/-- Products of consecutive four-tuples with implicit identity padding. -/
def products (values : Array Scalar) : Array Scalar :=
  Array.ofFn fun i : Fin ((values.size + 3) / 4) =>
    let child := fun j => values[4 * i.val + j]?.getD one
    mul (mul (child 0) (child 1)) (mul (child 2) (child 3))

/-- Even product levels and the optional binary root. -/
def productTree (depth : Nat) (leaves : Array Scalar) : Array (Array Scalar) := Id.run do
  let mut levels := Array.replicate (depth + 1) #[]
  levels := levels.set! 0 leaves
  for j in [0:depth / 2] do
    levels := levels.set! (2 * j + 2) (products levels[2 * j]!)
  if depth % 2 == 1 then
    let children := levels[depth - 1]!
    levels := levels.set! depth #[mul (children[0]?.getD one) (children[1]?.getD one)]
  return levels

/-- Coefficients of the product of two affine child lines. -/
@[inline] def quadratic (a da b db : Scalar) : Scalar × Scalar × Scalar :=
  (mul a b, add (mul a db) (mul da b), mul da db)

/-- The four transmitted coefficients of a product of four affine child lines. -/
def quarticTail (a da b db c dc d dd : Scalar) : Vector Scalar 4 :=
  let (l0, l1, l2) := quadratic a da b db
  let (r0, r1, r2) := quadratic c dc d dd
  #v[add (mul l0 r1) (mul l1 r0),
    add (add (mul l0 r2) (mul l1 r1)) (mul l2 r0),
    add (mul l1 r2) (mul l2 r1), mul l2 r2]

/-- A side's normalized quartic tail, weighted only on the still-free suffix. -/
def roundTail (values equality : Array Scalar) : Vector Scalar 4 := Id.run do
  let mut coeffs := #v[zero, zero, zero, zero]
  for i in [0:equality.size] do
    let lo := fun child => values[8 * i + child]?.getD one
    let hi := fun child => values[8 * i + 4 + child]?.getD one
    let tail := quarticTail (lo 0) (add (lo 0) (hi 0))
      (lo 1) (add (lo 1) (hi 1)) (lo 2) (add (lo 2) (hi 2))
      (lo 3) (add (lo 3) (hi 3))
    coeffs := Vector.ofFn fun c => add coeffs[c] (mul equality[i]! tail[c])
  return coeffs

/-- Fold the parent coordinate of four interleaved child tables. -/
def foldChildren (values : Array Scalar) (r : CompStark.Sumcheck.Prepared) : Array Scalar :=
  (CompStark.Sumcheck.fold r (values.size / 8) 4
    (Vector.ofFn fun i => values[i.val]!)).toArray

/-- The common terminal point and three claims, with the announced roots. -/
structure GkrResult where
  /-- Push, pull and count roots. -/
  roots : Vector Scalar 3
  /-- Low-variable-first recycled point. -/
  point : Array Scalar
  /-- Three leaf MLE claims. -/
  values : Vector Scalar 3

/-- Descend the three product trees, sending only one push/pull root. -/
def proveGkr (depth : Nat) (leaves : Vector (Array Scalar) 3) (writer : Writer) :
    Except String (GkrResult × Writer) := do
  if leaves.toArray.any (fun values => 2 ^ depth < values.size) then
    throw "leaf prefix exceeds the announced tree depth"
  let levels : Vector (Array (Array Scalar)) 3 := leaves.map (productTree depth)
  let roots : Vector Scalar 3 := Vector.ofFn fun s => (((levels[s])[depth]!)[0]?).getD one
  unless equal roots[0] roots[1] do throw "unbalanced push/pull product"
  let mut writer := writer.writeAll #[roots[0], roots[2]]
  let mut point := #[]
  let mut values : Vector Scalar 3 := roots
  let mut layer := depth
  for _ in [0:(depth + 1) / 2] do
    let (lambda, sampled) := writer.sample
    writer := sampled
    let roundCount := depth - layer
    if layer % 2 == 1 then
      let tails : Vector (Vector Scalar 2) 3 := Vector.ofFn fun s =>
        let below := (levels[s])[layer - 1]!
        #v[below[0]?.getD one, below[1]?.getD one]
      for tail in tails do writer := writer.writeAll tail.toArray
      let (r, sampled) := writer.sample
      writer := sampled
      values := Vector.ofFn fun s => interpolate (tails[s])[0] (tails[s])[1] r
      point := #[r]
      layer := layer - 1
    else
      let mut children : Vector (Array Scalar) 3 := Vector.ofFn fun s =>
        let explicit := (levels[s])[layer - 2]!
        explicit ++ Array.replicate (4 * 2 ^ roundCount - explicit.size) one
      let mut roundPoint := #[]
      for round in [0:roundCount] do
        let equality := equalityTable (point.extract (round + 1) point.size)
        let messages := children.map fun tree => roundTail tree equality
        let coeffs := Array.ofFn fun c : Fin 4 =>
          add (messages[0])[c] (mul lambda (add (messages[1])[c] (mul lambda (messages[2])[c])))
        writer := writer.writeAll coeffs
        let (r, sampled) := writer.sample
        writer := sampled
        roundPoint := roundPoint.push r
        let shared := CompStark.Sumcheck.prepare r
        children := children.map fun tree => foldChildren tree shared
      for tail in children do writer := writer.writeAll tail
      let (low, sampled) := writer.sample
      let (high, sampled) := sampled.sample
      writer := sampled
      values := Vector.ofFn fun s =>
        let tail := children[s]
        interpolate (interpolate tail[0]! tail[1]! low) (interpolate tail[2]! tail[3]! low) high
      point := #[low, high] ++ roundPoint
      layer := layer - 2
  return (⟨roots, point, values⟩, writer)

end LeanVmSecurity.Prover.Bus
