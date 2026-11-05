/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Commit.Bytes

/-! Pure overwrite duplex from §8.4 and the pinned Rust prover/verifier. The state keeps
only capacity and pending items: output rate lanes never survive into the next input.
Grinding checks consume their own squeeze and never expose it as a protocol challenge. -/

namespace LeanVmSecurity.Transcript
open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Commit
@[expose] public section

/-- The two distinct nonzero domains in the fourth lane of an absorbed item. -/
inductive Item where
  /-- A transmitted field scalar, including either half of a digest. -/
  | scalar (value : E)
  /-- A grinding nonce; the verifier permits all three limbs. -/
  | nonce (value : E)

/-- Four lanes encoding one item, with domain 1 for scalars and 4 for nonces. -/
def Item.lanes : Item → List UInt64
  | .scalar x => [laneWord (x.limb 0), laneWord (x.limb 1), laneWord (x.limb 2), 1]
  | .nonce x => [laneWord (x.limb 0), laneWord (x.limb 1), laneWord (x.limb 2), 4]

/-- A padded rate input, valid for at most four pending items. -/
def rateBlock (items : List Item) : List UInt64 :=
  items.flatMap Item.lanes ++ List.replicate (16 - 4 * items.length) 0

/-- Decode one four-lane slot; zero padding is not an item. -/
def decodeSlot : List UInt64 → Option Item
  | [a, b, c, 1] => some (.scalar (E.ofLimbs (wordLane a) (wordLane b) (wordLane c)))
  | [a, b, c, 4] => some (.nonce (E.ofLimbs (wordLane a) (wordLane b) (wordLane c)))
  | _ => none

/-- Decode the occupied prefix of four rate slots; malformed or nonterminal padding fails. -/
def decodeRate : ℕ → List UInt64 → Option (List Item)
  | 0, [] => some []
  | 0, _ => none
  | n + 1, xs =>
      if xs.take 4 = [0, 0, 0, 0] then
        if xs = List.replicate (4 * (n + 1)) 0 then some [] else none
      else do
        let x ← decodeSlot (xs.take 4)
        let tail ← decodeRate n (xs.drop 4)
        pure (x :: tail)

/-- Tags and zero padding uniquely recover the occupied rate prefix, including sent zeros. -/
theorem decodeRate_rateBlock (items : List Item) (h : items.length ≤ 4) :
    decodeRate 4 (rateBlock items) = some items := by sorry

/-- Padded rate encoding is injective on lists of at most four items, before hashing. -/
theorem rateBlock_injective (a b : List Item) (ha : a.length ≤ 4) (hb : b.length ≤ 4)
    (h : rateBlock a = rateBlock b) : a = b := by sorry

/-- Capacity lanes 16–24 and at most four pending tagged scalars. -/
structure State where
  /-- Capacity carried from the preceding permutation. -/
  capacity : Fin 9 → UInt64
  /-- Items absorbed since that permutation. -/
  pending : List Item
  /-- Absorption flushes before inserting a fifth item. -/
  bounded : pending.length ≤ 4

/-- One permutation of padded pending items and the retained capacity. -/
def permutation (s : State) : KeccakState := keccakState fun i ↦
  if h : i.val < 16 then (rateBlock s.pending)[i.val]!
  else s.capacity ⟨i.val - 16, by omega⟩

/-- Every squeeze permutes independently, emits lanes 0–2, and clears the pending rate. -/
def squeeze (s : State) : E × State :=
  let out := permutation s
  (E.ofLimbs (wordLane (out 0)) (wordLane (out 1)) (wordLane (out 2)),
   ⟨fun i ↦ out ⟨16 + i.val, by omega⟩, [], by decide⟩)

/-- Absorb an item, first flushing four occupied slots if necessary. -/
def absorb (s : State) (item : Item) : State :=
  let base := if s.pending.length = 4 then (squeeze s).2 else s
  ⟨base.capacity, base.pending ++ [item], by
    dsimp [base]; split <;> simp_all only [List.length_append, List.length_singleton]
    · simp only [squeeze, List.length_nil]; omega
    · have := s.bounded; omega⟩

/-- Absorb a complete item stream, preserving its batching across message boundaries. -/
def absorbAll (s : State) (items : List Item) : State := items.foldl absorb s

/-- The IV binds the fixed ASCII version tag followed by the serialized bytecode bytes. -/
def programIV (bytecode : ByteArray) : Digest := hash ("leanvm-v1".toUTF8 ++ bytecode)

/-- Seed with IV words in lanes 0–3, public-input words in 4–7, all other lanes zero. -/
def seedDigests (iv publicInput : Digest) : State :=
  let words := (List.range 4).map (fun i ↦ readWord ⟨iv.toArray⟩ (8 * i)) ++
    (List.range 4).map (fun i ↦ readWord ⟨publicInput.toArray⟩ (8 * i))
  let out := keccakState fun i ↦ words[i.val]?.getD 0
  ⟨fun i ↦ out ⟨16 + i.val, by omega⟩, [], by decide⟩

/-- Seed the leanVM statement before any proof message or challenge. -/
def seed (bytecode : ByteArray) (publicInput : Digest) : State :=
  seedDigests (programIV bytecode) publicInput

/-- Test the verifier's contiguous low-bit grinding window, saturating at 64 bits. -/
def lowBitsZero (bits : ℕ) (challenge : E) : Bool :=
  decide ((laneWord (challenge.limb 0)).toNat % 2 ^ (min bits 64) = 0)

/-- Verifier grinding step. Even a zero-bit grind consumes a tagged nonce and a squeeze.
The honest prover uses `(nonce,0,0)`; the verifier only requires nonce zero when bits is zero. -/
def grindCheck (s : State) (bits : ℕ) (nonce : E) : Bool × State :=
  let probe := squeeze (absorb s (.nonce nonce))
  (if bits = 0 then decide (nonce = 0) else lowBitsZero bits probe.1, probe.2)

/-- Replay events include discarded squeezes, so consecutive empty draws remain distinguishable. -/
inductive Event where
  /-- Absorption of one tagged item. -/
  | absorb (item : Item)
  /-- A permutation whose output may be a challenge or a discarded grinding test. -/
  | squeeze

/-- Deterministic replay, including prior challenges and discarded grinding outputs. -/
def replay (s : State) (events : List Event) : State :=
  events.foldl (fun s event ↦ match event with
    | .absorb item => absorb s item
    | .squeeze => (squeeze s).2) s

/-- Encoding of a nonce-bearing move: the checking squeeze is part of this move, not a coin node. -/
def grindEvents (nonce : E) : List Event := [.absorb (.nonce nonce), .squeeze]

/-- Grinding's state transition equals replay of its two deterministic events. -/
theorem grindCheck_state (s : State) (bits : ℕ) (nonce : E) :
    (grindCheck s bits nonce).2 = replay s (grindEvents nonce) := by sorry

end
end LeanVmSecurity.Transcript
