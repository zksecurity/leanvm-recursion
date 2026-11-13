/-
  RecursionStatement.Doom.WhirList

  The list of a WHIR level's interleaved codewords close to an oracle, by list decoding.
-/

module

public import LeanVM.Protocol.Whir.Sound.Spec
public import LeanVM.Protocol.Extraction.Extractor

/-!
# The WHIR lists, decoded

leanVM's WHIR doom reads the list `iListOn P.code P.thr Λ O` of a level's interleaved
Reed–Solomon codewords agreeing with an oracle `O` on a common set of at least `P.thr` of the
commitment's listed positions `Λ` (`Viol`, `OodSep`, `QueryGood`). The code's points are in `K`
and its encoding is `E`-linear, so each of `E`'s three `K`-limbs of a codeword is a codeword of the
same code over `K`: an oracle of `2^m` rows over `E` is an oracle of `3·2^m` lanes over `K`
(`limbWord`), and a codeword close to it on a common set gives lanes close to it on the same set.
`decodeMsgs` runs leanVM's lane decoder (Guruswami–Sudan over `K`) and its prefix pruning on those
lanes and reads the messages back (`msgOfLanes`). The unlisted positions are decoded as they are
and the closeness on `Λ` is checked afterwards: a codeword with `A` listed agreements has at least
`A` agreements on all positions, so it is found (`Recursion.Doom.mem_decodeMsgs`).

* `violB κ R thr Λ O Φ σ`: `Viol` at a level of `κ` message variables, rate `2^-R`, threshold
  `thr`, on the listed positions `Λ`: every decoded message close to `O` on `Λ` violates `(Φ, σ)`.
-/

namespace Recursion.Doom

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir

@[expose] public section

/-- The bits of `r` below `m`, bit `0` first. -/
def natBits (m r : ℕ) : Fin m → Bool := fun i ↦ r.testBit i

/-- Lane `j` of an interleaved `E`-oracle on `m` row bits at column `v`: limb `j mod 3` of row
`⌊j / 3⌋`. -/
def limbLane (m : ℕ) (O : (Fin m → Bool) → ℕ → E) (j v : ℕ) : K :=
  (O (natBits m (j / 3)) v).limb ⟨j % 3, Nat.mod_lt _ (by norm_num)⟩

/-- **The `K`-lanes of an interleaved `E`-oracle**, as a word: column `v` lists its `3·2^m` lanes
last first, as `laneSymbol` reads them. -/
def limbWord (m : ℕ) (O : (Fin m → Bool) → ℕ → E) : ℕ → List K :=
  fun v ↦ ((List.range (3 * 2 ^ m)).map fun j ↦ limbLane m O j v).reverse

/-- The message of decoded lanes: row `u` at `x` has limb `l` the coefficient `⟨x⟩` of lane
`3·⟨u⟩ + l`. -/
def msgOfLanes (m κ : ℕ) (cs : List (Array K)) : (Fin m → Bool) → (Fin κ → Bool) → E :=
  fun u x ↦ E.ofLimbs ((cs.getD (3 * bitsToNat u) #[]).getD (bitsToNat x) 0)
    ((cs.getD (3 * bitsToNat u + 1) #[]).getD (bitsToNat x) 0)
    ((cs.getD (3 * bitsToNat u + 2) #[]).getD (bitsToNat x) 0)

/-- **The interleaved list decoder**: the messages of the survivors of leanVM's lane decoder and
prefix pruning on the oracle's `K`-lanes, at agreement `A`, for messages of `2^κ` coefficients on
`2^(κ+R)` columns. -/
def decodeMsgs (κ R A m : ℕ) (O : (Fin m → Bool) → ℕ → E) :
    List ((Fin m → Bool) → (Fin κ → Bool) → E) :=
  (Extraction.pruneUpTo κ R A (limbWord m O) (3 * 2 ^ m)).map fun s ↦ msgOfLanes m κ s.1

/-- An oracle on `Fin n` columns, read at every natural column, `0` past `n`. -/
def natOracle {n m : ℕ} (O : (Fin m → Bool) → Fin n → E) : (Fin m → Bool) → ℕ → E :=
  fun u v ↦ if h : v < n then O u ⟨v, h⟩ else 0

/-- Two interleaved words agree on a common set of at least `thr` positions of `Λ`. -/
def closeB {n m : ℕ} (thr : ℕ) (Λ : Finset (Fin n)) (O U : (Fin m → Bool) → Fin n → E) : Bool :=
  decide (thr ≤ (Λ ∩ agreeSet O U).card)

/-- **`Viol`, computed**: every decoded message whose encoding is close to `O` on the listed
positions `Λ` violates `(Φ, σ)`. -/
def violB (κ R thr : ℕ) {m : ℕ} (Λ : Finset (Fin (2 ^ (κ + R))))
    (O : (Fin m → Bool) → Fin (2 ^ (κ + R)) → E) (Φ : List E → E) (σ : E) : Bool :=
  (decodeMsgs κ R thr m (natOracle O)).all fun g ↦
    !closeB thr Λ O (fun u ↦ enc κ R (g u)) || decide (claimSum Φ g ≠ σ)

end
end Recursion.Doom
