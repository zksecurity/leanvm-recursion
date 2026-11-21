/-
  Recursion.TreeProgram.Keccak

  Keccak-256 over bytes, compiled on leanVM's compiled Keccak-f[1600].
-/

module

public import LeanVM.Cost.EvaluationsExtractor
public import LeanVM.Cost.DecoderSpec

/-!
# Keccak-256 over bytes, compiled

`keccakBytes data` is Keccak-256 of `data` (`keccakBytes_eq`): the sponge over Keccak-f[1600]
absorbing a block of `136` bytes while more than `135` remain (`lengthLe`, which reads at most
`136` of them), then the padded last block (`padBlock`), the digest the state's first four lanes.
Compiled, it calls leanVM's compiled Keccak-f (the fold of the round's closure over the round
constants, `Bounds.keccakF_cost`) and leanVM's compiled padding (`padBlock.c174`).
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

public section

/-- Whether a list has at most `n` elements, reading at most `n + 1` of them. -/
@[expose] def lengthLe {α : Type} : ℕ → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, _ :: l => lengthLe n l

@[simp] theorem lengthLe_eq {α : Type} : ∀ (n : ℕ) (l : List α), lengthLe n l = decide (l.length ≤ n)
  | _, [] => by simp [lengthLe]
  | 0, _ :: _ => by simp [lengthLe]
  | n + 1, _ :: l => by simp [lengthLe, lengthLe_eq n l]

/-- The state with a block's `17` lanes XORed into its rate (`absorbBlockWith`'s argument). -/
@[expose] def xorBlock (state : KeccakState) (block : List UInt8) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane state i ^^^ littleEndianLane block i else Keccak.lane state i

/-- Absorb `data` into `state`: a block of `136` bytes while more than `135` remain, then the
padded last block. -/
@[expose] def absorbBytes (state : KeccakState) (data : List UInt8) : KeccakState :=
  if _h : lengthLe 135 data then keccakF1600 (xorBlock state (padBlock data))
  else absorbBytes (keccakF1600 (xorBlock state (data.take 136))) (data.drop 136)
termination_by data.length
decreasing_by simp_all; omega

/-- **Keccak-256 of a byte string**, absorbing by blocks. -/
@[expose] def keccakBytes (data : List UInt8) : Digest :=
  let state := absorbBytes (Vector.replicate 25 0) data
  #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3]

theorem absorbBytes_eq_absorbWith : ∀ (n : ℕ) (state : KeccakState) (data : List UInt8),
    data.length / 136 = n →
      absorbWith (m := Id) (fun s ↦ pure (keccakF1600 s)) n state data = absorbBytes state data
  | 0, state, data, h => by
    have hl : data.length ≤ 135 := by omega
    rw [absorbBytes]
    simp only [lengthLe_eq, hl, decide_true, ↓reduceDIte]
    rfl
  | n + 1, state, data, h => by
    have hl : ¬ data.length ≤ 135 := by omega
    rw [absorbBytes]
    simp only [lengthLe_eq, hl, decide_false, Bool.false_eq_true, ↓reduceDIte]
    rw [← absorbBytes_eq_absorbWith n _ _ (by simp only [List.length_drop]; omega)]
    rfl

/-- **`keccakBytes` is Keccak-256.** -/
theorem keccakBytes_eq (data : List UInt8) : keccakBytes data = keccak256 data := by
  unfold keccakBytes keccak256 keccak256With
  rw [← absorbBytes_eq_absorbWith _ _ _ rfl]
  rfl

cost_compile lengthLeC measure fun _ _ l ↦ l.length := @lengthLe
cost_compile xorBlockC := xorBlock
cost_compile absorbBytesC measure fun _ data ↦ data.length := absorbBytes
cost_compile keccakBytesC := keccakBytes

end

end Recursion.TreeProgram
