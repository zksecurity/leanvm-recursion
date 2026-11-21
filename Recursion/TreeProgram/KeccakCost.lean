/-
  Recursion.TreeProgram.KeccakCost

  The prices of Keccak-256 over bytes, of a statement's bytes and of the listed evaluations.
-/

module

public import Recursion.TreeProgram.Digest
public import LeanVM.Cost.Bounds.Step
public import LeanVM.Cost.Bounds.TranscriptReplay

/-!
# The prices of the hashing

* `keccakBytes_cost`: Keccak-256 of `n` bytes at most `(⌊n/136⌋ + 1)·keccakBlockBudget + 65`, a
  block's absorption (`absorbBytes_cost`) being Keccak-f[1600] (`Bounds.keccakF_cost`, `335259`),
  the block's `17` lanes read off its bytes (`xorBlock_cost`), the cut and the test;
* the prices of a statement's claims' and deferred cells' bytes, by their counts
  (`xmssListBytes_cost`, `sphincsListBytes_cost`, `cellsBytes_cost`, `deferredBytes_cost`);
* `listedEvaluationsOf_cost`: per listed input, the test of its length and, at most `512` bytes,
  its digest in four blocks.
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Cost.Library LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node
open LeanVM.Cost.Auto.LeanVM.Protocol.KeccakHash

public section

variable (P : MachineProgram)

/-! ## Keccak-256 -/

/-- `lengthLe n l`: at most `16·n + 10`. -/
theorem lengthLe_cost (hP : Includes P lengthLeC.costDeps) {α : Type} [MachineEncoding α] :
    ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
      machineCost P lengthLeC.costIdx [encodeValue n, encodeValue l] ≤ 16 * n + 10
  | n, [], _ => by rw [lengthLeC.costEq_nil P hP]; omega
  | 0, _ :: _, _ => by rw [lengthLeC.costEq_cons P hP]; simp only [limbs_zero, Nat.rec_zero]; omega
  | n + 1, _ :: l, hn => by
    rw [lengthLeC.costEq_cons P hP, limbs_of_lt hn]
    have := lengthLe_cost hP n l (by omega)
    dsimp only
    omega

/-- A lane of a block (`littleEndianLane`), lane `i ≤ 16`: at most `17026`. -/
theorem littleEndianLane_cost (hP : Includes P littleEndianLane.c1062.costDeps) (block : List UInt8)
    (i : ℕ) (hi : i ≤ 16) :
    machineCost P littleEndianLane.c1062.costIdx [encodeValue block, encodeValue i] ≤ 17026 := by
  rw [littleEndianLane.c1062.costEq P hP]
  have h1 := rangeLoop_cost P (by includes) 8 [] (by norm_num)
  have h2 := listFoldl_le P (by includes) _
    (.closure littleEndianLane.c1062.lam0.costIdx [encodeValue block, encodeValue i])
    (fun a b ↦ RunsApp.of_spec (littleEndianLane.c1062.lam0.costSpec P (by includes) block i a b))
    2100 (fun _ ↦ True) (List.range 8) 0 trivial (fun acc _ k hk ↦ ⟨trivial, by
      have hk8 := List.mem_range.1 hk
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [littleEndianLane.c1062.lam0.costEq P (by includes), limbs_of_lt (by omega : 8 * i < 2 ^ 64),
        limbs_of_lt (by omega : i < 2 ^ 64), limbs_of_lt (by omega : 8 * i + k < 2 ^ 64),
        limbs_of_lt (by omega : k < 2 ^ 64), limbs_of_lt (by omega : 8 * k < 2 ^ 64)]
      have := getD_cost_idx P (by includes) block (8 * i + k) 0 (by omega)
      simp only [max_self]
      omega⟩)
  rw [List.length_range] at h2
  omega

/-- A block's lanes XORed into the rate (`xorBlock`): at most `426439`. -/
theorem xorBlock_cost (hP : Includes P xorBlockC.costDeps) (state : KeccakState) (block : List UInt8) :
    machineCost P xorBlockC.costIdx [encodeValue state, encodeValue block] ≤ 426439 := by
  rw [xorBlockC.costEq P hP]
  have h := ofFnFrom_cost P (by includes) (n := 25) (by norm_num) _
    (.closure xorBlockC.lam0.costIdx [encodeValue state, encodeValue block])
    (fun a ↦ RunsApp.of_spec (xorBlockC.lam0.costSpec P (by includes) state block a)) 17040
    (fun i ↦ by
      simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [xorBlockC.lam0.costEq P (by includes)]
      rw [limbs_of_lt (by omega : i.val < 2 ^ 64)]
      split
      · have := littleEndianLane_cost P (by includes) block i (by omega)
        omega
      · omega) 0 (by omega)
  rw [ofFnFrom_length]
  omega

/-- **Absorbing `n` bytes**: `⌊n/136⌋ + 1` blocks. -/
theorem absorbBytes_cost (hP : Includes P absorbBytesC.costDeps) :
    ∀ (state : KeccakState) (data : List UInt8),
      machineCost P absorbBytesC.costIdx [encodeValue state, encodeValue data] ≤
        (data.length / 136 + 1) * keccakBlockBudget := by
  intro state data
  induction h : data.length using Nat.strong_induction_on generalizing state data with
  | _ n ih =>
    rw [absorbBytesC.costEq P hP]
    have hl := lengthLe_cost P (by includes) 135 data (by norm_num)
    have hrc := Auto.LeanVM.Parameters.keccakRC.c295.costEq P (by includes)
    split
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      have hpad := padBlock_cost P (by includes) data (by omega)
      have hx := xorBlock_cost P (by includes) state (padBlock data)
      have hkf := keccakF_cost P (by includes) (by includes) (xorBlock state (padBlock data))
      unfold keccakBlockBudget
      omega
    · next hle =>
      rw [lengthLe_eq, decide_eq_true_eq] at hle
      have ht := take_cost P (by includes) 136 data (by norm_num)
      have hd := drop_cost P (by includes) 136 data (by norm_num)
      have hx := xorBlock_cost P (by includes) state (data.take 136)
      have hkf := keccakF_cost P (by includes) (by includes) (xorBlock state (data.take 136))
      have hr := ih (data.drop 136).length (by simp only [List.length_drop]; omega)
        (keccakF1600 (xorBlock state (data.take 136))) (data.drop 136) rfl
      rw [List.length_drop, h] at hr
      have hq : (n - 136) / 136 + 1 = n / 136 := by omega
      rw [hq] at hr
      have hn : n / 136 + 1 = (n / 136 - 1) + 1 + 1 := by omega
      rw [hn, Nat.add_mul, Nat.one_mul]
      rw [show n / 136 = n / 136 - 1 + 1 by omega, Nat.add_mul, Nat.one_mul] at hr
      unfold keccakBlockBudget at hr ⊢
      omega

/-- **Keccak-256 of `n` bytes**: `⌊n/136⌋ + 1` blocks and `65`. -/
theorem keccakBytes_cost (hP : Includes P keccakBytesC.costDeps) (data : List UInt8) :
    machineCost P keccakBytesC.costIdx [encodeValue data] ≤
      (data.length / 136 + 1) * keccakBlockBudget + 65 := by
  rw [keccakBytesC.costEq P hP]
  have := absorbBytes_cost P (by includes) (Vector.replicate 25 0) data
  omega

/-! ## The statement digest -/

/-- `natBytes n x` of a number below `2^256`, `n < 2^64`: at most `30·n + 5`. -/
theorem natBytes_cost (hP : Includes P natBytesC.costDeps) :
    ∀ (n x : ℕ), n < 2 ^ 64 → x < 2 ^ 256 →
      machineCost P natBytesC.costIdx [encodeValue n, encodeValue x] ≤ 30 * n + 5
  | 0, x, _, _ => by rw [natBytesC.costEq_zero P hP]
  | n + 1, x, hn, hx => by
    rw [natBytesC.costEq_succ P hP, limbs_of_lt hn,
      limbs_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num) : x &&& 255 < 2 ^ 64)]
    have hl : limbCount x ≤ 4 := (limbs_le_iff (by norm_num)).2 hx
    have := natBytes_cost hP n (x >>> 8) (by omega)
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le x 8) hx)
    omega

theorem length_natBytes : ∀ n x, (natBytes n x).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [natBytes, List.length_cons, length_natBytes n]

theorem bitVec_lt_256 {w : ℕ} (hw : w ≤ 256) (v : BitVec w) : v.toNat < 2 ^ 256 :=
  Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by norm_num) hw)

/-- A leanXMSS claim's bytes: at most `2485`. -/
theorem xmssClaimBytes_cost (hP : Includes P xmssClaimBytesC.costDeps) (c : LeanXmssClaim) :
    machineCost P xmssClaimBytesC.costIdx [encodeValue c] ≤ 2485 := by
  rw [xmssClaimBytesC.costEq P hP]
  have h1 := natBytes_cost P (by includes) 16 c.1.root.toNat (by norm_num) (bitVec_lt_256 (by decide) _)
  have h2 := natBytes_cost P (by includes) 16 c.1.parameter.toNat (by norm_num)
    (bitVec_lt_256 (by decide) _)
  have h3 := natBytes_cost P (by includes) 32 c.2.toNat (by norm_num) (bitVec_lt_256 (by decide) _)
  have h4 := append_cost P (by includes) (natBytes 16 c.1.root.toNat) (natBytes 16 c.1.parameter.toNat)
  have h5 := append_cost P (by includes) (natBytes 16 c.1.root.toNat ++ natBytes 16 c.1.parameter.toNat)
    (natBytes 32 c.2.toNat)
  simp only [List.length_append, length_natBytes] at h4 h5
  omega

/-- A leanSPHINCS claim's bytes: at most `2485`. -/
theorem sphincsClaimBytes_cost (hP : Includes P sphincsClaimBytesC.costDeps) (c : LeanSphincsClaim) :
    machineCost P sphincsClaimBytesC.costIdx [encodeValue c] ≤ 2485 := by
  rw [sphincsClaimBytesC.costEq P hP]
  have h1 := natBytes_cost P (by includes) 16 c.1.publicSeed.toNat (by norm_num)
    (bitVec_lt_256 (by decide) _)
  have h2 := natBytes_cost P (by includes) 16 c.1.root.toNat (by norm_num) (bitVec_lt_256 (by decide) _)
  have h3 := natBytes_cost P (by includes) 32 c.2.toNat (by norm_num) (bitVec_lt_256 (by decide) _)
  have h4 := append_cost P (by includes) (natBytes 16 c.1.publicSeed.toNat) (natBytes 16 c.1.root.toNat)
  have h5 := append_cost P (by includes) (natBytes 16 c.1.publicSeed.toNat ++ natBytes 16 c.1.root.toNat)
    (natBytes 32 c.2.toNat)
  simp only [List.length_append, length_natBytes] at h4 h5
  omega

theorem length_xmssClaimBytes (c : LeanXmssClaim) : (xmssClaimBytes c).length = 64 := by
  simp only [xmssClaimBytes, List.length_append, length_natBytes]

theorem length_sphincsClaimBytes (c : LeanSphincsClaim) : (sphincsClaimBytes c).length = 64 := by
  simp only [sphincsClaimBytes, List.length_append, length_natBytes]

theorem length_xmssListBytes : ∀ cs : List LeanXmssClaim, (xmssListBytes cs).length = 64 * cs.length
  | [] => rfl
  | c :: cs => by
    have := length_xmssListBytes cs
    simp only [xmssListBytes, List.length_append, length_xmssClaimBytes, List.length_cons]
    omega

theorem length_sphincsListBytes :
    ∀ cs : List LeanSphincsClaim, (sphincsListBytes cs).length = 64 * cs.length
  | [] => rfl
  | c :: cs => by
    have := length_sphincsListBytes cs
    simp only [sphincsListBytes, List.length_append, length_sphincsClaimBytes, List.length_cons]
    omega

/-- A list of leanXMSS claims' bytes: `3201` per claim, `3`. -/
theorem xmssListBytes_cost (hP : Includes P xmssListBytesC.costDeps) :
    ∀ cs : List LeanXmssClaim,
      machineCost P xmssListBytesC.costIdx [encodeValue cs] ≤ 3201 * cs.length + 3
  | [] => by rw [xmssListBytesC.costEq_nil P hP]; omega
  | c :: cs => by
    rw [xmssListBytesC.costEq_cons P hP]
    have h1 := xmssClaimBytes_cost P (by includes) c
    have h2 := xmssListBytes_cost hP cs
    have h3 := append_cost P (by includes) (xmssClaimBytes c) (xmssListBytes cs)
    rw [length_xmssClaimBytes] at h3
    simp only [List.length_cons]
    omega

/-- A list of leanSPHINCS claims' bytes: `3201` per claim, `3`. -/
theorem sphincsListBytes_cost (hP : Includes P sphincsListBytesC.costDeps) :
    ∀ cs : List LeanSphincsClaim,
      machineCost P sphincsListBytesC.costIdx [encodeValue cs] ≤ 3201 * cs.length + 3
  | [] => by rw [sphincsListBytesC.costEq_nil P hP]; omega
  | c :: cs => by
    rw [sphincsListBytesC.costEq_cons P hP]
    have h1 := sphincsClaimBytes_cost P (by includes) c
    have h2 := sphincsListBytes_cost hP cs
    have h3 := append_cost P (by includes) (sphincsClaimBytes c) (sphincsListBytes cs)
    rw [length_sphincsClaimBytes] at h3
    simp only [List.length_cons]
    omega

theorem wordBytes_toBytes_length (a : K) : a.toBytes.length = 8 := Bounds.wordBytes_length a.lane

theorem length_eToBytes (x : E) : x.toBytes.length = 24 := by
  simp only [E.toBytes, List.length_append, wordBytes_toBytes_length]

/-- A word of `E`'s bytes: at most `1286`. -/
theorem eToBytes_cost (hP : Includes P Auto.LeanVM.Parameters.E.toBytes.c1072.costDeps) (x : E) :
    machineCost P Auto.LeanVM.Parameters.E.toBytes.c1072.costIdx [encodeValue x] ≤ 1286 := by
  rw [Auto.LeanVM.Parameters.E.toBytes.c1072.costEq P hP]
  have h1 := wordBytes_cost P (by includes) (x.limb 0).lane
  have h2 := wordBytes_cost P (by includes) (x.limb 1).lane
  have h3 := wordBytes_cost P (by includes) (x.limb 2).lane
  have h4 := append_cost P (by includes) (x.limb 0).toBytes (x.limb 1).toBytes
  have h5 := append_cost P (by includes) ((x.limb 0).toBytes ++ (x.limb 1).toBytes) (x.limb 2).toBytes
  simp only [List.length_append, wordBytes_toBytes_length] at h4 h5
  omega

theorem length_cellsBytes : ∀ xs : List E, (cellsBytes xs).length = 24 * xs.length
  | [] => rfl
  | x :: xs => by
    have := length_cellsBytes xs
    simp only [cellsBytes, List.length_append, length_eToBytes, List.length_cons]
    omega

/-- The cells' bytes: `1562` per cell, `3`. -/
theorem cellsBytes_cost (hP : Includes P cellsBytesC.costDeps) :
    ∀ xs : List E, machineCost P cellsBytesC.costIdx [encodeValue xs] ≤ 1562 * xs.length + 3
  | [] => by rw [cellsBytesC.costEq_nil P hP]; omega
  | x :: xs => by
    rw [cellsBytesC.costEq_cons P hP]
    have h1 := eToBytes_cost P (by includes) x
    have h2 := cellsBytes_cost hP xs
    have h3 := append_cost P (by includes) x.toBytes (cellsBytes xs)
    rw [length_eToBytes] at h3
    simp only [List.length_cons]
    omega

/-- `oddLength`: `8` per element, `3`. -/
theorem oddLength_cost (hP : Includes P oddLengthC.costDeps) {α : Type} [MachineEncoding α] :
    ∀ l : List α, machineCost P oddLengthC.costIdx [encodeValue l] ≤ 8 * l.length + 3
  | [] => by rw [oddLengthC.costEq_nil P hP]; omega
  | x :: l => by
    rw [oddLengthC.costEq_cons P hP]
    have := oddLength_cost hP l
    simp only [List.length_cons]
    omega

theorem length_cells (claim : DeferredClaim) : claim.cells.length = claim.bytecodePoint.length + 1 := by
  simp [DeferredClaim.cells]

theorem length_deferredBytes_le (claim : DeferredClaim) :
    (deferredBytes claim).length ≤ 24 * claim.cells.length + 24 := by
  unfold deferredBytes
  rw [List.length_append, length_cellsBytes]
  split
  · rw [length_eToBytes]
  · simp

/-- A deferred claim's padded bytes: `1856` per cell, `1313`. -/
theorem deferredBytes_cost (hP : Includes P deferredBytesC.costDeps) (claim : DeferredClaim) :
    machineCost P deferredBytesC.costIdx [encodeValue claim] ≤ 1856 * claim.cells.length + 1313 := by
  rw [deferredBytesC.costEq P hP, Auto.LeanVM.Node.DeferredClaim.cells.c1075.costEq P (by includes)]
  have h1 := cellsBytes_cost P (by includes) claim.cells
  have h2 := append_cost P (by includes) claim.bytecodePoint [claim.bytecodeValue]
  have h3 := oddLength_cost P (by includes) claim.cells
  have h4 := eToBytes_cost P (by includes) 0
  have hc := length_cells claim
  split
  · have h5 := append_cost P (by includes) (cellsBytes claim.cells) (E.toBytes 0)
    rw [length_cellsBytes] at h5
    omega
  · have h5 := append_cost P (by includes) (cellsBytes claim.cells) ([] : List UInt8)
    rw [length_cellsBytes] at h5
    omega

theorem length_digestBytes (d : Digest) : (digestBytes d).length = 32 := by
  simp [digestBytes]

theorem div_add_div_le (a b : ℕ) : a / 136 + b / 136 ≤ (a + b) / 136 := Nat.div_add_div_le_add_div

/-! ## The listed evaluations -/

/-- **The listed evaluations**: per listed input, the test of its length and, if it has at most
`512` bytes, its digest (four blocks). -/
theorem listedEvaluationsOf_cost (hP : Includes P listedEvaluationsOfC.costDeps) :
    ∀ L : List Bytes, machineCost P listedEvaluationsOfC.costIdx [encodeValue L] ≤
      L.length * (4 * keccakBlockBudget + 8286) + 3
  | [] => by rw [listedEvaluationsOfC.costEq_nil P hP]; omega
  | x :: L => by
    rw [listedEvaluationsOfC.costEq_cons P hP]
    have hl := lengthLe_cost P (by includes) 512 x (by norm_num)
    have ih := listedEvaluationsOf_cost hP L
    have hk := keccakBytes_cost P (by includes) x
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · next h =>
      rw [lengthLe_eq, decide_eq_true_eq] at h
      have : x.length / 136 + 1 ≤ 4 := by omega
      have := Nat.mul_le_mul_right keccakBlockBudget this
      omega
    · omega

end

end Recursion.TreeProgram
