/-
  Recursion.TreeProgram.Digest

  A statement's bytes and the listed evaluations, compiled.
-/

module

public import Recursion.TreeProgram.Keccak
public import RecursionStatement.Cost
import all Statement.LeanVmVerifier

/-!
# A statement's bytes and the listed evaluations, compiled

Each restates a definition of the statement by structural recursion and Keccak-256 by blocks
(`keccakBytes`), so that its price is linear in the data and reads no length:

* the claims' bytes (`natBytes`, `littleEndianBytes_eq`), the claim lists' preimages
  (`xmssListBytes_eq`, `sphincsListBytes_eq`), the deferred cells padded to an even count
  (`deferredBytes_eq`), and `statementBytes seed s`, the bytes a statement's digest hashes;
* `listedEvaluationsOf L`: each listed input of at most `512` bytes (`lengthLe`, at most `513`
  bytes read) with its Keccak-256 digest.
-/

namespace Recursion.TreeProgram

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

public section

/-! ## Bytes -/

/-- The `n` little-endian bytes of `x`. -/
@[expose] def natBytes : ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, x => (x &&& 255).toUInt64.toUInt8 :: natBytes n (x >>> 8)

theorem natBytes_eq_ofFn : ∀ (n x : ℕ),
    natBytes n x = List.ofFn fun i : Fin n ↦ ((x >>> (8 * i.val)) &&& 255).toUInt64.toUInt8
  | 0, _ => rfl
  | n + 1, x => by
    rw [natBytes, List.ofFn_succ, natBytes_eq_ofFn n (x >>> 8)]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero, Fin.val_succ, List.cons.injEq,
      true_and]
    congr 1
    funext i
    rw [show 8 * (i.val + 1) = 8 + 8 * i.val by ring, Nat.shiftRight_add]

theorem byte_eq (v : ℕ) (s : ℕ) {w : ℕ} (b : BitVec w) (hb : b.toNat = v) :
    UInt8.ofBitVec (b.extractLsb' s 8) = ((v >>> s) &&& 255).toUInt64.toUInt8 := by
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, hb, UInt64.toNat_toUInt8,
    Nat.toUInt64_eq, UInt64.toNat_ofNat', show (255 : ℕ) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  have : (v >>> s) % 2 ^ 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_mod]

/-- **A bit vector's little-endian bytes are its number's.** -/
theorem littleEndianBytes_eq (n : ℕ) (v : BitVec (8 * n)) :
    HashSig.littleEndianBytes n v = natBytes n v.toNat := by
  rw [HashSig.littleEndianBytes, natBytes_eq_ofFn]
  congr 1
  funext i
  exact byte_eq _ _ v rfl

/-- A leanXMSS claim's `64` bytes. -/
@[expose] def xmssClaimBytes (c : LeanXmssClaim) : List UInt8 :=
  natBytes 16 c.1.root.toNat ++ natBytes 16 c.1.parameter.toNat ++ natBytes 32 c.2.toNat

/-- A leanSPHINCS claim's `64` bytes. -/
@[expose] def sphincsClaimBytes (c : LeanSphincsClaim) : List UInt8 :=
  natBytes 16 c.1.publicSeed.toNat ++ natBytes 16 c.1.root.toNat ++ natBytes 32 c.2.toNat

theorem xmssClaimBytes_eq (c : LeanXmssClaim) : xmssClaimBytes c = claimBytes xmssPublicKeyBytes c := by
  unfold xmssClaimBytes claimBytes xmssPublicKeyBytes
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (littleEndianBytes_eq 16 c.1.root).symm
    (littleEndianBytes_eq 16 c.1.parameter).symm) (littleEndianBytes_eq 32 c.2).symm

theorem sphincsClaimBytes_eq (c : LeanSphincsClaim) :
    sphincsClaimBytes c = claimBytes Sphincs.PublicKey.toBytes c := by
  unfold sphincsClaimBytes claimBytes Sphincs.PublicKey.toBytes
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (littleEndianBytes_eq 16 c.1.publicSeed).symm
    (littleEndianBytes_eq 16 c.1.root).symm) (littleEndianBytes_eq 32 c.2).symm

/-- The bytes a list of leanXMSS claims' digest hashes. -/
@[expose] def xmssListBytes : List LeanXmssClaim → List UInt8
  | [] => []
  | c :: cs => xmssClaimBytes c ++ xmssListBytes cs

/-- The bytes a list of leanSPHINCS claims' digest hashes. -/
@[expose] def sphincsListBytes : List LeanSphincsClaim → List UInt8
  | [] => []
  | c :: cs => sphincsClaimBytes c ++ sphincsListBytes cs

theorem xmssListBytes_eq : ∀ cs : List LeanXmssClaim,
    xmssListBytes cs = claimListPreimage xmssPublicKeyBytes cs
  | [] => rfl
  | c :: cs => by
    rw [xmssListBytes, claimListPreimage, List.flatMap_cons, xmssClaimBytes_eq, xmssListBytes_eq cs,
      claimListPreimage]

theorem sphincsListBytes_eq : ∀ cs : List LeanSphincsClaim,
    sphincsListBytes cs = claimListPreimage Sphincs.PublicKey.toBytes cs
  | [] => rfl
  | c :: cs => by
    rw [sphincsListBytes, claimListPreimage, List.flatMap_cons, sphincsClaimBytes_eq,
      sphincsListBytes_eq cs, claimListPreimage]

/-- The bytes of a list of words of `E`. -/
@[expose] def cellsBytes : List E → List UInt8
  | [] => []
  | x :: xs => E.toBytes x ++ cellsBytes xs

/-- Whether a list has an odd number of elements. -/
@[expose] def oddLength {α : Type} : List α → Bool
  | [] => false
  | _ :: l => !oddLength l

theorem oddLength_eq {α : Type} : ∀ l : List α, oddLength l = decide (l.length % 2 = 1)
  | [] => rfl
  | _ :: l => by
    rw [oddLength, oddLength_eq l, List.length_cons]
    by_cases h : l.length % 2 = 1
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq, decide_eq_false_iff_not]; omega
    · simp only [h, decide_false, Bool.not_false, Bool.true_eq, decide_eq_true_eq]; omega

theorem cellsBytes_eq : ∀ xs : List E, cellsBytes xs = xs.flatMap E.toBytes
  | [] => rfl
  | x :: xs => by rw [cellsBytes, List.flatMap_cons, cellsBytes_eq xs]

/-- The bytes of a deferred claim's cells, padded with a zero cell to an even count. -/
@[expose] def deferredBytes (claim : DeferredClaim) : List UInt8 :=
  cellsBytes claim.cells ++ if oddLength claim.cells then E.toBytes 0 else []

theorem deferredBytes_eq (claim : DeferredClaim) :
    deferredBytes claim = (paddedDeferredClaimCells claim).flatMap E.toBytes := by
  unfold deferredBytes paddedDeferredClaimCells
  rw [oddLength_eq, List.flatMap_append, cellsBytes_eq]
  by_cases h : claim.cells.length % 2 = 1 <;> simp [h]

/-! ## The statement digest -/

/-- **The bytes a statement's digest hashes**: the seed, the claim lists' digests, the DA digest,
the padded deferred cells. -/
@[expose] def statementBytes (seed : Digest) (s : NodeStatement) : List UInt8 :=
  digestBytes seed ++ digestBytes (keccakBytes (xmssListBytes s.claims.xmss)) ++
    digestBytes (keccakBytes (sphincsListBytes s.claims.sphincs)) ++ digestBytes s.claims.daDigest ++
    deferredBytes s.deferredClaim

/-! ## The listed evaluations -/

/-- **The listed evaluations**: each listed input of at most `512` bytes with its digest. -/
@[expose] def listedEvaluationsOf : List Bytes → List (Bytes × Digest)
  | [] => []
  | x :: L => if lengthLe 512 x then (x, keccakBytes x) :: listedEvaluationsOf L
    else listedEvaluationsOf L

cost_compile natBytesC measure fun n _ ↦ n := natBytes
cost_compile xmssClaimBytesC := xmssClaimBytes
cost_compile sphincsClaimBytesC := sphincsClaimBytes
cost_compile xmssListBytesC measure fun l ↦ l.length := xmssListBytes
cost_compile sphincsListBytesC measure fun l ↦ l.length := sphincsListBytes
cost_compile cellsBytesC measure fun l ↦ l.length := cellsBytes
cost_compile oddLengthC measure fun _ l ↦ l.length := @oddLength
cost_compile deferredBytesC := deferredBytes
cost_compile statementBytesC := statementBytes
cost_compile listedEvaluationsOfC measure fun l ↦ l.length := listedEvaluationsOf

end

end Recursion.TreeProgram
